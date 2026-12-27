import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s37796 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 7315234829) (lf 131955758227542) (lf 7315234829) (lf 7315234829)) (node (lf 6375989319) (lf 9298167925027583557696) (lf 6375989319) (lf 6375989319)) (node (lf 13429788191944845590572) (lf 7231970430594467725324) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 112711552868493) (lf 3539303) (lf 112711552868493) (lf 112711552868493)) (node (lf 2007221) (lf 1116987275252531244) (lf 2007221) (lf 2007221)) (node (lf 1549304248956272664) (lf 693631311851765772) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 9224480056518695862450) (lf 8191246166121964421146) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404368998033204142098) (lf 136352529252472) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570745373) (lf 8264898035527627112476) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 891820490371940420) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 1044942872669454404) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1297089473536032792) (lf 878300894926897196) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1459212463387459588) (lf 900822191330246696) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 61029808365639) (lf 8781280757807751200776) (lf 61029808365639) (lf 61029808365639)) (lf 141304224751857))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 131956831969382) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 136355549610104) (lf 6107603027) (lf 6107603027)) (node (lf 9298226494919463764140) (lf 9445615748240659480588) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269907) (lf 3252619) (lf 1269907) (lf 1269907)) (node (lf 9076653869361316282518) (lf 1008911879311720512) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 990890333708189708) (lf 14698569883) (lf 14698569883)) (node (lf 16980549861) (lf 8707908122574102265882) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 878288799225069596) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905906333) (lf 6862999529118679597084) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838161) (lf 1153029268759904324) (lf 8657838161) (lf 8657838161)) (node (lf 139104664527069) (lf 8781713136357328388164) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125355869667490) (lf 878304193998700596) (lf 125355869667490) (lf 125355869667490)) (node (lf 8486466157489772093634) (lf 7084360466799689891884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273498665) (lf 8191201120230085984264) (lf 57731273498665) (lf 57731273498665)) (lf 3195139))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (node (lf 12953428113) (lf 783712106733486108) (lf 12953428113) (lf 12953428113)) (node (lf 14295916741) (lf 9372081019704308629600) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762366017710) (lf 8707854071681992327180) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 116560313385106) (lf 3211649) (lf 116560313385106) (lf 116560313385106)) (node (lf 16711622809) (lf 131956697333860) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 846775146571595802) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131113) (lf 8707755018878469062716) (lf 8121131113) (lf 8121131113))) (node (node (lf 121508719730829) (lf 1008913529384468508) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575599) (lf 131954818383900) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 135805256138832) (lf 15504007331) (lf 15504007331)) (node (lf 141304358985951) (lf 9445732873716808532038) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1384489) (lf 1144021520219095098) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 9371909854331165917228) (lf 876623) (lf 876623)) (node (lf 132506789388457) (lf 8560181037701221892104) (lf 132506789388457) (lf 132506789388457)) (lf 3326221))) (node (node (node (lf 110511187435657) (lf 3293533) (lf 110511187435657) (lf 110511187435657)) (node (lf 417811) (lf 109961767157790) (lf 417811) (lf 417811)) (node (lf 1108007568553951430) (lf 1112497968739041288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 111830139851395718072385586) (lf 8117414153830718210074) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 107214867136570) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026781) (lf 7896161310237346398232) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451415) (lf 882808889044140092) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114833147) (lf 8781650081564498575420) (lf 17114833147) (lf 17114833147))) (node (node (lf 122058542669974) (lf 1116979578335592478) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953559225) (lf 9150620974244193681436) (lf 12953559225) (lf 12953559225)) (node (lf 15906676963) (lf 1112516666208354398) (lf 15906676963) (lf 15906676963)) (node (lf 70926889590881) (lf 1153052355081388112) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15637749897) (lf 126457260564582) (lf 15637749897) (lf 15637749897)) (node (lf 1925339) (lf 9298023803242437673012) (lf 1925339) (lf 1925339)) (node (lf 893035) (lf 8781650052977196253192) (lf 893035) (lf 893035)) (lf 3277089)))) (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 1941677) (lf 1035951072684589152) (lf 1941677) (lf 1941677)) (node (lf 778319) (lf 1008922878186094676) (lf 778319) (lf 778319)) (node (lf 139104396091621) (lf 8191201122429109239820) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828892453707914) (lf 3244397) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1564857) (lf 837768496401563700) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 846775145632071692) (lf 6241869907) (lf 6241869907)) (node (lf 8121131093) (lf 990876586591518746) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008792731) (lf 702645114081869848) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187741) (lf 9150341751067296202780) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338141) (lf 990899682174271556) (lf 6510338141) (lf 6510338141)) (node (lf 141304224768237) (lf 8191345268403510935620) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1368227) (lf 109964250415148) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 1026930677478359080) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777095) (lf 7305604282303086018568) (lf 131407277777095) (lf 131407277777095)) (lf 141304224686273))) (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 130854635823270) (lf 136355549569144) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324271) (lf 8560181039900245147660) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 4362543145) (lf 126457260146790) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605909) (lf 999897532962947084) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443547829) (lf 7305793462074738245692) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241361933) (lf 878300893853155356) (lf 6241361933) (lf 6241361933)) (node (lf 9298023808194401632412) (lf 900822190524940316) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345490653) (lf 990900781685899334) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131228) (lf 1044943972181082182) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3154452519) (lf 1026927929504596020) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489704943750) (lf 7084387488397454164012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404901) (lf 9445579717244617195528) (lf 132506789404901) (lf 132506789404901)) (lf 3547567))) (node (node (node (lf 891803995751907463) (lf 3260753) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 16174817449) (lf 109961632940060) (lf 16174817449) (lf 16174817449)) (node (lf 16443416773) (lf 630578718045208584) (lf 16443416773) (lf 16443416773)) (node (lf 9372022478413690945710) (lf 8707863078881247084556) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080579607) (lf 83572548526104) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 138554572406908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717709) (lf 891811142845382682) (lf 139103053717709) (lf 139103053717709)) (node (lf 141303956283625) (lf 999902477678149692) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 253979) (lf 1116999920441557020) (lf 253979) (lf 253979)) (node (lf 12819325087) (lf 8486457122796149047324) (lf 12819325087) (lf 12819325087)) (node (lf 59930430972003) (lf 135805524607056) (lf 59930430972003) (lf 59930430972003)) (node (lf 140203773386943) (lf 1044956066809086032) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10920940896786378440712) (lf 1008913531800387648) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1486246157188972610) (lf 1117024660526923820) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 136905372803273) (lf 990866690986868744) (lf 136905372803273) (lf 136905372803273)) (lf 3260687))) (node (node (node (lf 900803498022609030) (lf 3244383) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466515) (lf 837761899331797032) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 135798813491208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 8781496940485470027802) (lf 2007251) (lf 2007251))) (node (node (lf 3825410057) (lf 13423370384) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860085) (lf 9150548914451132366872) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862871) (lf 990895284127760444) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 9445777904215524180028) (lf 17114816731) (lf 17114816731))) (node (node (lf 4362330137) (lf 878304193193394216) (lf 4362330137) (lf 4362330137)) (node (lf 1153027620231151800) (lf 9298275991627431346204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134705812644037) (lf 1062977063395098728) (lf 134705812644037) (lf 134705812644037)) (node (lf 14167680482238421467232) (lf 9445732885811436437596) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 128105521160329) (lf 136352864755832) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832738501) (lf 9298167918430513791028) (lf 14832738501) (lf 14832738501)) (node (lf 15906726115) (lf 9445795890026731372552) (lf 15906726115) (lf 15906726115)) (lf 3424553)))) (node (node (node (node (lf 548883) (lf 3195197) (lf 548883) (lf 548883)) (node (lf 12684992653) (lf 1117015865977405536) (lf 12684992653) (lf 12684992653)) (node (lf 16040845519) (lf 1117010368754810966) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091565) (lf 9445579719443640451084) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 148439304617990) (lf 3285391) (lf 148439304617990) (lf 148439304617990)) (node (lf 1564851) (lf 1135006071808557108) (lf 1564851) (lf 1564851)) (node (lf 104576584825608357357961242) (lf 1112496869495832588) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566517) (lf 1071941381092147226) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043492070650799079562) (lf 954870333587488792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021045) (lf 7084324429206577840156) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338129) (lf 1044942877702815812) (lf 6510338129) (lf 6510338129)) (node (lf 139105067180221) (lf 9445723865418042146884) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12148121763) (lf 1135014320024813612) (lf 12148121763) (lf 12148121763)) (node (lf 1026937276964839618) (lf 1135017068535447592) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143297191) (lf 8559982879317617229832) (lf 131407143297191) (lf 131407143297191)) (lf 141303956119745))) (node (node (node (lf 4630618117) (lf 3260743) (lf 4630618117) (lf 4630618117)) (node (lf 12953444521) (lf 1144050657881211000) (lf 12953444521) (lf 12953444521)) (node (lf 8043744303020015894674) (lf 9150621006130030886998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584176538449985582) (lf 990868890010124300) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12147990675) (lf 3375485) (lf 12147990675) (lf 12147990675)) (node (lf 8120639529) (lf 139651399680126) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 1062926485121556492) (lf 68725987057693) (lf 68725987057693)) (node (lf 974951) (lf 8560172059089269456956) (lf 974951) (lf 974951))) (node (node (lf 12684861595) (lf 878307490923020316) (lf 12684861595) (lf 12684861595)) (node (lf 4362592303) (lf 9297996768450533867548) (lf 4362592303) (lf 4362592303)) (node (lf 17181712606) (lf 1062958375723958342) (lf 17181712606) (lf 17181712606)) (node (lf 9335178535360133824700) (lf 8191345269503022563398) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766215) (lf 1135014320561684532) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 8265006130714777223212) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 8191237149027105013768) (lf 136905372803303) (lf 136905372803303)) (lf 3227913))) (node (node (node (lf 1188972292462395396) (lf 3227993) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1080969475363537064) (lf 1035913685866692636) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 6376054855) (lf 806229004821676040) (lf 6376054855) (lf 6376054855)) (node (lf 141303419363561) (lf 8781695091172493295628) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671562903) (lf 86871083409438) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844221082) (lf 8264843990133075312664) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976811344028) (lf 1112510064575086618) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315284664) (lf 1153024867290447932) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 778271) (lf 774706006654812190) (lf 778271) (lf 778271)) (node (lf 17114325151) (lf 9371909845535072895004) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971973) (lf 140754065293392) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881518900173848766) (lf 1062971565098647632) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11342766217) (lf 1116999922857476160) (lf 11342766217) (lf 11342766217)) (node (lf 1925325) (lf 1117002670428586030) (lf 1925325) (lf 1925325)) (node (lf 9150666052579048063144) (lf 1071931485487497224) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162395))) (node (node (node (lf 1155211) (lf 3514795) (lf 1155211) (lf 1155211)) (node (lf 1387172460931489842) (lf 131952670801960) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 8120967255) (lf 1112510063367127048) (lf 8120967255) (lf 8120967255)) (node (lf 2023635) (lf 8117450182627737239578) (lf 2023635) (lf 2023635))) (node (node (lf 12416393353) (lf 123154966773827) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977645) (lf 900806797361922076) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612375) (lf 1112516663926652988) (lf 140202699612375) (lf 140202699612375)) (node (lf 9372081034554964132026) (lf 891820483728162884) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6509797401) (lf 963877533915988008) (lf 6509797401) (lf 6509797401)) (node (lf 680003) (lf 9371720695450234617886) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 6936606350433440595976) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002337) (lf 8781713149551467921500) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1342104577880981538) (lf 963886881576763476) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14832738445) (lf 1035937877941076026) (lf 14832738445) (lf 14832738445)) (node (lf 1126030764565946594) (lf 7305604284502109274124) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 131956697751652) (lf 1433647) (lf 1433647)) (node (lf 184724396580942) (lf 131956697792612) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368016167116) (lf 8191237151226128269324) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731932296) (lf 3391859) (lf 9731932296) (lf 9731932296)) (node (lf 1564823) (lf 1026922979286351930) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 1112497969007476748) (lf 14832853147) (lf 14832853147)) (node (lf 16980582645) (lf 8707854079378573721626) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 131954482806808) (lf 1286173) (lf 1286173)) (node (lf 106115557073053) (lf 9150359765465805717532) (lf 106115557073053) (lf 106115557073053)) (node (lf 794717) (lf 1062957272185798724) (lf 794717) (lf 794717)) (node (lf 141304224719037) (lf 9445732872617296904260) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15369347241) (lf 1026927929101942830) (lf 15369347241) (lf 15369347241)) (node (lf 12027664488512300269574) (lf 1080990365681238056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 7231970428395444469768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9482770506746634698944))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (node (lf 16174817455) (lf 1116976280136253464) (lf 16174817455) (lf 16174817455)) (node (lf 7852499029) (lf 1135039062526099552) (lf 7852499029) (lf 7852499029)) (node (lf 140203907735759) (lf 1071933684510752780) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295670937) (lf 3383707) (lf 14295670937) (lf 14295670937)) (node (lf 12953526425) (lf 1026943870007279712) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 1071933684510515212) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023655) (lf 891816085681651772) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730843) (lf 954870333855924252) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228243487) (lf 9298023790048298139676) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 1153057307581481030) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634747998) (lf 9445723866517553774662) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11745419399) (lf 1035935129162006586) (lf 11745419399) (lf 11745419399)) (node (lf 1044945627757707400) (lf 1035937877001551916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915945) (lf 9445615746041636225032) (lf 136904835915945) (lf 136904835915945)) (lf 3195149))) (node (node (node (lf 110510650499207) (lf 3178845) (lf 110510650499207) (lf 110510650499207)) (node (lf 1080969475229286544) (lf 774706006990356510) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 122609976631495) (lf 882803942382665736) (lf 122609976631495) (lf 122609976631495)) (node (lf 16175177961) (lf 9445804899425009385484) (lf 16175177961) (lf 16175177961))) (node (node (lf 14429642899) (lf 94567664803884) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 963880281621315608) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 1112518860668239898) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 8781641074365243818044) (lf 8523849851) (lf 8523849851))) (node (node (lf 104464276209814) (lf 878307491057238046) (lf 104464276209814) (lf 104464276209814)) (node (lf 8657575997) (lf 9371954881531346681884) (lf 8657575997) (lf 8657575997)) (node (lf 13134604255219359170628) (lf 1044956067815817308) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 70927023841345) (lf 1071984262045827152) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1384585) (lf 117661167542358) (lf 1384585) (lf 1384585)) (node (lf 1925327) (lf 7084387492795500675124) (lf 1925327) (lf 1925327)) (node (lf 9150666052578913616040) (lf 8707854069482969071624) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3326235))) (node (node (node (lf 147337511018500) (lf 3457381) (lf 147337511018500) (lf 147337511018500)) (node (lf 16443187381) (lf 109962706681900) (lf 16443187381) (lf 16443187381)) (node (lf 6510256153) (lf 1112518859460280328) (lf 6510256153) (lf 6510256153)) (node (lf 2056371) (lf 8781532969282489057306) (lf 2056371) (lf 2056371))) (node (node (lf 50029859676187) (lf 126456924602470) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723839311917) (lf 9371657643955939688476) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194654) (lf 1112518862949941308) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889558125) (lf 8781541999571487998020) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1297089471254331416) (lf 131954482937896) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1728707) (lf 9150593953745941037086) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 8117197971152999383048) (lf 1892455) (lf 1892455)) (node (lf 141304358969537) (lf 9445777922907221852254) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1342130966965370914) (lf 1117009268907638868) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5436465223) (lf 1008916280579457088) (lf 5436465223) (lf 5436465223)) (node (lf 68726792429613) (lf 8559982881516640485388) (lf 68726792429613) (lf 68726792429613)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 59927477723149) (lf 1117010368419266646) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731143) (lf 9371954901322555981888) (lf 7449731143) (lf 7449731143)) (node (lf 132507057873125) (lf 7305757406889440149516) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 774704907479523466) (lf 3309929) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 466983) (lf 837765197866680366) (lf 466983) (lf 466983)) (node (lf 1549304248956256280) (lf 806229005090111500) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2007157) (lf 8707755000186771390490) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426501156891) (lf 138551552508028) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 95509714830349899919622172) (lf 8412471988117571960860) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510338141) (lf 1112497972765573188) (lf 6510338141) (lf 6510338141)) (node (lf 68726792364093) (lf 1062957271447371844) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1335331) (lf 837764098019508268) (lf 1335331) (lf 1335331)) (node (lf 1459221259480481796) (lf 9297996775047603634216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108203214782563847118798886) (lf 9445363544462503018504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224751841))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 7449600047) (lf 1117019164512288870) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1135043458961997944) (lf 6107619411) (lf 6107619411)) (node (lf 9298240007367613317292) (lf 891789697402585100) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1728659) (lf 3408249) (lf 1728659) (lf 1728659)) (node (lf 4362543157) (lf 131954281414720) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 990868891822161932) (lf 16846119067) (lf 16846119067)) (node (lf 16980549845) (lf 8781695098869074690074) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069837) (lf 756690508633669660) (lf 51129237069837) (lf 51129237069837)) (node (lf 7084401006900703232156) (lf 7084360458003596869660) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 794705) (lf 1153057307447263300) (lf 794705) (lf 794705)) (node (lf 139104664527037) (lf 9445795923012080205892) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125356406538402) (lf 878307492533633076) (lf 125356406538402) (lf 125356406538402)) (node (lf 7896134315035445444742) (lf 900818893063749676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 8560136001704948105224) (lf 66527500754985) (lf 66527500754985)) (lf 3227907))) (node (node (node (lf 13355786375) (lf 3178833) (lf 13355786375) (lf 13355786375)) (node (lf 16174817453) (lf 810733704497758236) (lf 16174817453) (lf 16174817453)) (node (lf 134705007206597) (lf 1080990369707769956) (lf 134705007206597) (lf 134705007206597)) (node (lf 8855513644349823500462) (lf 8781641047976964751372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116560313417874) (lf 3277185) (lf 116560313417874) (lf 116560313417874)) (node (lf 9150449853405299277976) (lf 1144039659342381156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928797) (lf 1112492472388780058) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034793) (lf 8781541995173441486908) (lf 8658034793) (lf 8658034793))) (node (node (lf 990895282651873420) (lf 131951865454620) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 1117002669220626460) (lf 12953575583) (lf 12953575583)) (node (lf 15772442787) (lf 129749620490291) (lf 15772442787) (lf 15772442787)) (node (lf 141304358887647) (lf 8707908146763358076998) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1333096278779019272) (lf 109964250579008) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 745539) (lf 9150593961442522431532) (lf 745539) (lf 745539)) (node (lf 136904835899593) (lf 8707754990291166740488) (lf 136904835899593) (lf 136904835899593)) (lf 3162383))) (node (node (node (lf 110512261177481) (lf 3342685) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482931) (lf 1008893187614048286) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951382) (lf 74772159815688) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 8191201130125690634266) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 105562781081664) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 8265096191712208519192) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 1112496872717058108) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599019) (lf 9445732868219250393148) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080612377) (lf 1116999920575774750) (lf 2080612377) (lf 2080612377)) (node (lf 141300197728441) (lf 1117024659453181980) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369789637) (lf 1062971569863491678) (lf 15369789637) (lf 15369789637)) (node (lf 70926889590849) (lf 8560289170271767347292) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12416524425) (lf 16107765899) (lf 12416524425) (lf 12416524425)) (node (lf 1794187) (lf 1035937877538422836) (lf 1794187) (lf 1794187)) (node (lf 909419) (lf 9445732839631948070920) (lf 909419) (lf 909419)) (lf 3326241)))) (node (node (node (node (lf 286727) (lf 3359035) (lf 286727) (lf 286727)) (node (lf 12684992653) (lf 131956428505155) (lf 12684992653) (lf 12684992653)) (node (lf 909391) (lf 1035944475950366804) (lf 909391) (lf 909391)) (node (lf 132507057823949) (lf 8560136003903971360780) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3154370567) (lf 3260781) (lf 3154370567) (lf 3154370567)) (node (lf 1515687) (lf 864790094165835828) (lf 1515687) (lf 1515687)) (node (lf 8255152219) (lf 846753703746043916) (lf 8255152219) (lf 8255152219)) (node (lf 8121131061) (lf 999883785980477466) (lf 8121131061) (lf 8121131061))) (node (node (lf 102815008776339) (lf 878287699444989976) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472891) (lf 9297915703657241051164) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338129) (lf 1112510067393658948) (lf 6510338129) (lf 6510338129)) (node (lf 141304224768221) (lf 8560280149878373056580) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1859747) (lf 1035935128222482476) (lf 1859747) (lf 1859747)) (node (lf 954875284611965122) (lf 1035937876733116456) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407277777063) (lf 693629114774667272) (lf 131407277777063) (lf 131407277777063)) (lf 141304224555201))) (node (node (node (lf 873787397950750854) (lf 3162439) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12953444525) (lf 138554572824700) (lf 12953444525) (lf 12953444525)) (node (lf 14698602707) (lf 9150593983432754987092) (lf 14698602707) (lf 14698602707)) (node (lf 69826438291503) (lf 8707754992490189996044) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537345171) (lf 3539321) (lf 10537345171) (lf 10537345171)) (node (lf 4362543129) (lf 16107765904) (lf 4362543129) (lf 4362543129)) (node (lf 51133398294557) (lf 999876091076919308) (lf 51133398294557) (lf 51133398294557)) (node (lf 16443416757) (lf 882808886426894396) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241624093) (lf 837755301926486044) (lf 6241624093) (lf 6241624093)) (node (lf 9298010295745849426076) (lf 7822257242551085383708) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140752589668572) (lf 1112510067527876678) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345131196) (lf 1062958370958999622) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6912548903) (lf 1035935128759353396) (lf 6912548903) (lf 6912548903)) (node (lf 128106595147973) (lf 900822191598682156) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835916005) (lf 7305793433487435923464) (lf 136904835916005) (lf 136904835916005)) (lf 3383707))) (node (node (node (lf 1122313) (lf 3293521) (lf 1122313) (lf 1122313)) (node (lf 16174620817) (lf 954848892573876252) (lf 16174620817) (lf 16174620817)) (node (lf 1098999269653364932) (lf 806221308240166920) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192107241) (lf 8781650055176219508748) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838675991) (lf 107212585435160) (lf 5838675991) (lf 5838675991)) (node (lf 105016045559963) (lf 6198808653873847435288) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053717661) (lf 98416626106394) (lf 139103053717661) (lf 139103053717661)) (node (lf 141303956185273) (lf 1044938474622943292) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375596059) (lf 1135014318951071772) (lf 6375596059) (lf 6375596059)) (node (lf 17114325179) (lf 9150539909450900865052) (lf 17114325179) (lf 17114325179)) (node (lf 57731139264581) (lf 130853897093200) (lf 57731139264581) (lf 57731139264581)) (node (lf 9445881521099734106334) (lf 1062970465587003472) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10920940896786378440712) (lf 1026927930309902400) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695949) (lf 9150422825756193669166) (lf 1695949) (lf 1695949)) (node (lf 136905372803241) (lf 999873890375827464) (lf 136905372803241) (lf 136905372803241)) (lf 3293455))) (node (node (node (lf 900812294115631238) (lf 3277151) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1482805) (lf 109962438246440) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 990866690986631176) (lf 6510272597) (lf 6510272597)) (node (lf 2007219) (lf 9445579727140221845530) (lf 2007219) (lf 2007219))) (node (node (lf 204809) (lf 116561319952468) (lf 204809) (lf 204809)) (node (lf 33539064438813) (lf 1080987066072563736) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025162911) (lf 1112510066856788028) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 8781713131959281877052) (lf 17114816699) (lf 17114816699))) (node (node (lf 6509813785) (lf 878307491728326696) (lf 6509813785) (lf 6509813785)) (node (lf 1597507) (lf 6862963501421172195358) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1112518865902731368) (lf 16443580645) (lf 16443580645)) (node (lf 14167680482238421270592) (lf 8707908158857985982556) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 3959808045) (lf 136352865214584) (lf 3959808045) (lf 3959808045)) (node (lf 15906480325) (lf 9298276004821570879540) (lf 15906480325) (lf 15906480325)) (node (lf 16846266603) (lf 9445804897225986129928) (lf 16846266603) (lf 16846266603)) (lf 3457321)))) (node (node (node (node (lf 548899) (lf 3309885) (lf 548899) (lf 548899)) (node (lf 15906349229) (lf 1135030264486920288) (lf 15906349229) (lf 15906349229)) (node (lf 184724396580942) (lf 131956429357152) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127590605) (lf 7305793435686459179020) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 148439304618014) (lf 3309935) (lf 148439304618014) (lf 148439304618014)) (node (lf 1466535) (lf 864793392700719162) (lf 1466535) (lf 1466535)) (node (lf 14967087323) (lf 891789696731340812) (lf 14967087323) (lf 14967087323)) (node (lf 7852564565) (lf 1153006175592775706) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043618172539944263818) (lf 963877532842246168) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100906021021) (lf 900814493943431196) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838175) (lf 1112516664463523908) (lf 8657838175) (lf 8657838175)) (node (lf 139105067049149) (lf 8560289157077627813956) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15369347235) (lf 1144021519279570988) (lf 15369347235) (lf 15369347235)) (node (lf 1630279) (lf 1144024267790204968) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 8707556831907562078216) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141303419248833))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 11745435793) (lf 1144052856904466556) (lf 11745435793) (lf 11745435793)) (node (lf 1744981) (lf 1080989269927690336) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 999876089399083020) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295670931) (lf 3391869) (lf 14295670931) (lf 14295670931)) (node (lf 12953526453) (lf 1008922874427998292) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 1062947927746248716) (lf 68725718556701) (lf 68725718556701)) (node (lf 974935) (lf 8707746011679214305340) (lf 974935) (lf 974935))) (node (node (lf 14832345243) (lf 109961632899100) (lf 14832345243) (lf 14832345243)) (node (lf 4362592287) (lf 9371783744745506291740) (lf 4362592287) (lf 4362592287)) (node (lf 17181712604) (lf 1112518863621029958) (lf 17181712604) (lf 17181712604)) (node (lf 9445872510601273245884) (lf 8560280150977884684358) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503532199) (lf 878307492936286266) (lf 15503532199) (lf 15503532199)) (node (lf 127556839325892) (lf 9298023798844391161900) (lf 127556839325892) (lf 127556839325892)) (node (lf 132506789404873) (lf 8560172030501967134728) (lf 132506789404873) (lf 132506789404873)) (lf 3260681))) (node (node (node (lf 1188972293469052934) (lf 3277145) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1080959579624636560) (lf 131951865495580) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 6376054807) (lf 1112473779482869768) (lf 6376054807) (lf 6376054807)) (node (lf 16175194345) (lf 9445777877827245113356) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268893319) (lf 86871082819614) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065261234) (lf 6862900447727854010392) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811278492) (lf 999897533902471194) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1121531563521933496) (lf 8191345264005464424508) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375596059) (lf 783713205909569566) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588751483038) (lf 8486511165991677591580) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 64328477483077) (lf 999920075568562268) (lf 64328477483077) (lf 64328477483077)) (node (lf 2105473) (lf 1071978764487606352) (lf 2105473) (lf 2105473))) (node (node (lf 11342766217) (lf 1135014321366990912) (lf 11342766217) (lf 11342766217)) (node (lf 1679499) (lf 1144024268192858158) (lf 1679499) (lf 1679499)) (node (lf 8855486620552901755048) (lf 1152996279988125704) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195163))) (node (node (node (lf 1269899) (lf 3195235) (lf 1269899) (lf 1269899)) (node (lf 12685090997) (lf 1116985076229275688) (lf 12685090997) (lf 12685090997)) (node (lf 6510272537) (lf 999897532694511624) (lf 6510272537) (lf 6510272537)) (node (lf 2023603) (lf 8191237158922709663770) (lf 2023603) (lf 2023603))) (node (node (lf 101165338640520) (lf 123158389719136) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977629) (lf 7895918118056491204636) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 1062952873400696883) (lf 140202699579551) (lf 140202699579551)) (node (lf 2072701) (lf 8117459212916736180292) (lf 2072701) (lf 2072701))) (node (node (lf 6510092317) (lf 1008913530189774888) (lf 6510092317) (lf 6510092317)) (node (lf 811075) (lf 900822190659158046) (lf 811075) (lf 811075)) (node (lf 15906676933) (lf 7231754255613330292744) (lf 15906676933) (lf 15906676933)) (node (lf 141304359002305) (lf 9445795936206219739228) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1342130966160048162) (lf 1008922877850550356) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15906480269) (lf 9150593969139103825978) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 693631313797922828) (lf 1941613) (lf 1941613)) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 385063) (lf 1117018065000661092) (lf 385063) (lf 385063)) (node (lf 184724396580942) (lf 1117018065336205412) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368016167084) (lf 8560172032700990390284) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 2023615) (lf 1116994971833925690) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 98415686582284) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 8781641055673546145818) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946378253) (lf 1116999920173121560) (lf 1946378253) (lf 1946378253)) (node (lf 139101174472861) (lf 9297933718055750565916) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313297) (lf 1112518863486812228) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224653533) (lf 8707908145663846449220) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15369412777) (lf 131954482987054) (lf 15369412777) (lf 15369412777)) (node (lf 12027736546106338197510) (lf 1117024660258488360) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 7305757404690416893960) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770504547611443392))) (node (node (node (lf 319495) (lf 3244363) (lf 319495) (lf 319495)) (node (lf 16174669969) (lf 711654512695427100) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045637) (lf 1144046261780856928) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735727) (lf 1152998479011381260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295670941) (lf 3408255) (lf 14295670941) (lf 14295670941)) (node (lf 16711688377) (lf 131956428898400) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 1112519959240359948) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023639) (lf 8117459208518689669180) (lf 2023639) (lf 2023639))) (node (node (lf 12684861581) (lf 963856091493089308) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 963880281889751068) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 120958292295760) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634747966) (lf 8560289158177139441734) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503581351) (lf 131954483085370) (lf 15503581351) (lf 15503581351)) (node (lf 127556839325832) (lf 131954818514988) (lf 127556839325832) (lf 127556839325832)) (node (lf 128108608430249) (lf 891787498379329544) (lf 128108608430249) (lf 128108608430249)) (lf 3244301))) (node (node (node (lf 92919001325703) (lf 3195229) (lf 92919001325703) (lf 92919001325703)) (node (lf 434227) (lf 783713206245113886) (lf 434227) (lf 434227)) (node (lf 122609976631447) (lf 1112496869227397128) (lf 122609976631447) (lf 122609976631447)) (node (lf 17248952557) (lf 7231970438291049119770) (lf 17248952557) (lf 17248952557))) (node (node (lf 10671546503) (lf 107213927612460) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 1008916277895102488) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 1071955127940530202) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615707) (lf 9445723861019995635772) (lf 8389615707) (lf 8389615707))) (node (node (lf 122056462254230) (lf 109964250300446) (lf 122056462254230) (lf 122056462254230)) (node (lf 11806492703664705601592) (lf 8486529180390187106332) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108474425541) (lf 1112516666074136668) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808609) (lf 1153049056546455632) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1908905) (lf 123158724870211) (lf 1908905) (lf 1908905)) (node (lf 1695883) (lf 1080966177230372916) (lf 1695883) (lf 1695883)) (node (lf 1925227) (lf 8781641045777941495816) (lf 1925227) (lf 1925227)) (lf 3178785))) (node (node (node (lf 147337511141389) (lf 3359079) (lf 147337511141389) (lf 147337511141389)) (node (lf 1548469) (lf 1008900884195442732) (lf 1548469) (lf 1548469)) (node (lf 8120868889) (lf 1071931485487259656) (lf 8120868889) (lf 8120868889)) (node (lf 1859795) (lf 9445615755937240875034) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 16107307147) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311901) (lf 6862945485923151052828) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161129118) (lf 1112519962461585468) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889492573) (lf 9445624786226239815748) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10625756967207314882584) (lf 1116999921246863400) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 1859779) (lf 9371954882630858309662) (lf 1859779) (lf 1859779)) (node (lf 61029942616163) (lf 8190984947447971807240) (lf 61029942616163) (lf 61029942616163)) (node (lf 141304358904033) (lf 8781713150650979549278) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1417261) (lf 1135023667417153620) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 131954818678848) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441399517284) (lf 8707556834106585333772) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 286725) (lf 286725)) (node (lf 1548461) (lf 1135024766928781398) (lf 1548461) (lf 1548461)) (node (lf 647239) (lf 1144046259633373248) (lf 647239) (lf 647239)) (node (lf 139104396091627) (lf 846753701128798220) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918820095555379338) (lf 3178861) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123072213014) (lf 109962840899630) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 1112473779751305228) (lf 1794139) (lf 1794139)) (node (lf 8389599349) (lf 8781541976481743814682) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426366930962) (lf 139647641542782) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 95509714830349899516968988) (lf 8486258964412544385052) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051153) (lf 107764152664132) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672658419772) (lf 1071964470836330564) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 319523) (lf 878304193461829676) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 954873083440300072) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777123) (lf 6936669400828223897608) (lf 131407277777123) (lf 131407277777123)) (lf 141304224751809))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 1135033563021803622) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 1144050658216755320) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 8117459182130410602508) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 1135012668878323776) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 1112510063635562508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549813) (lf 8781713113267584204826) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569883) (lf 774704907143184412) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401697964) (lf 9297969746852769595420) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1056865) (lf 108863664291910) (lf 1056865) (lf 1056865)) (node (lf 139104664395965) (lf 990900775847329862) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125356406571170) (lf 109964250480692) (lf 125356406571170) (lf 125356406571170)) (node (lf 8486430125394151096454) (lf 8264952087519248678956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 8707709954294892953608) (lf 66527500738601) (lf 66527500738601)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 3211601) (lf 13355901063) (lf 13355901063)) (node (lf 16174653585) (lf 837755302262030364) (lf 16174653585) (lf 16174653585)) (node (lf 14832804037) (lf 1117024664285020260) (lf 14832804037) (lf 14832804037)) (node (lf 9372026984762365821102) (lf 9445723834631716569100) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 116560313417880) (lf 3309953) (lf 116560313417880) (lf 116560313417880)) (node (lf 1531963) (lf 131956831551590) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 882803943590625306) (lf 139103322218701) (lf 139103322218701)) (node (lf 8121032761) (lf 9445624781828193304636) (lf 8121032761) (lf 8121032761))) (node (node (lf 1302559) (lf 131954482839580) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 1135017067730141212) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 129754385449040) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358887615) (lf 8781713137456840015942) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1333122668064743462) (lf 954870336271843392) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 876611) (lf 9298167914032467279916) (lf 876611) (lf 876611)) (node (lf 136904835899561) (lf 8781541966586139164680) (lf 136904835899561) (lf 136904835899561)) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3162463) (lf 110512261243017) (lf 110512261243017)) (node (lf 1532083) (lf 1134993977180651550) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 98415418146824) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056437) (lf 8560136011600552755226) (lf 2056437) (lf 2056437))) (node (node (lf 204823) (lf 107215269789760) (lf 204823) (lf 204823)) (node (lf 33539064504365) (lf 9150539907251877609496) (lf 33539064504365) (lf 33539064504365)) (node (lf 105784551419033653416149022) (lf 103366106153020) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 8707908141265799938108) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362330141) (lf 1135014319085289502) (lf 4362330141) (lf 4362330141)) (node (lf 17248559293) (lf 1135039057962696732) (lf 17248559293) (lf 17248559293)) (node (lf 130307766132933) (lf 1112518865231642718) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889394241) (lf 8707863122861712195676) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15637881001) (lf 16107765827) (lf 15637881001) (lf 15637881001)) (node (lf 1925259) (lf 1117002670831239220) (lf 1925259) (lf 1925259)) (node (lf 1007723) (lf 8707908112678497615880) (lf 1007723) (lf 1007723)) (lf 3375401)))) (node (node (node (node (lf 548871) (lf 3440955) (lf 548871) (lf 548871)) (node (lf 15906349229) (lf 131956429316192) (lf 15906349229) (lf 15906349229)) (node (lf 14966972615) (lf 1117009269243183188) (lf 14966972615) (lf 14966972615)) (node (lf 132507057823917) (lf 8707709956493916209164) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 148437157003270) (lf 3309933) (lf 148437157003270) (lf 148437157003270)) (node (lf 1515671) (lf 109963243552820) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 1112492471449255948) (lf 6241869851) (lf 6241869851)) (node (lf 8389566565) (lf 1044919782925271066) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073901723) (lf 878307490654584856) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399665325) (lf 6641602571436743295004) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838175) (lf 999906881429028932) (lf 8657838175) (lf 8657838175)) (node (lf 141304224768189) (lf 8707854102468317904964) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12148088995) (lf 131954482970668) (lf 12148088995) (lf 12148088995)) (node (lf 1026932878649893058) (lf 131954818482216) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608413863) (lf 8117261021547782684680) (lf 128108608413863) (lf 128108608413863)) (lf 141303956250849))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 11745468561) (lf 139654084452478) (lf 11745468561) (lf 11745468561)) (node (lf 14430134419) (lf 1080987070233313366) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182222) (lf 8781541968785162420236) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12147957907) (lf 3187075) (lf 12147957907) (lf 12147957907)) (node (lf 8120705081) (lf 136352864796792) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 1112511163147206668) (lf 68725987057749) (lf 68725987057749)) (node (lf 991351) (lf 8117450201319434911804) (lf 991351) (lf 991351))) (node (node (lf 51131384569869) (lf 878304192388087836) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808193998979228) (lf 8264979100320919928860) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101313244) (lf 1112511167039520838) (lf 15101313244) (lf 15101313244)) (node (lf 9445872513900345000124) (lf 1071965570347958342) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6912598055) (lf 131954483036212) (lf 6912598055) (lf 6912598055)) (node (lf 110514274869385) (lf 9297996777246626889772) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608659657) (lf 882780299124572168) (lf 128108608659657) (lf 128108608659657)) (lf 3178761))) (node (node (node (lf 9740061028098481635332) (lf 3342673) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174817425) (lf 963856091828633628) (lf 16174817425) (lf 16174817425)) (node (lf 1761367) (lf 630578722608611336) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 9445732841830971326476) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838725143) (lf 85771571781660) (lf 5838725143) (lf 5838725143)) (node (lf 138001528627387) (lf 7084252369413516525592) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976811344076) (lf 135800021450778) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315284712) (lf 1062952873400860732) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 253975) (lf 1144021518205829148) (lf 253975) (lf 253975)) (node (lf 12819226783) (lf 8265105201110486532124) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520133) (lf 135805658841168) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099734106302) (lf 1071977664975962192) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1333122668064743432) (lf 1035935129564659776) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1679555) (lf 900825490267832366) (lf 1679555) (lf 1679555)) (node (lf 132506789159081) (lf 1044909887320621064) (lf 132506789159081) (lf 132506789159081)) (lf 3326223))) (node (node (node (lf 900812294652502150) (lf 3318163) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1387141674337476658) (lf 1008898685172187176) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 8120885333) (lf 990890333439754248) (lf 8120885333) (lf 8120885333)) (node (lf 2056439) (lf 7305793443383040573466) (lf 2056439) (lf 2056439))) (node (node (lf 466969) (lf 117660831580246) (lf 466969) (lf 466969)) (node (lf 68723570860077) (lf 9150593950447406153752) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025097375) (lf 1044938474622779443) (lf 123710025097375) (lf 123710025097375)) (node (lf 16846250171) (lf 9445795918614033694780) (lf 16846250171) (lf 16846250171))) (node (node (lf 6510092319) (lf 109964250382376) (lf 6510092319) (lf 6510092319)) (node (lf 565315) (lf 7895981169550786134046) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1112519965414375528) (lf 15638241477) (lf 15638241477)) (node (lf 14167680481138641207360) (lf 8781695135152958406748) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 7181033517) (lf 138551888470140) (lf 7181033517) (lf 7181033517)) (node (lf 13758931085) (lf 9298023806540972556346) (lf 13758931085) (lf 13758931085)) (node (lf 16040943843) (lf 6936669403027247153164) (lf 16040943843) (lf 16040943843)) (lf 3522857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906218125) (lf 1144037463741677664) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580942) (lf 1117015866312949856) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127590573) (lf 882782498147827724) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1216014783430770694) (lf 3482023) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1466519) (lf 109963646206010) (lf 1466519) (lf 1466519)) (node (lf 14832853203) (lf 891811141905858572) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 8191345245313766752282) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043618171440365453450) (lf 1008913529116033048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557138589) (lf 8264916049926136627228) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510321745) (lf 1062957271447273523) (lf 6510321745) (lf 6510321745)) (node (lf 141304224719085) (lf 8707863109667572662340) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15369412771) (lf 878307492130979886) (lf 15369412771) (lf 15369412771)) (node (lf 56630687948871) (lf 1080987067146305576) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 8781343808202534502408) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9482770506747171700960))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (node (lf 16174669993) (lf 711652313672171544) (lf 16174669993) (lf 16174669993)) (node (lf 6241820755) (lf 9150612004428334268512) (lf 6241820755) (lf 6241820755)) (node (lf 140203907735783) (lf 1044912086343876620) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147990681) (lf 3416479) (lf 12147990681) (lf 12147990681)) (node (lf 12416622745) (lf 1035944472192270420) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861204) (lf 1062926485860220940) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2040055) (lf 8781532987974186729532) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186381) (lf 109964250284060) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523358271) (lf 900825489059872796) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 1112519963132674118) (lf 6913040483) (lf 6913040483)) (node (lf 2089087) (lf 8707854103567829532742) (lf 2089087) (lf 2089087))) (node (node (lf 11745419427) (lf 109964250529850) (lf 11745419427) (lf 11745419427)) (node (lf 110514207752328) (lf 954873083708735532) (lf 110514207752328) (lf 110514207752328)) (node (lf 132506789404841) (lf 8707745983091911983112) (lf 132506789404841) (lf 132506789404841)) (lf 3326217))) (node (node (node (lf 1188972293469052932) (lf 3440987) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1080969475363537040) (lf 1116978479159509020) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 5839052823) (lf 846775145363636232) (lf 5839052823) (lf 5839052823)) (node (lf 17248952559) (lf 8781713105571002810380) (lf 17248952559) (lf 17248952559))) (node (node (lf 14429659287) (lf 107212988088350) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 9150395792063801491480) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298154428528259072156) (lf 1112516661644951578) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315186360) (lf 8560280145480326545468) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218076311) (lf 837756401438113822) (lf 122606218076311) (lf 122606218076311)) (node (lf 1581121) (lf 1080987066340999196) (lf 1581121) (lf 1581121)) (node (lf 64328745918533) (lf 1112511168515915868) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841401) (lf 1153043558988234832) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15637749927) (lf 1144021520621748288) (lf 15637749927) (lf 15637749927)) (node (lf 1695939) (lf 1080987067548958766) (lf 1695939) (lf 1695939)) (node (lf 9150634525732254580904) (lf 8191345235418162102280) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277083))) (node (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (node (lf 12685090997) (lf 783720902826508332) (lf 12685090997) (lf 12685090997)) (node (lf 8120885273) (lf 1112511162878771208) (lf 8120885273) (lf 8120885273)) (node (lf 2056419) (lf 8560172040397571784730) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 125353990381668) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 8264852999531353325596) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 1062952878165819452) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889607277) (lf 8560181070686570725444) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6510092313) (lf 1026913083346157608) (lf 6510092313) (lf 6510092313)) (node (lf 1614019) (lf 1008916278297755678) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 7305541231908302716936) (lf 16443547845) (lf 16443547845)) (node (lf 141304358969585) (lf 8707908159957497610334) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1342130966965370924) (lf 1035944475614822484) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1062970472097415308) (lf 9298194943326812946490) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792478821) (lf 8117261023746805940236) (lf 68726792478821) (lf 68726792478821)) (lf 3326251)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 516143) (lf 1135032463510175844) (lf 516143) (lf 516143)) (node (lf 22549364817) (lf 131956832010342) (lf 22549364817) (lf 22549364817)) (node (lf 8855504637150434525356) (lf 8707745985290935238668) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10109185075051814371347) (lf 3506547) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1368215) (lf 1135009370343440442) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 135799081926668) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 8560289133987883630618) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093878299) (lf 1135014318682636312) (lf 4093878299) (lf 4093878299)) (node (lf 103915996946589) (lf 900815593455075356) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510321745) (lf 1071964475467087940) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653501) (lf 8781695121958818873412) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15369412781) (lf 1116999921649516590) (lf 15369412781) (lf 15369412781)) (node (lf 127008023060679) (lf 9150368781461153497132) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 846751502105542664) (lf 1908841) (lf 1908841)) (lf 9482761497348356702400))) (node (node (node (lf 581639) (lf 3260747) (lf 581639) (lf 581639)) (node (lf 12953428137) (lf 756690508969213980) (lf 12953428137) (lf 12953428137)) (node (lf 121510330785989) (lf 9298276029010826690656) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773452463) (lf 8191345237617185357836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 98966516727954) (lf 3441023) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416524441) (lf 1117015862554853472) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 1153057303689166860) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2039929) (lf 8191246184813662093372) (lf 2039929) (lf 2039929))) (node (node (lf 14832345229) (lf 963877533110681628) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 1008916278163537948) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 135804450734160) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634616894) (lf 8707863110767084290118) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503515783) (lf 1116999922454822970) (lf 15503515783) (lf 15503515783)) (node (lf 127556839309448) (lf 1117002670294368300) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905372803301) (lf 8117459179931387346952) (lf 136905372803301) (lf 136905372803301)) (lf 3260685))) (node (node (node (lf 110511187370119) (lf 3244381) (lf 110511187370119) (lf 110511187370119)) (node (lf 483379) (lf 810734804009386014) (lf 483379) (lf 483379)) (node (lf 118211661586583) (lf 891787497708085256) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248952553) (lf 7305757414586021543962) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429708439) (lf 107214061830190) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 1117002668952191000) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 882808885621522483) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615675) (lf 8560289152679581302844) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552459926) (lf 1008893187278503966) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575613) (lf 1080989265364287516) (lf 12953575613) (lf 12953575613)) (node (lf 15638241507) (lf 1062970470351863900) (lf 15638241507) (lf 15638241507)) (node (lf 70927023808577) (lf 1071986461069115472) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12416524425) (lf 123158725681248) (lf 12416524425) (lf 12416524425)) (node (lf 1794243) (lf 9297996781644673400884) (lf 1794243) (lf 1794243)) (node (lf 7449976939) (lf 9445723832432693313544) (lf 7449976939) (lf 7449976939)) (lf 3211553))) (node (node (node (lf 1206988891270258692) (lf 3408231) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16443220149) (lf 1026915282704957484) (lf 16443220149) (lf 16443220149)) (node (lf 8120967193) (lf 1071931486091722760) (lf 8120967193) (lf 8120967193)) (node (lf 1859763) (lf 891797393983979546) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 16107724944) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661785629) (lf 900812294920142876) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918370892693662) (lf 1153024870713393212) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889492541) (lf 990899676335702084) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1297089473536049180) (lf 1135014319756378152) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1613893) (lf 900814494748737576) (lf 1613893) (lf 1613893)) (node (lf 57731273482311) (lf 8559919828922833928200) (lf 57731273482311) (lf 57731273482311)) (lf 141304358904001)) (node (node (lf 4094009357) (lf 1008923977362178134) (lf 4094009357) (lf 4094009357)) (node (lf 7449747535) (lf 1080987068756918336) (lf 7449747535) (lf 7449747535)) (node (lf 1639370194860933164) (lf 8781343810401557757964) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3473717))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 548869) (lf 548869)) (node (lf 1417357) (lf 1026943873429831776) (lf 1417357) (lf 1417357)) (node (lf 7449862223) (lf 9298276011418640646208) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639781) (lf 8117414146134136815628) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 918828891648401546) (lf 3195245) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1515699) (lf 1116988374764159022) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 846753699786547212) (lf 6376104027) (lf 6376104027)) (node (lf 8121131109) (lf 9445624763136495632410) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404369013426501148690) (lf 139651064135806) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557187765) (lf 1080956280014962716) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 135802840023108) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658288700) (lf 1153029265336959044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 811043) (lf 878307491996762156) (lf 811043) (lf 811043)) (node (lf 125907840344261) (lf 1008916278968844328) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608643271) (lf 7231817306008113594376) (lf 128108608643271) (lf 128108608643271)) (lf 141304224686305))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 1144040762276560998) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 8265105231896812109908) (lf 14698586323) (lf 14698586323)) (node (lf 61030076833839) (lf 8191246158425383026700) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 123158725263456) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 999876089398845452) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 9445795899922336022554) (lf 16443547861) (lf 16443547861))) (node (node (lf 4093878285) (lf 878296495806578716) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808194401697948) (lf 7084387479601361141788) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838161) (lf 135802974240838) (lf 8657838161) (lf 8657838161)) (node (lf 139104127525053) (lf 999907975236288582) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125356406571176) (lf 1008913530995081268) (lf 125356406571176) (lf 125356406571176)) (node (lf 8486466154191170060422) (lf 9297969755648862617644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598311524) (lf 8781496930589865377800) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 3244369) (lf 13356032135) (lf 13356032135)) (node (lf 12953395345) (lf 864776900026302492) (lf 12953395345) (lf 12953395345)) (node (lf 16443482325) (lf 1117024664419237990) (lf 16443482325) (lf 16443482325)) (node (lf 9372026984762097385646) (lf 8560289126291302236172) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1677910035) (lf 136348770959427) (lf 1677910035) (lf 1677910035)) (node (lf 4094124059) (lf 136355549151352) (lf 4094124059) (lf 4094124059)) (node (lf 139103322218653) (lf 1112496870435356698) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950943288) (lf 990895278289190972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2080595991) (lf 1116978478823964700) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 8412670146501176623132) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 129750358917200) (lf 1876069) (lf 1876069)) (node (lf 140204578824415) (lf 999920069864292432) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1333122667058085896) (lf 963877535526600768) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 876635) (lf 9371954890327439704108) (lf 876635) (lf 876635)) (node (lf 128108474212521) (lf 9445624753240890982408) (lf 128108474212521) (lf 128108474212521)) (lf 3244303))) (node (node (node (lf 756688309946753158) (lf 3211615) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1466531) (lf 774711504548495400) (lf 1466531) (lf 1466531)) (node (lf 1108007568553853078) (lf 74774777298952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007267) (lf 8707709964190497603610) (lf 2007267) (lf 2007267))) (node (node (lf 1677910025) (lf 13422952587) (lf 1677910025) (lf 1677910025)) (node (lf 33539064504349) (lf 8265105198911463276568) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664121374) (lf 135802303152188) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980598971) (lf 8781695117560772362300) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509813789) (lf 878296496611885096) (lf 6509813789) (lf 6509813789)) (node (lf 17248559289) (lf 1144046257217454108) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 1062977062656868403) (lf 15906709733) (lf 15906709733)) (node (lf 70926620958785) (lf 8781650099156684619868) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15637749897) (lf 16107765955) (lf 15637749897) (lf 15637749897)) (node (lf 8634058124478226382986) (lf 1080987067951611956) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040960235) (lf 8781713103371979554824) (lf 16040960235) (lf 16040960235)) (lf 3408169)))) (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 15906218125) (lf 1117015862219309152) (lf 15906218125) (lf 15906218125)) (node (lf 16040714439) (lf 1008923977697722454) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091597) (lf 8781496932788888633356) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 148439304486918) (lf 3342701) (lf 148439304486918) (lf 148439304486918)) (node (lf 2023609) (lf 1008905282241953844) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 882803942651101196) (lf 6376087579) (lf 6376087579)) (node (lf 8389566549) (lf 1062934181703188506) (lf 8389566549) (lf 8389566549))) (node (node (lf 6862900449933387776138) (lf 109964250251288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399665309) (lf 6862963500321660567580) (lf 103916399665309) (lf 103916399665309)) (node (lf 794719) (lf 1112511166905303108) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 8781641078763290329156) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15369314467) (lf 1116999921515298860) (lf 15369314467) (lf 15369314467)) (node (lf 1026937276696404162) (lf 1117002670025932840) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143526599) (lf 8191047997842755108872) (lf 131407143526599) (lf 131407143526599)) (lf 141303956250817))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 16174669997) (lf 1135043458626453624) (lf 16174669997) (lf 16174669997)) (node (lf 14698569875) (lf 9150593984532266614870) (lf 14698569875) (lf 14698569875)) (node (lf 13503516619794991923246) (lf 9445624755439914237964) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295441555) (lf 3219847) (lf 14295441555) (lf 14295441555)) (node (lf 3825541145) (lf 138551888052348) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 1112516660705427468) (lf 53332555767837) (lf 53332555767837)) (node (lf 1040503) (lf 8191237177614407335996) (lf 1040503) (lf 1040503))) (node (node (lf 10537361549) (lf 864776899690758172) (lf 10537361549) (lf 10537361549)) (node (lf 4362592315) (lf 9150422815860589019164) (lf 4362592315) (lf 4362592315)) (node (lf 140752589668572) (lf 1112516664597741638) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513899808129212) (lf 1153030364848586822) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11342766243) (lf 1116999922052169780) (lf 11342766243) (lf 11342766243)) (node (lf 128106595147913) (lf 900825490133614636) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608659625) (lf 8117450172732132589576) (lf 128108608659625) (lf 128108608659625)) (lf 3211529))) (node (node (node (lf 1188963496369373188) (lf 3211609) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 864786797510852752) (lf 1008892088102420508) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 5839151175) (lf 1112466082901360648) (lf 5839151175) (lf 5839151175)) (node (lf 16175194349) (lf 8707908114877520871436) (lf 16175194349) (lf 16175194349))) (node (node (lf 10268893331) (lf 107212853870620) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 900805697581842456) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265136760400524181660) (lf 990890334647713818) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445854497302812360888) (lf 1071960072789819452) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 516127) (lf 878294296917508126) (lf 516127) (lf 516127)) (node (lf 17114325167) (lf 9150548916650155622428) (lf 17114325167) (lf 17114325167)) (node (lf 64328745951333) (lf 140749501890640) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881521099733975230) (lf 1153042459476590672) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1384615) (lf 131954483134528) (lf 1384615) (lf 1384615)) (node (lf 1794253) (lf 1008916279371497518) (lf 1794253) (lf 1794253)) (node (lf 136904835670185) (lf 1062924286098538504) (lf 136904835670185) (lf 136904835670185)) (lf 3358995))) (node (node (node (lf 900812294652559497) (lf 3342687) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11363716799950966136882) (lf 1035920282936459304) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839167513) (lf 990866692798906376) (lf 5839167513) (lf 5839167513)) (node (lf 2023651) (lf 882790194729222170) (lf 2023651) (lf 2023651))) (node (node (lf 10268893321) (lf 123154967126112) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860061) (lf 6862900449926877265948) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862815) (lf 1044938475629772860) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846119099) (lf 9445804925813288452156) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362313753) (lf 954870334661230632) (lf 4362313753) (lf 4362313753)) (node (lf 581699) (lf 8264916051025648255006) (lf 581699) (lf 581699)) (node (lf 134706081079493) (lf 5682227753418909384712) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002361) (lf 9445777921807710224476) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7181131821) (lf 139651400097918) (lf 7181131821) (lf 7181131821)) (node (lf 15906611405) (lf 963880283903017018) (lf 15906611405) (lf 15906611405)) (node (lf 16846282987) (lf 7231817308207136849932) (lf 16846282987) (lf 16846282987)) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 131956697292900) (lf 130304812884109) (lf 130304812884109)) (node (lf 22549241934) (lf 1035953272043389028) (lf 22549241934) (lf 22549241934)) (node (lf 130307497500845) (lf 8117450174931155845132) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731940489) (lf 3359091) (lf 9731940489) (lf 9731940489)) (node (lf 1564839) (lf 1008908580776837178) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 891789700019830796) (lf 16846135515) (lf 16846135515)) (node (lf 7852433461) (lf 8560280126788628873242) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043618172539877081226) (lf 1035935126880305176) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472885) (lf 8486276978811053899804) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838173) (lf 1062957276212330564) (lf 8657838173) (lf 8657838173)) (node (lf 141304224719069) (lf 8781650085962545086532) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12148121769) (lf 109964250431534) (lf 12148121769) (lf 12148121769)) (node (lf 12027736550504854511682) (lf 1080989266169593896) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076843046387410583718) (lf 9445426594857286320136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9482770506747171700928))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 12953444497) (lf 1008889889079164952) (lf 12953444497) (lf 12953444497)) (node (lf 6241820741) (lf 1117024664016584800) (lf 6241820741) (lf 6241820741)) (node (lf 132507192058031) (lf 1062926485121794060) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295474329) (lf 3539325) (lf 14295474329) (lf 14295474329)) (node (lf 16711622837) (lf 1008923973939626070) (lf 16711622837) (lf 16711622837)) (node (lf 12839366271999406669852) (lf 1112518859728715788) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089207) (lf 9445615774628938547260) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230797) (lf 954848892238331932) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341791) (lf 8265006121918684200988) (lf 4228341791) (lf 4228341791)) (node (lf 106993846205060452603936802) (lf 1153030368271532102) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70927023726687) (lf 8781641079862801956934) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503515811) (lf 1008913531397734458) (lf 15503515811) (lf 15503515811)) (node (lf 1044945627757707400) (lf 963880282963492908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 8781532959386884407304) (lf 136904835915977) (lf 136904835915977)) (lf 3178765))) (node (node (node (lf 84122371432583) (lf 3490139) (lf 84122371432583) (lf 84122371432583)) (node (lf 1080969475363504272) (lf 1134992877669023772) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 52232641470535) (lf 1112492471180820488) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419347177) (lf 9445795892225754628108) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671546515) (lf 107213659177000) (lf 10671546515) (lf 10671546515)) (node (lf 1126003273486450842) (lf 8265006119719660945432) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976408625308) (lf 1062947928685772826) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056315) (lf 8707854098070271393852) (lf 2056315) (lf 2056315))) (node (node (lf 122608365592731) (lf 878304192522305566) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362575929) (lf 9150593952646429409308) (lf 4362575929) (lf 4362575929)) (node (lf 13134604257418583777378) (lf 1044956066809086003) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023841377) (lf 1062977062656868432) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1515689) (lf 116561655914580) (lf 1515689) (lf 1515689)) (node (lf 1794255) (lf 9150593962542034059310) (lf 1794255) (lf 1794255)) (node (lf 9150666052579047833768) (lf 8560280116893024223240) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293467))) (node (node (node (lf 147336437276676) (lf 3391845) (lf 147336437276676) (lf 147336437276676)) (node (lf 1515701) (lf 837764098355052588) (lf 1515701) (lf 1515701)) (node (lf 8120967253) (lf 1062947927477813256) (lf 8120967253) (lf 8120967253)) (node (lf 2056403) (lf 8707745992987516633114) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 125357412974692) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221912093) (lf 9297870667660967264284) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265145767599913156766) (lf 1062952874139287612) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68727732019261) (lf 8707755023276515573828) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1297071879068287000) (lf 1026927928699289640) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1630403) (lf 8412724190796216795166) (lf 1630403) (lf 1630403)) (node (lf 9003074085041039229124) (lf 630578719991365640) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358969569) (lf 8781695136252470034526) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1342130966965354530) (lf 131955624009812) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695823) (lf 9298276008120105762874) (lf 1695823) (lf 1695823)) (node (lf 68726792478765) (lf 8191048000041778364428) (lf 68726792478765) (lf 68726792478765)) (lf 3375413)))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 909359) (lf 1144039662764933220) (lf 909359) (lf 909359)) (node (lf 5839167571) (lf 1117019164847833190) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 8781532961585907662860) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237139) (lf 3539315) (lf 1237139) (lf 1237139)) (node (lf 2023575) (lf 109964048859200) (lf 2023575) (lf 2023575)) (node (lf 14967070875) (lf 990868890009886732) (lf 14967070875) (lf 14967070875)) (node (lf 16712114357) (lf 8707863086577828479002) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361947) (lf 711654512359882780) (lf 6241361947) (lf 6241361947)) (node (lf 139100905971869) (lf 8264925057125391384604) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838173) (lf 1112519962998456388) (lf 8657838173) (lf 8657838173)) (node (lf 141304224522429) (lf 9445777908613570691140) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 98967590600866) (lf 1135014320159031342) (lf 98967590600866) (lf 98967590600866)) (node (lf 127007083520135) (lf 6862999537914772619308) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500755045) (lf 8117414143935113560072) (lf 66527500755045) (lf 66527500755045)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 16174653609) (lf 774704907478728732) (lf 16174653609) (lf 16174653609)) (node (lf 14832804051) (lf 9372063005305799114848) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762366017742) (lf 8560280119092047478796) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116558702772370) (lf 3178881) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622825) (lf 1135030261064368224) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928845) (lf 846761396367941658) (lf 123709890928845) (lf 123709890928845)) (node (lf 8658034805) (lf 8560181066288524214332) (lf 8658034805) (lf 8658034805))) (node (node (lf 14832607389) (lf 1008892087766876188) (lf 14832607389) (lf 14832607389)) (node (lf 12953575611) (lf 1035937875927810076) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 127555362160720) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985967) (lf 8781650087062056714310) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8486285992611741450374) (lf 1135014320964337722) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 8265105209906579554348) (lf 745551) (lf 745551)) (node (lf 132506789388489) (lf 8191246156226359771144) (lf 132506789388489) (lf 132506789388489)) (lf 3293453))) (node (node (node (lf 92919001391241) (lf 3277149) (lf 92919001391241) (lf 92919001391241)) (node (lf 417827) (lf 837756401773658142) (lf 417827) (lf 417827)) (node (lf 122609976533143) (lf 891787500996575240) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011731837160) (lf 846761397710192666) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642887) (lf 107214464483380) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 1135017067461705752) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701855) (lf 882808893070671932) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833435) (lf 8707863105269526151228) (lf 8523833435) (lf 8523833435))) (node (node (lf 122058542669978) (lf 131954482855966) (lf 122058542669978) (lf 122058542669978)) (node (lf 17248559295) (lf 9150611967044938924060) (lf 17248559295) (lf 17248559295)) (node (lf 130307497681093) (lf 1112518865097424988) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023611969) (lf 1153051255569743952) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15637881001) (lf 125357748936804) (lf 15637881001) (lf 15637881001)) (node (lf 1925315) (lf 8265006135112823734324) (lf 1925315) (lf 1925315)) (node (lf 8255283307) (lf 8707863076682223829000) (lf 8255283307) (lf 8255283307)) (lf 3244321))) (node (node (node (lf 95118293082253) (lf 3457383) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443220149) (lf 1035922481959714860) (lf 16443220149) (lf 16443220149)) (node (lf 1549291054145634328) (lf 1112519958971924488) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1728691) (lf 8117459189826991996954) (lf 1728691) (lf 1728691))) (node (node (lf 10404224882845128286226) (lf 136349106659448) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570810925) (lf 7822176177757792567324) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 1153057306910392380) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889361469) (lf 999906875724660804) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1297089473536049176) (lf 878297596391964716) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1459221260487139394) (lf 900815594260381736) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 61029942616135) (lf 8707493781512778776584) (lf 61029942616135) (lf 61029942616135)) (lf 141304358772929)) (node (node (lf 7315365933) (lf 1035945575126450262) (lf 7315365933) (lf 7315365933)) (node (lf 663631) (lf 9150593972437638709312) (lf 663631) (lf 663631)) (node (lf 1639378441399517228) (lf 9445426597056309575692) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p37796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140fb50e3823a37ca870c375076241b2869c37521a51ece44887b2a1bf00c42a887a4a1bb146425b50db883a12dc86cd0a5108942464229068910f221c457884480ab1474094909080a701540008052a1af04b486ac43720513f460388fd091133ef42a88888a1a711141c850d1888610f486250cf86ea0e42866c0d11f01409e35d902685a7099416947d18fa222b43ed50cb85820a823f1c8150fc5432686283e6a04b1aec81250c79fc21bc2862c5ef0bda1a02861d0c11e5a101c79350c187fa0fec79f50bf80e60f9a85ec02707cd42ee07180bea1731d0c32250b78dce0b4a85ac37b0d01204645788108a0f141c25c50b3888a02fa858c0f1054142be16281f48f8320543e050ad824201ea855c6510e7e1912854c17d214f22443f050a5915e216a232c6bb08c9428e42290a18a461072445c88b1f6e12e284ec4930e86427284fc493213b14a427d509b825612e284cc07301423fa284bc52108394256093807aa127028424f8110a12301ec847c7c1102a4236426841ca11700b403c50898d761adc27f50878d761adc27a508587a20f2c2c486530c85420e0ee806ca10300b402847d591221f5238cc6550c891c3638687190d0141fe02183ad074941f61e883cb0ca241ee2c4863ea0e341c403c50798e06080c09685ff1f1f3e3c03d5077911a218283ac3cd07a641ce1348267005541c67c785fea0df145471e4f558b120eac1d24517909a218c20a83bf096d143628685170a1614547b445178a1a3d3c2818f548a1b143429085171e8d07a60f480f100d941b61f48445071541ae0d58582a0d3147420e50679f1e17f2446c86d111941961f6808889fb0af407944f989fa0f5c27c506387b20f8427b46338c7218cc1f3506181b2118a7fcc6b706963fe23a7c6b70e9d0b46132830d05a2064482fc0a10055417634e80c2a0b7023c3e1c04f0f8622b43d65059806a415e03c87b9115e1ebc027505587fe414e03c90518f8220544268416908321041e4504f84f60c9a826c36d006210541c0904b90422112824c031208f01e4822c41520871f0440a884ca0830adc05e46d18d6a1b427e4c6b51f911ec645087b08dab1ad415d85c90da9254e35a86d492a3254c4a881eb12a940fe3e2903d915e221a7d7c6b51f5d40ee1608faea07301cc1a180dd02b140de2e5902e8593097407b82c8a06b0974164503380e640c6146828902b140be35a82bf0d9d40b62478153020140ae3e28821915e2082444c889070540a61b690218062408403b4fc98b9e3f22813c0dd204b1094232502386da01e4810c381203f1f0440a8828a03b20bc45087c6a03721944568842a013101401e807b116f3e64047481b9036207445b47fb914e1fea405c8b9101524162e090088b6b16d480c48ff8d4a030a471c8e311fe1d7448250198366165a7fbc6b5057e3fda80bc6b50b8a1b3a80ac6b51fed404e35086090e513ea61a786428ff31a843fc47ff838a0a147d487e48f531ea43ff426f84b609ba3a5c6b70dc21d2a3f5c8950fd54046308872e914b229c452500f8d421cb27ffc07304ca3ffa806c6e10e551fe6304872a82bf1fe4451415b82b60a640af500b915e1f72804c6a10c1215dc33a8728a00f1a9439650058d4a1b8439650038f52206a800ce97023638fa7ffc33f05a121fe44a887e9ffb1ad434d8ffb05161b3a44bc6b50d3e0adc36747ab8f56225c3304ffb8a72165a3fcc8b50ff13fe6375874e90031eac40082848fd3229c3f4487b917221ea7fbc6990d9d3fd633c82a09fe71b84340458b8b160a827c4c2651f113fc613286b70dd61a027c4c6eb1f113fbe43d88b90fc93fb610085e10bfd3fae0c481be9fd31264088473384ca0b4c33682a08e5f1ccc332872e9fcf099437382d69fcb1aec06a842508c53f8e35a869b15c93f8613282d09fb71ad47ed4fdf8d461cc2573c6b515cd3f7635c81b70a8216527edc2bf0d3a1b4a7ecc6a70aed3f5e3bf83450e9d0216038808491070d9c1af82a08f4f1e9c4414fd580e208541f980869fa73ef47df88899112208e45088229fa30fc409e80849f9f0aec36a43a586ee0e927e6c6b51f913f2e03883ed010d3f2615f86d489e31aec31983e7085613c4374846305321d3a7e3c6650cee112a7e2c207010d2bb615e80d501e52ba60d9859895cb0afc3694ae395c62b94574846b15d93f0e16086d495cf0b043694ae395c22b9c2368ae295c311c423b8ae09f831a6c36647ef915a1fba7dfc36d0aa200bc1c147a580f21eec3d2882307053ef62a885fc9f770acc1b44fb98f7a3ede448885e8fe71e9c3f94fb589361a023f8c8af0fe13e467c887f09f67127c1f34fb1806e01427d7c6990da13eb645a8898905722b44154fab850a1fdc7d4c8b910013e9e1a082289f4b07640354fa38fde22b43db4fa1807a02427cfc1e100d53e762bf8bb89f1b0d443708f8c9f370f040f94f998f6e3e5e45687c29f2b22b43e84f938fa63e4645787c49f1f223443687be895b12b434787069f1b1adc27787710e9d02ae055802a9f1710443234f8986960b627c3c34b0dd60b527c2c18f00553e0e1f6838c9f030ae40794f7f8d6e18f4623c1bb0b352e6e62385a117353df60d9859483cb035423141d583ca07541504c318d621acc6184bcb865e0cc45e54ad5808a0ea22c1c5350b050aae15182ab15a9) (ReplayFast.packedGroup 6 0x15cc86751e18a7216527cdcf9b20c9477e3b7872ca3bb102c84e51db87960f6430e51d99f4607ca8ebc42508c547560e091d38176069a8e8c5e7239f193c30e51cd8bce192c30e5151a2a20e028e5d16d10b1472622f80e0a337121c8cd51c7905247163e08076a38719648dcc5670c3946d60fd91b9236947060ec81a1034e006c05a8066a37f20b48ded10f00ed46ee351872ca3730fac6728ce70bd617a41c885730d0210f486751b787d619642b2861ca36b0fac2b986210996433a8d9c74320f946c60f08066a35f0eb40218068a35b1d0c27a42d58dde0b528d5c0d701b600aa8d4cf97011d469e3ea87c9011d469601a8d9ca3471f1404751a18de618028cfcf9103e546762c483a0a337140c25b4fb388223eca8ccc485090e0f9c2088ec8a32f086404851958866433a8c9d1510705464689b8066a31f081c041518d8fea21028c5c3ed0109462686a8eaaa16f062c85b518790e621f28c2c031230710dc1c05181831200aa8bfc48d020545f62208680a2f7195412b517984ee44da8bbc5ff22eb0f1c25c51738ac615d43405143a2863aaa8b8c21f112618ba8b6cf95091a45b408047cf8f9e22f28b7cf95091a04148b6c011100545ae2bf839a9067224c4195169806a013a8b3c2c503ed459672f9163814204428b0cd9d22bf00b403b50d387d2434a8aec0310701456e22888b2a2b317844015157875641b2897c40f21bf162432150c3806a023a860c40f074542de2ae85850a8942ae84c8e5ea13b00d4835c21f0121419601a8090a05b028405f4fc580f23d56000809095c313ec462c6eb06960b4a461c153205a22e6004808e916b009405e41e38b120e920e9c1d303c60a82459c03d073122be048800b03e522b622683988fff00b43ff463981a203ca278c63909e1229e1fc912e91430fe420b489f86da437a44ec5ef2155226e358906a913301c47e2489588fa2b822c1c6b10b050e061b68380870b0db41c2437f86da0dfa1c1c36d07051b1e35686c68e7b1abc39e47398d5e1ce239dc6af0e750e5e1b7839687370dbc1cd48918b3e3082138c25b04e109b612d826c87330dbc1cc487984ca42da438d0c307f2430241dc40f1ea92076208909c901f207440747ed903a1fb240ac8a710751f3e45387ce8feb20543fa47d9902a1f623e6c8150f9914de4578536900f22bc4034015915e0052248c871092121de44a887890e722d444c486d916a22ca432c8b510ed027645c809c90af21b4462481390da204a42ac8911185214e44888528f4722843d1485191422142417c8a1105d200e45688028f3f22b43cf483f915a2192330c89f0cc120f644e86609077226c330453790e614da248c857092120e642a8490879320f41e4483790760f22403c8390791201641f83c8900720dc1e44285900e0a123e7c80505091e864018284813b1f3c04e40158f4200523d1c7a300291e7e3cf80149f4310147d0503b8d6a40ea830c07120c91b563c786d4a0331ae480c45b58d7216d280bc42d20c10afe15f90169ffb16ac7fe4ffb8d723fea7ebc6b71fad3fa60398fe89f871ad47e14fc18d6a3f027e7c6b51f9d2b9635a8ae495d31ae4574411380e6044a087c073021d04560398114822f01cc08b43a986ee0ea21d0c37707412b561bb8ad485570ab415542d984ca0b6216bc26505ad1d3635b874c822301cc088443186f210c2044c0710111020e03880828da71ad436946cf8d6a1b3a366c6b50d990e2e1ba838a8ea31adc3a845978d72165a623c6b9188d166e35c859a8b271ae42c94f7d8d723df22cac6b90b29166635c8598874f0ddc1d343a386ee0e8a2a2c37b0a890e3e1ba838e810f01c404341e58d760792230c6bb08c111a635d846888c71aec23144678d76119a1c8c37507213f8e2e28fe298631ab46184f8386ea3e0a435c89110d545562c881bea2a709dc05e515190421eba8a7c1db03414536027914b8f721eba1c8c3e9088615d41c85149881e0f9a24ac4970929451e3dc87c4a28b0764033514387623b2a8a0c3cb07ae133a449c86d112544fe2ad85690d0144f61f4838d86ea0eec1c6513b8e6e18c23dcc8af0f7244e289bc03f226d44e61008078a26f010415047ffa102013c15787fea26b22bc3dc9133840201ea7f7cfef038944c6018912ca25f00b4896506d86ea41b23dac8150f6944b68288076a2571a843955129877e449e38184b8a24b00dc840512381d614640c05121806e43ea7d6c2850cc23eb4401511f857202f224ac4950d01447600781048f4b00c43d250c3a18610042018f52a0ef41dc30050e3824e438a88dc7f30fad2026142881d1011446629984fa8fa722bc3e9500b8256047474447e1804a03023d9c7e10f66013a42dd00b10b5445e1da85d2a22b444c6f6811f1c0d444e08d81291cc144463d7910f915e1ee2886c37907cd442e1ba838ca2133ab437d8eb6a12701cc8494f8784ca3e1a883c9c913aa1d6c4e8485f90be224441251058dd21d3a881c7030bfd2306460876c85ab09941a482d4a20300dc87fc02d21fb1ee445787af21f703ac02750f9824e04740958df491170f041df8703111543de28f84b8a1eb099416a50f38d0243141bd83e6a1e309dc0cf50ef884a1a02445c88b0bfd226644c8660a1cf439c08250ed825e028406150eb858e362a874c01b0341439e00781f6a1cb)) (q (ReplayFast.packedGroup 6 0x49b472f923f0142045c0a29135011d49ce2209172a4db12340a491a70201440670290ab1d8e04a49388eab2202495401e8405249e01dc8a58e5f0f6e3e5c04791a1028a3b2424f926d22c549c61b7922ea4db49b4765526f81e244da936c56d03c20e3c05b80bb24d7481c934c01b0345072e40087e5039549668628fb2a4ab0dbc70290ab1d8e04a492a922f1d554956763812922020ec4765914b000a495489ad1350f89495601e8405011e46840a281491d92397c24f80a124a3045c91fc2c5229b178410081f71f4601ea8a5c03d080a3b1c094924f00ee397c3db8f971056023c8d0839907360514764844d0afe127c7678411228f13fc27b91118e8614ca880cd9d2202458285fd111224142ae7028ce519ce42fc8a38eb906ee42ac08c811b1cbe01cc24c80a1022a3fa41a4914b006600d48a68d9ca297452c1f790ab0232381408d8e5f093242fc8368eab0062451c75c837700e6494491f90fb1b3a010c70290ab217e41b4755803122960fbc08c811b1cbe12640508fe9022a0d248a38eb906ee01cc928923f21f636746728ce7229b490401550aba2960fbc8a38eb906ee38148a68eab006201dc3db87bb1f2e3e5441190ab24d200241c1925924a949a601883ef011a49641c1523186ee48c2933c15102f149960a8850f24c74684930c17924bf429c3e4523b8f5a48d67cb91a0a297451c75c8377217e38146728ce71d9a48ec8a58033006a367491a81190236397c03984990142458c08a802b06924906903818901e2495a91ad14b006600c403b92410f6e3b2c7cb81e31d9e102c92e90ab829248d4855502d826640b2903c1d900d9452e01892070232452c08d8e5f0932458c0508115069201cc1bb8ce519ce227c76590fb1b3a010c0f081e9005601b40c4925781de0a82903d2411d9600c403b87bb0f621edc7cb90fb1b3a010c0f192071d9d493602382a0a34310248d0523ba17e41b475551a182a2023a8a3ce05228e453475591a1080a00f491d8031249e397c24c83ef070210cc26a870f22c6028408a923d86920b4a91dd23d103d451e85f8e051d9a41b47558031228e493491d524f807a10140a4811b1f33023c7cc8076a49b38148a691a11d5547d62ee85fca343101401e81192341453683690bf9c0a453476683ef217e0ddc926924f1d5600c48fa800924ae046c72f807309320284855925122c604541a4887905a613542f5843307ce0e04207881f1d9e3e5c92ec21f0125496e1f78721088e135292cc54722c9495e01883ef00ee1edc3dd8f971f2a208c1c1854722ca42ac92ac093077e102c20481011d9e3b2472f92538bce3ece0398fb2a15705140a490aaa3eb493c7558031249a0ddc8a68ecd07de47d403b811b1cbe01cc24c80a122c604540a2834924a2023c3e28821070210cc43c84d4a4a30fdc20583e70bce3b3a8fac7b70f763e5c41183830a8e47d2927d24d21fe046c72f8499014249248b1524da29a3b3408c90ff1d5600c403b87b70f763e5c7ca88230706151c08c83ef23ea00240998e5f029204041df809322cb087c8b251f587de481c8b2d1cf1d9d42fe702914d1d9a0fbc75c8405007a42fc8fa8eab006245943e2910f104201dc1c0811b0866397c925c49922c6028426a8115246f0d2443c51f5a17e3ae4702914d1d9a00f420283ef19ca339c22290d322ca157c2b787c7092a20bc26a83990e1e11349058680a36b15cc8e750bf9d7200f42028e05023242fc75591a1806248da85fce05229a3b3475c8375217e1edc08c91b500f542fe01e840507de3e5c7d0808f23ea087c0a481511d9e397c76485e7082242fa8a6d1a11d72490c08c811b1cbe12648b180a124923aac8a680351b3a0ebc44f8ecaa29b468475c92430232046c72f849922c602849248eab0062227c76583af1b3a03ac8a65249875a1114923c0bf01860344922c2b501e5490e87f8eab0062490403b8ecb0f760ebc3d88d9d234b03ac8b450ff875a469487f52418062154491cd22900ed43fe1d68d9d21fe45828d0c405007a48e48d08ecb247e45943e2910f24823aac0189138a4830ec4920802d1b3949061d891211b3948fe3d6923d9f2e459244fc201113d468691c840506de1784100889f1d560fa491d87c5207a201c242844521a613542a391a0a47700f42029165a3ea023c0a2814922c948de91b8076a473046401e8405040201ec91bc7b71f2e023c0a492358266397a0f1c40f03c548ce1f98215011148c62f39148a41b1a7c906522f886e4082916c0bd0d5602fa915c0792453407c1c152278f8a443c03c52258bd6488e2f48680a443196c38d861ea43f0e6c10c85790c8548762288398a437125434085eb07cd48662a38382a42f0dd41f583e6a42b178c40352139ff6190a908c381009e42ee21990baa41f0fac2b2910aa3d70fac8f550df8bce103c32590dea3eb124c24c8ec91cbe10248fa520d856e1b42905c0a30861482601281a0a40f102c8355205880a15fc10f9203873640747d05201841209628ffc3eb0abe15bc1c4849509aa181c1f351fd89421a028fdc721221b1c3c24a910d0d0147e60d08025017d47de1a38878a39f179c10491cea3eb054c04751f39f2e47728f8c57321a547be38a8680915f1efc3db87f31f2e22ba8f6c3eb075a47ae2b9910aa3d31f148f3d10f00f547963db807ca3c7) (q (ReplayFast.packedGroup 6 0x110432c92238c4618743719222a61b466476b520183b648023d1c7a30f754c2e2b291cca51f466c243928ea61300dc42188471f2e20ac3d89065011e0e6410d821d019a1ffa982d10f260a4c1e4228414888717ac2f48443087a1a02982c0370f6e1eec41587b1009e11cc1cc5303827a04bc6cf8d8526034bbc0a492ffa352210a97ec51d25f7052497cc3ff25e6105297bc7cd10994bd64018842a5e7210c7cb90c2a5e3052404752ef8a3a1052976c84308254bae3da884c9d9f3b3c1cd52e98e361332855c573215544f62b9913ca5cf21e408b52e3905e211a970d04300ed460e86c84bca19317f444388a0a10722344258416a02f228482180789f6312344034ecf8b423ec2766c3770a7a14e401583a7074a103480b4ec781e2420a75cc37721913aae2c682a09cbf10341d24d9d8142064c015488986da22223d9cf97226912ae24f8160813712ac6ce87b30232026c672c097231d12ae25587b30232026c97083f11d8e0f3c08f8e5f22c6028408a8349028a0f3403880351d56207c75c8f970306430c046802b081608640228ce51d9d3aae04d92e107e23b1c1f68eab1d9300bc8c14eb9806a026c97083f31d9a17843d9811907e23b1c1e7811f1cbe458c050811506920b14413881f0fe63e5c0fc91a10432087c7648ecf02aa3392255ceb901364b841f98ecd0bc200dc3d9811907e23b1c1e7811f1cbe458c0a280a107da3aac017840525c6430c25587c510420e02972c5e70c894b8e1b6880710061ebc40f8ecaa5c31ecc08c92c101354b7e3e68840a05700bc20290c320560e0a96ed06d2592434a96dc09f05414b6616986ed07cd4b5e3798620a1eb1b9c87a52d58382094a969c40324294b4600c80c0a59f14e434052c98ada0eea908c49d09364a4a8a8c48721b9339e24690dc8f67026c3d983f11d8e0fb475591511cbe04bc1e780a1022a10dc8b1834919ce4842963c7f303f1339e6738097013548461f683f114963f1c1695135807a44d28a8c09b0f660fc4763848d22a20fb49648eaaa26b10140474fd38a5a298a673c09b0f660fb47558d9d005e00d489a8ce69d9700bc9084ce79b3a00d48a8809b0f660f3c8d090c3011a3b24205840504323b3c75c8fd31cbe04bc0509163022a05540ab8ce581360fb4755802f07e63b341e883cb19ca339c8428ecb1f7e20a43da804f01c602f413b82d305421bac2c886489fa7367404d87b322a2430c2028eb908163b3c01a808d04320f041df83ed1d560fcc76690851d963efc40f8f95020607ac7e951518292397c04d812f028a05448b1849f1d911ece8a8809b0f663aac9638e5f025e4b3604b8084a58f4b1c76392cb891a0524964c43721ba216442e8f95104604040018380a58f026c962c0971fa145466ce80350f663aac01792c51d8e10dc8a890faa58b026c961c13d2583081c04452bf90420e0a95ec50f02a24aee204803d08a221be272886f25731f348d052b7a1da0674830526581d6499295ac5e1100d483e1d8920e8f67026c3d992b3825e4aba3d9c09b252e397c6ce80350292026c9588ec70a3203ac3e8817900061eca958c13d255f081c83052ad89ca11341d150c9881e4322955c5e103e54aa608a923702214a9e1f8813701094a9615386c6a547087c7d052a18bc607e294fc6eb06961d3289ad1350f8d4a761aa8256a5370d2408a5299812e083c0435297812e226294ac1510a12498a250c4a309424a4e2af856f0d014a46226874309fd4a3e7db83c8a51b466c8d087cd10c54a2e2358398a5130524861525fa4be024a932c03524c9437621b90dca50f0eb48365285890a200a941c14522c54a0606e8466a2a703c48a9527f880e200a93ec43f244949ee2378178885b10b42325279826649de0508114a4e30f9c08a86ed05a5490e3d7910f22bd4906051923f88b210c28dac2010bf946662b690d2a313038c0bc516b832a00aa407d035101e19828b2c189054145861f591b4a2970f3c25184a1228745cc86750ff880645aa855c209034d381691283e6813738146728ce721563b1c094809b22c243fc000800300623aac1ba83eb23d615cc8f691650762433c75c8ecb0866112422084051f421464902922524da1f147678e5f214a01cc8cc84b6a1ff458404d8e0521563b1c09480770f7a3edc87f91431d724624021851919ca339c1f5910b071615bc219919b096e3b24242848d081a397c1d1807308b2489490b5143a1fe3b1c094914b24e23b2c9078eaaa1ff3b1c09491431d7243fc8c451439d8e04a48a592712285440608b90bb918a13fa04dce0521563b1c0948ce519ce3b348808eb906ee490c28c91610086026c00280010006481c07192651d921f4472f8073014248fc24f802b022e055c92047d1891a052408087d102f1026e8808eb922c2010c8558ec70a3238140948ecd24860ddc03b87bd214e026c03980a1005642ec0a2817924a3038c90350bb9d8e14640949243217614b4764815116e942ee0c1849f24a1026e3de8fb7214e1edc7ca90ab1d8e146470281291cbe050c2468149020212dc0bc809b217545868558ec71c0a04a46ce916124eb00b492ac03521f944d63d890faa2033b3470290ab1d8e04a46728ce7080a00f492a92711d564404001926d1cbe44d41e784a3094245cc88551359c0a42ac763812922020014202803d0006) (ReplayFast.packedGroup 6 0x15442ef91870b054ab6243883f1f2e14248d0815100664ab29b1c82b1f2e00f4459808f089a4d8a302c3ef07c2181426a53d3806e0e6a9e8c6f30bf54f3e2b3861aa38b12e48e28862a79b02a421853cb90ba4f26411837ea78f1c7430d53c586c2075c12c52e9892614a497453c3875647aa9e0c02d27414936022924ca77f0fb41c553bda08622829ddc0d109ed106e290841aa773025c1da53b78fc206929dac02f23494ece03080f2a7630b4c08a5045a08a01da8a4c37722914eb629a8fac8fbf4eb43ef53af883a211c9d6c7b123494eae08d9346a7534bac029519d881e46729d3c2b906d14e9606a8464a7470a6414480f2a17b42f408a4a4d94aa292c2368a4ca74300d41ff930da61a013a82bc035005a415a9cfc39b25c6105a9cec523209948f608a923d02214e6e2918414a73303049cbc02503454e5616380fea5a34b44033539385be2a2a9c8c3e9219d4e3e226938d880a22ca9c5c3ff22614e261ff8414967711b459d53878382014a8d4c7270e4a15da72fc13f01892ece26086a30e512eb627783510ea105061f8814101112e862328e5f08c502be057802a962301942e683ba961b06241ee83e3008200aa17ec2f705fa0bac5ec42f385e60b9c58682dd16210b9e17982e105ce2e825d4c20926612e9e01a91a900a12e7e10081fd1dc92c3e0fe81ff1bf50bce5878b9f05e62ea2069c0d317662e9c16e8bac81a7034c5d482e91741034e17182f5173d033e06980cf00554e16017804ea70700c403c538187fe02423e1c0350f8602429bfc843082d230e7ca8f970812230a9bec55107054dee3269330a47300c491c537981b200aa60bc5850c85304601a808c95bb1b6460b870710da22ea56ccad918222b6c2388adc982311d42398c1495b3303c56c847d18214dde1ff8092a6eb00f4202809495ab163c56a53738a164dc61fd841aa6df412c20b536d87c20f3c3268618a54b1a2c95250238062408a617c6b90d6e18fa615c03500a130a602283a4984f00d49994ae38b6e1b4a44acae3112a309c239846f1855309e6148479185d225623d889508ea309a9b5c5ad1ff54b6e06280bf04c64b6a9b4cb8d1832169461053678bba0ff440148b7806a22da9b2c7430e314bd697a8418a6c7051427b5361908a105a9afc3fb26ba2114977535d890e0fec40350dd891a047c86e535b873a19229acc7bb221e208c4228381082a10cc28084d089af00f41cd44d189a20f3c26b5357a21e3e5c9a88076a6ab00c4989485f8702217c25b40c9805a00d4832808f2102013c19c80c903521ffa9a9c0f104ea02f23e5c7bf0f9601e49a8c001011d4d3e2f081f6a69b00dc1cc534b8a2a10dc20a9349a0960e029a3c03100ed4d1686c8418a5330fcc94c5343833e06842de88968c47173c572461b8c360f4431153418c6e4cfe0dd85949faf1b842748fd6a67b127c08941b5805641cc0da82a08dc71b8c37283e6a677182c2df83870aed1cee19d873aa673167c2c153378036069299ac3af0086078a7edc37507d20f9a60fcfe31fb60e3a3d2c36d0f4912ce34784b30e0d306e18a8368982f1b6439d4b8f85ea09ba5c5c6350ea12e2660b8b8f1716167c5c44c17983616942d18c169837307c2d08c1aa6670ffc20b92f701214cc62f3861ea65f1b843a74507890e141a996c49308220f9a995c00100ed4ca61fe8416a64f4bdc7d04f8b8e863e2a992d0ff25c6228200ac01506fa0ed2991c12925c24bba990c51b0825061e2ed86f30c3d06160c381850fcd4c0e3f587fca5374a6c8b147e7838a1f9c2ab52d387c218723f3c8650fcd11561f084ce802b026c1dd80151b3636641b783f90a4611546b883f9082a210c7cb803d260646840478da1028a05248498d8498af14a48d6445598aa315c20a8845221e4b4c6c293211b3e04a403d81fb040211546d253218142434c099856522ce369200ac01507694c7e09e8088a63b4bdc20a531b8bd24c66224917ca60b19641078565260900561dd86bf00294c5e24f9199825e458a35fc56d03b6433c10381a70176022200ac0150769160698a809da0864bba00ac09b0776005470185230ada434c8678ebb086604a498a87c10a2d00561ba859d07f200dc8cc80150a3a4bbc4228843108e443c41587b110a20e641cd86b30af24c546468c89190e03ac228844f00a638240e081ab0ada433c219844908820274241848d09161af41588ded0ba2071492c865d0fda383c70885810d7e198298ac02d262704a403b401587f20054703531187f24c3e2919121261b4bac20a53058112433c2658622a0c71d0c2999062a35b10448d651a9a3521eb28b3c7f1221e1784100880700f21214002916702294b4e85290e51b4a159486990cf1b3e10cc091848d096d43963f8910f0bc20804403807b00f203ec87244558aca19648db862303b6069c86786e30bd20a048be409d908a4294421836f10064b4c2ed85e11c1e383432585650c32434c37984b51c0d0056016803706de1674982807700f204640fd8201261a14540918415108a210c423882b0f620e641cd9125009e11542278579038206ac07182af038a1f9400a80a1017e48b405e83890882098c04e93098cb2488c65fc6b50ba1027601b884310560e643598cf3261100567338cbf0aca068404e818300294c36986856521a6433c6758ce90892)))) (q (q (ReplayFast.packedGroup 6 0x26c28a843328b2145c3da9457016e02ec29980eb146e014c56d807f03820e240d354598232515ea2a92331c2151568f88edb0136515428a83eb06ea33fc67e802d23c61104224922507ce423c03c915f03f6048c73584a30e5a4a4c3105455813601c40398e111cd60ffc091809d22bd514e20492aca3c70fac8f152f3875a0e2a16ac3ff25e64bba086c10d05a921be0a884090a12121c43754518142045a931c54721a5191e0a892628c83191c1ec864082bf1a2c0af92a4a89f0fcc04454498142043a8c0c377008e460290ec40124390ca63a88ff9068a0ca288ac07300e23e8e87c91149f1f1a1c2d282b10d8d285e7c7860092eb3e8c95548f591ea512450b8974a89b09ec0d25449a89200840e081a0a897172c0d14a178496285aa24c8f5048a285aa23c69104dd206e40d8704a88b172c7e6468b8d1609baa21c78505763eba819d0330c7151062638532a87f1b0c727543d804250ee0ec81a0a8731a6436647fb8ff609baa1bc759286b1b6439e5433868e1912a18c021223b48347e681a2916f0ffc45b915e83e31fbc7ca81f503e20f1c88e503980e6056c1f183db20721e2c3b984f4a167007c8595243805a00d492180509753193c5d4542f8d3e50ba7cdc7b71f2e1efc3f98f9aa85f0adc3694805880a2012a16c3e507a6082430f542b87520ecaa14c3e507a6196c38e861ea84f221c2ff5425848a1912a11c7270c3d50860068090a83f0ddc1bc93a491df23cc477802aa83b1dbc7d7541b8d862af2a0cc69d15cd505e9b18842a82b08440a05413a77a01eaa08c8451141503e094807aa81b4c5c78a540b84e607740cf54099f2e501e42188a09a2b345423f406980d2173403354058e4a1a02a01c4d3099e0f9c3928713087e42d29ffc12f01094ff61ff93fb9f2e4dfa8b7c681218a0dec99650818422022268cc04300d52fe64218b359f2e4a8a520c03d21fd1f5e78183ff082e2cd470e8a411b6a210c7cb87d6948342047598d19166a38747818a41025e04f473b8f0d091a41a428e88451086429425c86ff1e46195479083fd148f0b1c2f1916e94832cd470e809721023acc68c8f0317f2090c1178a4714820d64791821f0caa3c82990c3fd0a361bfc99093f3a1b212e2840cb351c3a3c0c105813b17f1346659a8e1d02323c0c1038bf997f2020a59acb351e060ffc20b88451086443c7cb8f0307fe420468c8db527e6000401e807900ee3bdc0fd8119024e046c1d78eb31cee09ec05080c3033e069c0c58fd8a7e7023c8d093ff028a052478a8f0d1cee04a4050849f00f64fcc0884d19805a012c840915f00f2049c0fd8eb304f60ef42df81a6966b3c0c9fd8b3517f30ffc20b88431f2e4ff259ad3fb049a091411d8b3521022fe402580989a2b21444234bf99e06346468a8db507fe105c4228843221e3e5c01c94031e1a14745c38bcf17f206a41548331050a1fac0e154039e0638741ff8d171a364ffc0198001240e3b1c03b80ef0232049c08d8eb31cee09ec0508499022a458c9f2940186920a829ffd1a1011e3c540a28149092639dc0a6c13322c500e601c814d011d4fee59a8f03213b148c5534b359e0642042808b351e36194c20e88451086443c7cb909d048a09347818f2107fa4ff470e93fb00ee41ae000906a915b22b427f53fd812e36d43ebc035218646840a281490fae3c548498e76a13b140420e88431f2e3c841fe93fd213a36d29fec501083a210c7cb8f2107fa01ac790803320d54fe67e88f0c966b3c0c9fc8e1d0a0210744218f97108a443c1ff8b35048a09349fd807b00ee000404791a1028a052478a8e77093e458c9f9c13127e54fee08c81270252046c7598f0d1cee09ec050832d25d713040614b35966a36d484092eb006601aa975cf0307fe140420e88431f2e0244975821f1e414bae8408b351b6a01bc2ce92eaa7f31404781841d108620ac59a8db50b3a420404b806b00de29ac01980431dee0ffc87f839b1e42168c32a8fc315592cd62808f0307fe00d420e88451086443c7cb808f166a04648af87d71c394fde70e93f383fa3aca59ac0351e060ffc280841d10863e5c04788470f622cd49f953f5a45a112c05f4b3582d2058c59a824d14914fce0a280352782013c70e8003040e4fcc04483cf22c6052473b53f3823204f40978f0d0fa239da975c6551f864bac7914835906a1f3495153f180363f741d24b7b8e6e2dea9f7c03d21fe20d43e6840b01214fb602183a4a7d714e42c952eb8d862ab2840c23f04963c0c0ec8db507fe420470e841710863e5c86180830faf05243eb50819e0607040ec8db507fe00d420b92eb21011f5e0978e76878b12340a4810287870f0c00883c527d60b1c3eb87f303ed4fae163812502094fa60a4817d0fba1f6c3e98f97012602341df800902014f9e13d819ea7cb07440c4819ea7c7027c07780c09f733ee403d53e18ae2158434053718a0a4dc2969c3cf25a53b3e01788451086211c410882b0f623b3c1c153af87fa106285ec07309460b3c85e5363880a4d8a9b7c523275d487e9b7937ca39b159c1f982152399201601e8f971056487c04847d58342069c0c5827d0d010f262f081ff058e0f2440287d50fe60414007934ea573456c01e92b910694f7e246811f02014f760958509090e449a9edc12700f94f660178380a7af0ec488553d58a6a) (ReplayFast.packedGroup 6 0x9eca97c0c3004a0692a96c4371bb149de0979276aa5713ac298552990e621f444d5311805e4c42a93c31d034554962469366aa4711d4500552190864dcaa8fc44b0181547617a815eaa37221400287ef2555546622589f6aa2f060c95555158fe24aaa052c0a50055544e131826703455436108950caa2309a413180c0aa1f000c9ef550d8276020aa85c26304ce19ac33e857703455426077809f017d541e07882751cbd54160008398aa073adc6fd5501858a07e2a7fc4470d0153f60988114a9f71144a6e54f981a20a82a7bc0ef013e0382a7ad0c50c9153ce24694da956710dc55954f188660dfa755c3af03d23aac1d250f183ba43c2a77c025033d53b613d809aa9d31234a7454eb84f60c92a74c11f096d539e06880a51fd153969b38842a9c708449f354e18e6a13eaa6fc49909a953760a5848f09c9536e08e83c8a9b3028409780bea9af028409880bca9ab04dc24c8112a9a7127ca2854d1858a0caaa67c12702f949e624c9278a99b147ca65c35902f9532613182670349531e0eb8277034d444e03a90f922255316a288142a9870f3c1f0861e8c0b0fbc30d86050c415306212844aa97f0ff420d501f80fa407c1c054bd891a121c6c754bb87fa0fe46e254b9841a1c9c30d54b78d720ea2a5ac3b300d552ce10693f4a4370fbc90d54b18252466aa39c3cb28e552be1fc8ecf806e3b3aa56c1fd1b3d4f4e9e99372a70f09ec9db81a701c64e1a93fc4870bc649faa55c659279d522e0eb948aa9530ff41fc8f36a94f123c0a58102a94b098c132832aa94709a41328114a943035c06880bca93f00c4829549d82624a0aa4dc0a1026209ec0615499894647f2a4bc3fd25dd52561e783e10c41524e21b84bca9231b0c241548f83120682a46c029033d522e13981a6a9130f2c1ec8620a90f14c426954858d7603741505483854206249f35481864a0424196547f8e3a4cba65fc6b9197d44ee0fe814ca2630ff48984407880e44ea95cc127226149b601893d311411e8e1c1904b26e118a61e0862881b303643d14a47824a291a766c66f1d99492608f926c8fa3047c3e8474ba49241b2194c74b06513f161ff8fc485fb101495c42e785fa0b9aa18c3f925dd4ade95b947aa60b00bc87d524b8412492a0afc2a702bd0f1608f83c4a4033f04a1843c380260f0a8adc40522b542b610190aca3930fcc98251c38cb2480260dc2b318351afe1f686be8be301148e445378412470a1b9c3730a6d150e2a185f0a8fb0d0c9d3468b854e1a2aa1bc335286d135e20284d6a8530834a144ad5881e2b52571c69d15c5226e2d0889aa63f0fc498f503b8f0640eaa3dc3ed219d51de06a9024a16f17b485b42bf8d360afaa39c3d90c3d517e13d81a6a8474f4c20b53f587de508a4c1c1fd13054f4e8258382a4970fbc0f386590ace069c8e781a10312062c30d871b27a6006c92553d3875e166c9c2d20d0ba1492e925806ca5af03440b0524ba0761762896c72719fd43761c1904b265142660f0806ea08712a42fd501b890e13927d4c145022d17c637685f08c53121c282862926e2406c27347a381aa11749fa42618d5215da12fc26104be00c43d193469efb3ea431f4eed8a7216bc7be4ee987fe44b2771c0311db70ffc9a54ed18ada0e3a762c09728c53ade09990989cd70eb48854e11806e4e126d4c3f927a533fe24c813909a905360a68ed085830b043684cfda5de410ca0748b380624d2a0a6c8b31c22053476d851d19fe21148878cfd28be503a67fc14d20d23b6a67ec8b31c2204a467f8cfd221e4294a07935503f63adc1f591e30ae610cc2248441097a2b6e91292d6829b2b6c6d483ff1dd23adc291841510863e5c41592871d8a00f48ad808f1dc605140a48493029a39aa774cee91dda22cc7088eef80624284422910f207a208403c947307053ba64598e1107de43747779477108a210c887882110563ba475b803100ee457408c811b0866492c7354ee995b636a490792871dd229047625477a1ba4ca477750dd87fe4e6c1f788b31c22211486e91611d6d4376410910f006201e41c181fb0a8e4742459ced107fe51f44598fd11db522ce9cd8845108620ac852947d28f651dc7358adb1b52129c08f848d0a3a12dc21990dd1d6e0fb41d883ad219e3b142998fc1157a11b445950dda8ee4374735547ba8f651f656d80971b5151ee04d8523154e3f442995477825e51daa3cc40d07cd51de56d8ce51b5151d620a92b5108951ce2fc8feca8e302b4015546f8866408a56dcadb1d6e026ca36c02f26dd51ae01a91a0a1ab121c25c4ecb82663b2a458c12921a91c1e3d588b10e0d42d61bc90b4a47700d491d90faa8cb08543104adb95b6519ca3292b31cd551a609792c0a8cf0ffc04d5465a8ca210c7cb9288a4c7498c2fe5465882e026aa31c3ed11312ade51b8475156d518634e86cca8bf0804776545d8f72211296ac21925a92b6e708809b005a2b6c776945b84024152a2cd10f2145515e1b784870802200a91ac6430c820d442f791d389de1d3a56dc573013647c476d923515b63b141fc94550a2a1054422910f262a03ac7088053038208548e99232a8ab0fac867523595b63b1404d83f90f62211c9cd4adba3e23b6c04d8adb07ee10347718505082a2b6c01a840d1dc648d44215345896e0fec9a24adba3c6515470891f11db6)) (q (ReplayFast.packedGroup 6 0x1eec411838108660e0c2a387bd214e1edc4158f951f2e1efc3f9808d0f4a4cd432981e715964a769c68fa108d611bc10c929d03012b2eaee95171cfa01cc050902d0266030c52488cf03220174015425f80620804ab48eef0136049c03e87bb10460e0c2aa854707021edc4158f970f4a194c312808d03ce1674025836d00ea58249c28405007a135c9c691351f4200e412f85790d6206b42c1841f028a053c10c86410ba64f5444088c500c212143f68809298a071c0768acaa70b582401882012ad23bbc04d812700fa1eec411838108660e0c2a387b710563e5c3d28653011a079cafb924f007a135c89a91a10af2051474585d3103a01849c2560980620804ab48eef0136049c03e87bb10460e0421987b71f2a1efc3f9808d0f4a4cd4aee8e7d2bee581e21b8f24abef0284039902d02663adc93c805700c257dc49a80c306920b42b02d20d0da21a6c0d147a59dde08040469569006201e43d2902301361edc2a38f972c0a57ec92791351d22051475b9588abf70804afd560583ce544c01880790f6e3e543df87f3024e57ec7968d4d075e010cb0195dd1d8e03bc748958900e6028475b927923025002b01c3af0086481ab00c2a12bd2095caffc3450c8957f67c881f4abf71774aca55f988d64e32af4c2252bd157de329806117753aae2068eaaaad317cc0469569040248a60ec9228aad302340f39568a4530814018837d2baa566408c9228abeb04c48b155f38d721ad42eb559580625652af8c36504b157be1318267033d571e1b295c6abdb208c42390a0abd70a841659278abd3089c15055e787fe3adc0a295e5a7f644d2af1d4a101e5545e1299517034157861c183810a8e10ccaf05569840255a2a68c27b29a15786102827b027e54baaefc1270252367aaeec1492b61576e7d786d10d3a1352ae4ceb724f248dca6f4ecb81423b2aab6c2632ad9227e018959904f64f9c2a38025070602f441480e30f6a45a2046c08d1dde572444f8dcca70f08149c35583a2de560aaecc079221e21143db8f9707fe416486195d782d64e22aeac27b2b324f9c012818b1fb2030aae9d58f21415746ae585d0ab9f19749f45569aad25662ae6c54724d9572e10281a704a20d9490655b1858e4d3c00780feab2f1e0c90653e986ca0942046c0311dde5724100902300f21edc7cb808d1b76572c89a408d9dde572401880750132023410087a50a8e17840ed93e92b2d43f601890fca7d3194c2c4825304ae19042e8820527d20d1415d8368a09311e4824558f87fe21144218847221e3e5c3d8915f2186058c8b453e98b1219043bc85d0811b01d404c803127d2563cae495b1204601e43df87b70fe63e5c04695cb886e572c6e4408d8432559c04655cb828a0524ae555b183f6080cae3836501354fa610c80312b1e076cae48dd30a4a08043d2902300f2151cad887bd2b32429c04d8359024e533c9f481452b973adc6c555c98062080487ec03521fa422aac7c21900620804ac754b583b252d2444c5dd1111571e0ed865d04b152bea5788a0a9170814a4555c5aac6224c4259328ab8716248ce8c290c7e3df423186770e9d570644b81a2ab7f081412855bd80860e9aaddd24d08be0ea2adcc5dd0bf5416e01a905aab6f1adc32054e5a9ca4ca2adac27b116903263d787c5019156ce2a39598ab6300c482a95af886e3722ad6c3ff21424bdc04948b5916a4f9a182c355060956ae90681a2ab53086484255a7a53a0c0aad2c2772499568e3f881f2ab430fe4209559f840a026a9c2c7a52046151c219938527315676422903d2a7948ae2a3922aab37010c7d25599840a517a459c3f91165078e32e840f0b12078c61491e503a9565e6e895958816564e10f88af915e01e20f1c65d03c55646a4c8116ab1f0ffc03c87bf0f6e1fcc7cb958ea6934d2420b558faace0242ac6c879118a1e62ac5c5d30af2135a68cc3af1a31407e0188437025a407aac4c4371e99561e2b586a5034d078e207858903c6175c61480470d960a848f2c2270e8a19020f8c2c7024207c48f25585837206d287bc6fb21ed560e01884cd09a610cc08c901e8c5b1abc358862cab03126409c84d2a9af09eca6b54df8266537a8c3c031070645742a39186a02f00c480b522980fa151c914527b88d649eaabfc11b02f1435628490d4aafb0b1c0f8557b80624152abcc33f061621e2a8bc2192a2d55de1bd818b00552d762d28b5caaeb126408b55738de63fb2ab1c3fd2ac555c6018921eaadf18f427a556d85660a82ab5d0e5108955a62a387a4aacf002c95555658c7618f42e855638bba18baab0cfc705b14f6621993d8aabf09dc06252ed87fa4bb290ad215108955761b69474aab74dcc971921caab3221c20955578d761adc27c55558afe2882092c703024a12e2a9dc4370a2a0db49b988452a764d72aa9c6a509a11fee3fd880caaa30b1493c554f9d1e55360a28eb6aa97151c0d253d586da20ac40193d50735552609d827b116a538a41ec1c129c51246248883c9fdf00bc90f40e9913606ac0748feeaa8f0864320516f8e161c5c8b755458dda0b5aaa1c14b091e139aaa0c1910055529e08e82c7294d54fe0c58544a30f10cc9cc44238846461aa9ec5dd0bfd45de0959176aa770f1c41090a52a730dfc2fa84b4aa6f2274340553587e204f426a5533804a030aa98c2110276) (q (ReplayFast.packedGroup 6 0x3ba60fd81d92bde0df408c8ee9023646f40fe8cf91cce49e475b834905a6199433a8577298e50ec0c482a102aa3b7c204809b06fa07ec08c8ee9237a046c0ec95ef19f2399c93c8eb706920b4c29186650cea41342bb8433298e50eca849164818f01f481080c69173052445c93de818f16740fd8c2b011a031c0189192a04301f42ce81fb185602348109186a37b049c0948ed6a30f049c6d25021aad23e6e093809a98570234018836d18563e6c91c80772042151c3dd84330f624e1ca964f9b84f6023401881191f36551c3d78821225f0e0c1c08547086654ba7cdc1291bb130ae13d808d00620df409f95e12baa20a40e081d70f821ed461580770236364c75b95e329ad3d660fe8eea9dd30764aea46058a8e10cc3024d67801248720c2c28b03090abe157824504862a7a157ca79049a2eba064c1fd0135031e0fe8da480fb00c406480c700fa48ac81182af2af63ba2157c2af2972359c01880790f7e1edc3f98f971f2a55ec04d8e8d024e46f2157c0310c9e41546a18f5880fb01f406380c900623e6c915912f03ce1964018807920461edc7cb882b2af6581c7d084d7043215e42e88209055e52aa897d335204655ec6a19588a1fb196430d861d23a2096412985e92886311c2e84f9b818e492c03e42afa88609420c2c289045101f603e80c7019243f481195af00624164811908b0f6e1eec3d888230706151c61582af038220ac32c808d030a0df41da958b2c0d0616349908b0f6e3e5c32c91dd2b12179c8978219030a3e6a87ec0c92af501f606380c9006248ac8c3865900ea359cabd809b21c601f43df87b70fe63e5c7ca90fd1b1646f61638149078222e407f407d8062422c03e81211b15461e1f78659041a04fc39394c328de13521e0c3bf0782439a755d509018609a41504de587fa527a283c6ff0a0d359e1f792791d6e0d246b34d6982aa0a826b3d4b905a621e42f586189a8f08349e347ff87c21352063c0c9018e1ffc046957b1ead1ffe3ff808d006255ec03c87b71f2e039c79593351eba350e2f195948fff408c04684372af63d2a3cfc14502923aaa073d24f2a9e44d2063c0c9011a00c41b680e71ace35a46f29059211600d43db87bb20461ec44118c2b07060abc34981850f3e3e6c063821b0ffd039e06480e7011a55ec6e740e783b6023401890592116038c3dd8823230e09ec018908b0f761ec4615910f108a208c811803520b246f423c80e71d964e247478d471a86026c0f881a90fff08743ff5049a04600c482c83ff209146f6764847927123d2a8c9d25500ed3b9e37f84bc819307f40644eab9d6e3a3a6d1cc2f2c0133be08d8e98913f30ac2a39192819307ec04680310192227c677809b1dca0ffc7718ed507de368c08c8133247201dc73285470f6e05248e88f9724ba3b9a6d1c08d1dca3b8c76a83ef07fe00c46d18e65023648e403b8547221e4d648e888450e363b9ca5f814c9b473b8c76a83ff1d6e49e41a48523209a10cc43c94de99df0db46d18cef1d56046409f90211dd310dc7a44eab99de0db47558f49025248ba755c1fb06da3aac81092390866151c9c24eab87de1c9c6a08d3f03f6046c746849924f2537c0ec93e724b60b3c21f95990a7a1a02677c1d919dd368e0468f5703b202347718f6b027e07ec1be95d4913f0234018889f0136368c755865903f600c49258ee90062444caf680a10706151c83ed2d32552186a6d1cee300623b5c6d18eab82323ba26d1c0311b4633b47334da399ea33e41ff8eb724f205141a48523209a105421988432a1240b47cb816101e244d489b8eab1d81227e44f81e702e133de18880c2913f0234018836d113e046409f902100ee443c4228cf3a14210dc7a5489f83ce07ec046889f1a8a352413d959927ce4f942a3802524724d4c05e811b025203bc74795eb1e9533be1ff80312b32151ca114ced82363ba244fd0a103ce00c442288212b660e0a27ec3af074505c62b39598819300c467981710136368c6768cef07fe03220b8ccf303f605c46e684fd2472490c2a381c12b3113f66e68119023604a444f8e8d1e92535ca7384fc82e307ec83e938b023604a40b88d911bae09ec67b507d87fe02340188de51ace35a40644cf7a9ae3adc39390cd290133ce03a809903f602341be95830136076c67986590ace52ac8e18253298e06841a08369031208a43c28773239e176483e83b499e70ffc0188cf71b4a33cc064c171237a03220b8c3ff0062563c0b88414ab0701d404c81fb011a00c40ed95c72b32151c2b383831046211c91c8119113e373c84b8de8a1f720a43da90faaad300c4ae9417182ce05c482d5065903e20a47cb87b520c9551e018889f038230aa96ac72707de1882832cc2b25aa4192338c6710895545e32c91daa7ab05143d953858e4e1812777c44f0921097e0a89134811b080412f9569011a00c4777809b024e01f43df87b70f761fcc7cb8f9510460e0c1c085510866577474684371e9202840398d411a7e40b475b927901de03c40a28349054244d48c08f28a4df01ac937806ea53b103c3a184f50c8a11641f283d12b052b2eaf7825304b20d0444193a68f4b15e4aa3425f811a1e9499a86531dde08040f395690062026c093807d0f6e1eec3de8f971056208c853838104be2b2c94e96069597097c01882012ad23bbc04d812700fa) (ReplayFast.packedGroup 6 0x4fc148829501ea05640a4891f1476248404c8a9715e116065d38581190a210252dcc89058e2552420cced02920ffc1488295052603d40ac82650132312c4698a5f21860b1c3e68c89041a29640f781eb14b608a42f3864f27ea3284246884092af1114a88495584ca255452f8b7312ae2a5a676c11b19da583c839c1fb28b201ea684c13f294933b608d8149116e33b4148829501ea056413280991476297c163813f18a933b61ff8d0919d934a67cb8f95117134260008003006249246848d0d8412581a2c0cba70b0132a60a2826504d2320c0a88117093e32a2255c291052a0994134810f0956528a64ac1fd1a853216104960e8b0309942c09279190a47c46624c8584ca49e41ff829105260a541438c85192a55a46284c95ac26527a2c0c581192a41cc6868c6d199e01ccb048d2921420bf442193d51aa534361ff906902522114421910f1f2e01dc03d800103f6023c686960784ce098c2b981a4a0e70ffc1328c831942323c0399069230e210c0198f972c0d325613283ff20e6312c6418ca100e641a4b048843192a3e5c01e9607a342023c654814529a541ce0188ee318da5844b0745818b023284639c02d26dd16061ff826505aa1604641814502a2534c6544ba7841e4a646398ba720e54f668d081451aa52e9e9d0944f174e4c7c0978cce974f00bc133826307fe05245d381c1033d4e8628e802f20d24e8442280e310424f64a88507387fe4c7c6369069108a210c3e98f97289e22e40978c5098e74a641078c7318b2343416a931f1a1134361328269028a05240a88cc52bd63432639c3ff00e20dd48398033041e418494c826504d2586cb0e8c51026e31b483488431f2e4684047960718e55876038837520e600cc0a4808f1f2e210c834813d18d9586e1498295253201c41ba9073009200cc107906107e6586c8619289234202440a2961d0f62211c8348d53026e334c249821f2462336a6a9c26504d2333caf58d52ac3b098c0758053038242aab0dc29505220a1c1328f97108641a409e812f027605646678ce901e60524569c2c701d62b4ab0cc1db2bdd57de09e95f6ac2f081c98f561588665442b09c1fb2c1d58460fd9054ac1f0764af7560d87f24c3aa52c7272949582e1f79230ac130ddc0219072ac0f0514af5c49f022d2a8609c95ea8f670fe420a87b310852a5e02c9072951f2a5c54782dd154157de07980bc842f085ca2755eb8932528aaf1c0bf056a030aae9c3ef24461c8430d55c7840a1c9ca5555b19092380aa85c3fd2a1556be2cf85faab1f0ff48698547082e211481e958e9fb700349b3453b888a434c1f4813f092649047ed84d50a761c4aacec7db02f153f62a38433071d0b3e05082cf29f94a76095929cab2b081413d93e71dda0692ac7c5dd236953ae10294ea84f309e42b581a6ab171bfc1ac876aab1305c40fe8d98a9e3151ca785583824e5606828807aa22f159c2f481a10312166c88b5067a0ce01ea574cae927d6039aabdc5730719553e65f9224a3ff046c7384855840a076c13d8854a24b113490550bf87d60dd409f872720da111486991ff07ae135245ac02d217e44e242ac0c3004a4f9a027c02d04f600dc892804f0382038c45a484983b615b4acc476d8eda2154424417183b605c2a85c1ff2a15551e3d89304aa5f076c2b390fcaa5b082c7e5550b8a3a1c0cace8412a97f1fcc95553df8cb64f7aa5cc84925dd4c3e016930ea8df0eec8f54cf387de33caa02c54727a14f7e38d861aa717196c2995387858a045a9c2c0a129f9003e00781f8a6b30ac40e2529d8e0612f292ec7f1000a4aaa92ac0a122cd1f3e1ab87cea46f57bc104950aa45f478c1048573245702e40d35221825e462a8c3c37520e5291e5238842a2cb0f641e59220a25f19dc395446781aa119a6b3c88723e921a6254837e829711440a594dd091e047443388690fa620bc6b38100a23707fcad85049a23603fa642cc8519060a82811c11d1c1533be0948cee8c0b00c4887882100ee0e0c1c081190c093fd6a0f84f499e71c9cac04b9f973e28fa389c713280930ae3368ff4968310fc05180be8f3f09ec89741f18252046c6c64103984230742d18b8c81cf3f740d040c781fe040c00783c703ed01e60638c2b078200c403c910f108a408c0468cf3011a07c401880790f6e3e5cabd80e71e5507c60468d4322ca010c1bb808d006201e481184330f76208c1c1854720920764a8987bd214e461cabd8d490f3e48a47af865503e23a3c0398133014240b4a848b4101864604015806103222b2a0f8cd49006201e43db88c303e23d4410c84930a524a72914c3590a4a05f28c3d57b01354596abd8f5ca09300c408c8f9b1d960ffc8c34ecb8236049c73343c1818e30ac1e0808d006201e43dd88232af6373c7648f4a878300c404680790f76208c3d8904922ca0f047655187a4f23adc91b9358878300c403c87b71f2a3e5c3df87f3058e0f04abd92891b9d459682a8f9a96832924589824516813b2e82a8dcf1d1e00d476550499b4a412404d5021858a060c0fb4ee98192482238cc8c50dce21e439582270e3130ae063807d0b3a48a4102807d0b3a30aa5a4c4ab02292bfe57f8b490b462d2a528c40b20b503260eb81cf0541031e03e859d011a00c406381d91dd248e403b8547221e566442290a1019128f651e85a114a1))))) (q (q (q (ReplayFast.packedGroup 6 0xeac0f15527aa8e3682832cda120ca55a475783ed1c1200b4a948edf0136549c82a5569aa523b7c04d83ff005e023470483f126963b4aa94c09b07fe0fbc1f983eb1da63824757802d2695516e0978e62a0cb368404d90651dc247ce99491f3108541968328eaf22c2516a832cda128b654a40fd809b005e0ffc9fd91dd1dc2193c8e89065243154a66d095291c12551e469809aaa533f54a2d552783f63f2ca8ec2011c1145a601a808f2bae45a2a2dcedf0136368444c8e09005a516a986c3f92619545610a861ca20b18fc7be9104aa233f04a3090cea0b300b41009058a9630804ac94835906a29028ebc6c3029930a661491d690d315442ee836d207a208440388692b712ede1ff921f00024cca5dacbb5177a11b45db54a5a41a02f280ed01d271920ce52088330afe1774201862ea8f3549c0d0434f8c760d3c3a65425854a07229fec01b00d54f663aa875b1801471e01e8e12870b00c48e38384a7ab551c3e353b1886640a29d0c4990266133a946d4b102524a3443180010f824c4a167c4a3059d4d5e64188448e9702843a54cf799ee33fa9a2c50b082a4b8c8ad531d8a0a121c9a253078a8e51ea974d47b20c2185426a4cd78bd60f6402192f319ae10941d152cfa98a4cf2916c49f00e60ddca3c518d9f2207e28c3c7d31f2e22e28bac40d00860e94776806aa1f71a04873c4410861434624d849d07c210443a1864d26f6187431f8715259d42561bb8375076623a2764cec9005e00d487d508fa1a2333a833c71d26f5409e28e908f26293f1609a90809d570fbc9744541836e15042cb4d53829244d2698c07b0f7e1ef44468fb71a5345d43004cf7827e028467b9278885b03541ce80f3085a165c02e81b70055345e15d869b1a0b1e443684ceda74e0d049d1806104a52d9e3b1951c839309bc98181c896ab16f47e04b278d6214d4a944b23a8e61912338c0a122a601cc3388b211f8e44dc59180b901de0a840e98189034600ac35390b4964702847e3922d29ae112c21393b08ce3198c3384b218cfe19ac22542f396ce2d8c3ad8b5485cf0bcc1738b2716420b7c5914b2785e20b945934ce98bd2151266dd5150f89335e9498e6a99a7124c8d690271039333e1ba83e9265933261f7871b26f533060918076996700d40a492490006416a3fac69d0da11f663ec87f521cd32a60198d04991f0eb4acd40f987fe320c3e285e1040244e403d80050002001c04780f701f246349a74c89a21e0ffc100913900f6001c08c91669907443c89c800721c931de20890b898db08240ed8567034d31565fc9328958b179c1f7932c94e32b142d18a7098972114421910f1f2e3f1202dc05b00552e9e1fc930690bf0fac2b28618877f0efc42f4b738426581a56bc13509552b3609d9060954b2a940b58163166d2a9656b816715992a2e5458a9305d22a9259cc2152c0d2cc633e866b04ce098c10394630ce616062bb81a4806716040194b2580e2582254bc11b20cd299603891868ce7081cb0c403387fe19cc0198a5d8292046c45bd0a1011721149ab8842806719cc019803d116e022c4698a5d18a1022e45b867328b2022c03d8119095529761ff84ab023201ec3db910f1f2e211404791a1028a29949778d52916f19cc0fd8c730402583c63b40338ce600cc45b8c7318a122de019867304ca12ac08c8a5d0f6e443c7cb8845116e0804469906924f231b2469c02d2bb122de63b8035116e46840a288d294bb04648af807b18ee04c41018c54806719cc01987b7011612ac08c961300f5022eb07820503f642546604033811600cc3398a5d14ca4a1c03c8cc494cb0994134957494bb0a4414a826524f20562019c08b1f2e19cc1ff826504d233240398499022e05140478033230e01e4680408b9f2e0ffc045808f234205144698d530ce625761ff8951840233f2469c26504d2335caf58d62811719cc019800111a6022c6ae8cd700e6461c76d8d16811700cc00587ef0ce60ffc148829504ca29748c383ad07b601cc1f283a302b2333c10092ab043e147495682190116336c4ae8cd312a22344274942494bb19cc0468cc500e65822469c033199234c40399187011a3402339c8d30ce6296e103960e8ce729747cb8a5b0ce60ffc5328c6d006a4f648614a658ce6234c52d8a65025e19cc4698a5b14ca335c28e8287052a41a442290a5027633040799615253929962558ccf18a229949d08cc494cb333c66b86790cd60994131918b20c2082c120873119821c0c0958b31164a0b7459c4a5d9086296c469867314ba04bc2554a5da0d2333a52dc84111a719cc1328c83195249e403983ff1942147498e8ca107fe023c0198001230e3b6c647467387fe19cc4698ca1147734a446ac84320d1234e148829501ea0564038814907fe19e4335826704ca098c1348a3b012e235452f8a5d005600cc0478f97108641a4a86873111a633a251dc14907fe2554636851d023e123469487db10b205e425b80e32c2925560a483ff27fa430a48fc8432141234e1748a648ce719cc420d2c5050e0a5413182692bed19ce148829501ea05640a48265196619cc6448a5b058e026452f467385220a5407a815902920ffc132813f108219cc04c8c4b11a6297c86180fb256a1f12339c14907fe0a4c14882870ce6098c75584450a46323c1b6938912aa211407d92b49083) (ReplayFast.packedGroup 6 0x310e33d866708952e6606884ef02b92e5e6218b970b3e2e62621c5a50b46310a10bc13b042d49c67f082d30142128c45c4e0586ea484470247d98fb2218a920c11f0fbf1f440a480030fbe05e2911c49f233249dc0ab8fc525b148762208449244528ee1ff8a3aa0534fcc8344bbf827642025d3d029221e2efc5d351bf823240a28d7c02d237e135a8d1d3572141436e28a90daa33749d498a516d87d64bca87fc409025221ba832c50b25f1333e08d8cce9fd3000490f4fd3a6ce4bb2667c8c30f6e4eaa5ecc03726192f1e8628cce97830f844024bbfaa521eda214c429084e04525b3c5a516cd2dc60d481c496df0bfc1768bd896db2db45df8b6f09c62f1a5b6cbc116da136c5b84bc189ba137c5e04bdd85be0be41788bdc9dcb0a2c14e80f29daf010c1d691af00d63f9477695bc9d9b468497b93729d830eb4021806c9d671d749ec4e67840a4f12706c12f256d33a62b08ce89c13028494d4b319faa2cc213cc1df04f1369624d92409a8f196c6a34d9d807e53da6a2c209295533e60198d4499eb04fca0148b980e649c23ead5130fa90f06050929b0ce107be08c9264826f026c1e08eb303de04dc6d283ad20da07bc1e08eb3026e36941d6804306ea3b5c28e8e091c1a01c47c188b920d221148528cf5023e36747334cf5875a3e0c9df86a70866010c0388ecd07da3b5c1ba8cf919ea466c25b8da1090a123420683e71cce0e8c21286810dda49da45cc3c11d6638247068ed720c241a41ff884510861f4c7cb88b91d8138260f783c11d6604dc6d283ad0086481c09b8da503b2038c76b83c11d6604dc6d281ef00860eb467a8cf91fd23b9403d81fb00ee3bac28e83751fa64bcc1e583d31c1200ac056819e9c130f0475981371b4a07bc02183ad03f63bac0008cf519f23fa49f88e09252a36827e9c0b9016e067c59e852d081a38249f84eeb8ada07841c781a7017201b2772d0651dad21be956886f0f6e4caa09bc523083a03ac29181372782383209bc3c11d663b9476b83e910863e5c96081371cce0ffc9444ee5908a443c98a8e0d07823acc1f692c125fa3b060978e6683df3f4c76b83c11d6611140f78e0d07823acc76083f90a46105477281192316025c8d14ee59d820fe47e98ed70a46210c41f930f109a1f8c4158f9707823acc0f78e0d07da45b4219838b23460ec4772803d243a0e6487f8da1089a49ec7758145082213fc6a988c529aa399a8d1c3c11d6607bc70683ed07163f4c76b92c9272145b68d1916d1b494c3e24984991b4253ec73351a3908e21443d888431056148c7e98ed71d820f0475980eb1b52120c02985a321a615b4772516d90863e5c7e98ed71d8207bc7068d531cce025c9534fd39d8207bc70683f90a2a10544218f97007a4d140478da1028a4c5c76083f90a2a10544218f97108a1f4c7e941ef9d820fe48b681ef261e36920f7c3f90a4610544228843221e3e5c4158077000248746d081ef0116051475b8ed71c124a8c77541ef9aa6399a082c07700f61234001880703de04128b6c3c11d6633e467a916d1b4a3fa608c837523463b2c8de8fe921a6111493c807322a6030c1a4913722d545b6b068ec0878345b4a8e83c11c19551e10f9380aa5320acafc551da2da3694a8e89551ccd5476291812f2712210c7cb916d1b4a00d497c91a1028a519e8498da0a2db45b403c8e0ca2db45b4b0b8ed6a2db428442288431f2e1f4c8b68da107fe3b6c45c80011cce023c9b2c0a1025e480e24f81450221468e0508ecaa2db4dcc4218f9700f2383404b91a100023b6c7e88ed6a0ab05148cc4fd39172399a770c03d0e86104476fc6450c7e08642bc92029dbb0ffc9a24ebd88123e5c401800d23413abe091840b029245b43db93130002000c9244e6388224d92704cebd093e398c20884a700023abc8de851503b20ffc9c488451086022c8878f97028a01ec9c094d303f6086446284fb0a66195476e8e089d5f028424f80011d5e04648b18c89028a0ffc8d14ebd9d7a398c2538e6722263abe1008eae9dbb09442f7835f05a53b4e832807a9d7b026c001800107fe4922757c07b221e2114834809a9cc700c400180010bce193c8b081290a32519c9248e5b01361054704c4111086022c7cb81450122534c10c88c50c89368676e8ee120aa3abc6d091611dbd368604d8da11da60ffc7e98e09082e2114887940f1fa654726d0c09b0a4654a404d8da11d7a3f4c704938910863e5c89a81451d6e046c7315529a0aa3abc04d8fd31c124e24422910f00f611148f195289b43368482a92871d5d415604d8fd31c1241547718ed2a0ab026c7e98e092a8e4284422882100620e0c2a38edd1dc20ffc90f8edf20aa07ec1f791d0aa8f3f4c03e8e08aa53080476f4edd81363f4c70483fd082e211488788211dba3abc03c9355268e4574769811b08660fbcae48e629dbb210c4158edd2a523b4a76ecda121a64a1c2b68ebd14823b72a94c09b1fa63824422910f10863e5c1fe906b2625549e0978082a30f21148c388429fa7368404d809719ca22641f88ed30a3a04bc731815b02923f4aa2dc215263d33a60c5858f19d1419688790909b43419404c8da128b63b7c107809b289e04bc98f8e6325fa3b4aa2dcda10136516ca368eaea8b7026c1ff95271c120fb46d090a110863e5c944945b2581549e100952683c7)) (q (ReplayFast.packedGroup 6 0x42c5388a9b04860e7c51e80b915621cd455a867b0ea61e240d84ab58b3a23d429c8ab51f4a4912558c8f5016a0ad40858a9b04860e7c51e859d156214e455a8fa501e52ad635c81bd2ada165c02193a295632ac43be867b956a2b0c33d8afd95fa168c59f4ac397e2168c5c04ab596fa168c5dc467b85d6475a32fc8f50d5202d415a810b14e22a6c1cf8a3d0172197c33d8a9980ba03ca33dc793274e0a5c2ce80f300863fec54c84650cee19ec21587f90a6641b426a860b0aed2a663c9824315322b0c55a85a317092b0e2368bef0d8605341758bb495332cec57f465f8f264e9c1a2829728fa0ad405680b50b3a02e40798fa50a6614c4249865f07660ddc206916b09fe0f4c1f2839d09aa1824556465f856a02b405c837523c62bec8b5865f26d60f6c1f2864891eb042c54d8243073e28f4087859d01720ad413188f521d2482405a8281034255dc8c7802903122b045618a990f264e9ca3e8b17085a4e442994b179f4a4e8a54ccab915321d6c58b8477168d2c5e1218b17029a0bac53e4b1791061e242688b5095831adc1a2956c953729c451e8253021e06745604a71873e28f411c8a7114d70d0435c81bb2ad90e7e1cf8239158d0e7e0858a9b073e29ac5404b098dda0562543c34328923e8a535c1eb150d0e7e51e810f0322067412188f514364da425884af28e201741cf8048947b066c12382491582043e491810e9123224460e492383b24912087c5470b3a02e415a8263124629ac537810f06ea433c1e583d115f628f435c85410342090c25796010b3128f62a380b50962090c51e4afb875a03ca51ec0b90a8e29ac537810f28f64e4408590cf079e482408a8a3c955b08e41a2835f15f529be0308f80821f29ac49185470b3a043c0c88243096213aca38805d073e0eda275c4eb1451043e2a3920921d229ac491859d01720ad413181a12aee00a4087828114de1e4c9d3834528fa10b2537c1a1031212c435c8aca885b08e43c993a70a6614c41d9829b092a3694206921b09fe197c21694f4821f151c0d0818914d6248c0858a6f28fa4e9c14d834506822b2c05a854721d24824abb81a101720ad4131918f021e2ab451e955316112ab6014859d1fba10b432784f9155a2ccc58b8b6d169a154409b8b61823a37ea5a6c7d7169307fc7004b3389f23b2c599820116d92cce0938da0955b13e45798da1162e01e478c8aad1ce52c5e70c85511c912c262ce8a3d2282100424a84cf07de2bee324865e947b3e8c51e4aad858e29ca537c547021602e413188830d7212c405a865b0f12463c2688b5115f629bc6468ce3011a04da535c54726d2093455685a514d5248e2a38021016a248c0d082410412090c25886b9016a0f941f183d307b6167405c82b504c60a0488a84cf09aa1e2c9d3872b052e19d4b0085949247251c2d2892295f72c642cf8b1695bb2d842d08b0894e72cb4597875b166529be53782ed06022bec2d28b2e94df29bc1758b0b0b4a2da2537cbf50b422e0a376cb49021d12be0db84ae89d716944bc44b1972e2e6c62244af837a51c2085c33f056a098c05a8b4d05a619b40859137219906c62578aa90b462d0c5e88c25181a30545de8c2309620cec315868f036112be5398a6f16fe2e1c57e8b9117262df45c2833b0c5612bc34281b186022b72086cb8d0b423072085c10d1ffe0ad419f82d3185602d45a68fe102164604131866d01921bb433a88c510f24e9c0d89471037e13ac2d5c2430cba19549f581a089d70ad41ea8263274e02e432285930b561e540b084eb1452280423689f68b5703242db85ab01e60684120926e821b0ad419f82d31856231405a8b4d021a4e9c0d88fff017208dc0dc823928e205841ea8ff50f2213ac48089f7280711b44764d6b9ab632bc6b58d5519e149c602b82529aab080c3818b1a99d72d446d08cad1aaa35945acc2030e0634c25a8cb51194a04ac6464b518252049c6754b4d867e2d348b18fe0969b0f5c1ee927095f30cfc1694af395e62be45a684e316b12be626f84dd16a12bce57a8af309b62be29ecc46b11d91cce1ce84648363062439941af856a098c15081b1035e51c2968d42f1f9a518496853cb91424b8e971938ca78b0db495a51758292230cace4ed7a2ea3b5a9e0c6fb157d4d9e0a88509090e4aea9abcda1268b3b6c995c0011d994c56431930f8fc605e268ac4371a2a4bba6b3cd672651498e422903d24c54ba6249837507e201c409e90d3088a4ba426795350a521b8c895506582a64192317c21f0c5d49c61e7927090df1024437530d807a4c92913c031244e4682980c405271a3b8422683e123594be603e8e0a9dbf00f42028edea5ef0ffc98052ed811e23567cb88d4a37f1044645c805280d12a604d84a91c0242844228455190f028464444a9813646fc04692ed0bc2322c643855107f20dbc01e841725923b34422884301ea40f441092b5105617ec1bf84a90842135c34786db0afa1242976cea9011a380a8dfceb1011a382a29ec53d00550efe21b83bf26953aae1f784930e363aac2698433237d4b6628e9183a3064bba964cded1c064ade1ff92ad8292579222ac08d1d52396c1ff90a106de55aa200c3d108a9052e200814a9067087c419529b86ee0ee61ba83b8a52b0b1c73a5281889251ea93dc4eb250134a6852903d1a5149d621b93cb0979) (q (ReplayFast.packedGroup 6 0x94a157c11905d60abc12680830216076c02b85bf0cba51f4a248fa30cb216cc05c93a712460d142d584d122821a9439590e90cee125c27d81e516660ea496487f903fe2db408e8df68b570abc32e811905d60934041810b03b6015c2df947d28923e8c86986590b6608e408782b50a0203cc68c804b124616ac765812708a916ae49192c90ff207fc5348a6714ee10740d481c7108a1f9481e887b2a7a29fc44d8a7c855f076c02b85ab0d5206542e185670e660a6c33686b714920abc3988795274d0abe15a81db0b5606543998a49015a0abc08c805701722a0c54c916a95070f341ee84ce94930a6c157811900ae02e415a80f315324e9c67294710f162d441e683dd09a91cce0ed85ab0d5215740ca82eb055e046402b80b904c61ccc24a8a4904a60d04ab681b928e20f3485a84d50e1633b2524c2b52766015a3fccecb16c11cce15a81db00ae4ecc05682eb0232042c12983410ff116ae1758263197e16ac2e881a1241a1b960c488828b570bac02b8a6b14de094a2a2c37507690bae17583cd0a890bae120811901720bac25180851f4613541ee8545855e12be02b82b515320644a3844a38232042c0568a8685d7046408586a5041202b41759279022a128c39842eb823209048c7819105d608240ce86a5048608f4157810f0172098c54d8fa3197e133c20083dd0dca12543958545095e220a175c2af00ae0ad454c878b28e251f49d383d507ba507c1a28ac2855f046402b810f021602e400f83db00e201cc1e983e305d6065c12182af0362445454d84d50d4a40ec3c5819d04124e9c29885d10e560d1427f86770e650abe1f183d300e601c408c80b9055d0bae1f183d300e601c408c80b905d613547d142eb856a02e402b83e307a601cc038810f05d603cc3c58a9b00ca50f42df8cec85d70464157c4cf1f45015e02b82af049a278a157c8e700af042c02b80b50b5609341aa8a49055e0bac54a4a6995060bac53a4a6794ce0bac5344a7194e237e2577cac12ada1aecaab8d61195e07f45b645ab95de02b40858057048602d4126918f0492043c05c8263013616ac32e86590ca615b4a3e814d28922bfc6f6852725924bec68c8d7095ff04dc04d8aff1a32115257fc13715fe00b40468eb51603102c2ee94b08b57463c7058ab523c641b42d58b9e95df015c121824d0492043c0d0818927fa2bbc9d1956c95df1ad45774aff9b4e35c4afd8d9895df1ae42ea8cf0956b4be47584a87836251223ffc3d10ffd29de18082ef14ed248e871809a8da33f44120931e8baf0f2c1d2439f83a649ba02bc281056a03cc1cf810b24f202b405a810f017233940d880571536175c1208a488cbf39d475892951479175e087810b073e49e405a8ce5017202b40d880571536248c83681d90bae197a337d5bd0746103c7ee45d783b202b405a8577150e19bcabb825303722b2a02bc2b50da2076405682632be62ad42ec85d70aba29ac24a825300ae45ac1ea83cd216a507c26784d50f161b84561c4ff0a611b4636894430f22134255ac1d92be6098c120819d24de17641af86d092470ad4085839f24f202d4087923301e6492c4918a9b9536408c6fc4a9b8236049c7324923841202b405a81d912462a1c1298fa5068206e49d38cc904512a1e02b893522d5248e0ec82090cbf50ec9fe823716522c740f58b12873f02b405a810f021602e41cf947d274e51241a2834112464914672920d150e2ad432f820904a6015c29987d1126a45ac30d92d323b61cb427d86770bd607943228af31eee391c74e8f630bc63aba3e8c5670bb1197e08580b5274e3394543920d12460d14087865f15361f4255ac375071e0674938916a8fa31f4478f819d0bb1197e08580b5274e3394543920d12460d14087865f153714cc179465f8e5e4834672814d0cbe07ec0ce85d91ede407c72947d18e5e1f445b288f591ea442409b48f58dfe1bf478647d18e5e05347888f231aaa3882376c8f51cca047c76a439f856a0e7c0ec80f2873f0d7c15a80ad016a043c08580e3073e1aec35c95f31ab603cc67295bd0dda32bc697851919aa493c00187d0873f0e7c131888303120d7c05a924524de015c49a947094e30b1c51ec14915dd0e7e15a835f015a02d408587f901e6025c1cf48f58256047474b47f9a31e0e7a087c59d285e043a33dd1151265197e5a28b2905da2c4a2d5d0610cf63e8a1cfc6ed1f45043e0878a3d049a08dc1cf82810b560ad49d945ab8b3a02e49b489e3020614e42bb8375071612bc1e583d1158219142ca439f821e093451e82b527664da44f181030ac20a04056824d046e167405c8263073e16ac8c085948b5716442f3840f158219121cfc6b90ac2093411b824115d23fec2f38297274e398c7c08467161a10c434087090e7e2c8a0d8c3431611043e51e810b01720e7c54d88f50d5202d48c7865f0362043ca3e94490b561fe43618a7121f205323fcc4d10ff219d424b933b099d2ac627c8af31b4129c657f847716a6168c58045ab8d520ad42ce8539274e0a5c2ca85970c9e29c2087c1b111ea06543548a9b147a167415a865b021e14e42d58a7195f615da087c0b50cbe02e454d878909a21df432d835f0362463c15a80ad14e20e7c51e810f021603cc02e86ed1fd63e8c0ac956d15fe1aecaab8af308ee33aa33dcb51229604520d8c65f016a) (ReplayFast.packedGroup 6 0x32a4262c4c504cf00cc14982671a763214b0781d92a2633e40fd82050a8e026c2f0812d0e06285a133c3750dda099c131826920da11144ab80c300c2017447d80aa898b09940198c65098a19e493c8d3a8cf3466c14944c580660a4c03a809905220a5466581590292099452f82931a1a33e410082c72b3e2962149c03319361314692836f14ca0a4c14a8049012e4a642028fcb19f2082c04d9221199653cc33c44c5898a07ec830887b15ae026c0ff8b3919f121ee5928c6505220a1c14a8265199605640a4813b01e62b4c04d44c5898a19e64208d3a898b0fb433c866b04ca098c25384c5010e418409d809b167257bc398824701a5131625386790cd60a4414a820b041e1cc443d807f013633e4255812b0e06332c0ac84c490f719e4253866b0e620fb4132809b19f21c0c54e82c727fe332a376c6ed03f6099c131887b03b6067a43dc94310f5160613382630b0121ee0198cf90dda21ec1008c9a92871bb40fd960f0cf219ac14882870c9e196c68680330e9a1b3c6a783bd1a960a4c1488229043e2a145e98bd1049a1d745e647f980663492376c6ed00661fe4442ca5b19351fe601986ed1286087c2f18c8503b2583c67c9513040a151c04d85fd110a223c3f787c103e600149ed46ed928600cc43d8c9b18ca00b451e86ed05260a44114821f0ff229d251ec40b041233e42ee959292871bb449bc0331a9524d6284901a926715fc4f0486590fa21942ac48918bc241e2376c6ed10f72cc410387f9849657ba378cf9127011bb6376864f0caa1ccc67c80331a9e31942f0802d21161bc483846ed8c9e1bb2399c03319351bb632982870cd6195436780330dda34fa378c7bf0dfa223404d85fd040a151ca6446ed9a9e33e433c866b04ca098cb07820504861cac04d86fd0d862fac5fb82dd180d1ba67cb93808dcb210c84b46d195220b7454e44f389e60d4406e874f0cee11a2336c3ab233a0f442f7838b2216109489f456f8ade3812331c6f12169197e3ff93f48b5747fc70b44df868a1d3a268c6e91f6913160a48af6895f4e1416791fc8947052404541b5868206d21f1c3d307c613520e8c1d1291d119e8008467025237e2233c11f2001015e13d8056866f14747b142c9866e0b2219ec4df067a50d222ac933126a00aa216c42d15ba2d7a216c42d1606167c582442d8b4616945ad42f380be03ca15ac2b116e10abe57e8b428373224460c41af8ff204da0c8c191025604da0c8c137023a3a62087c18b0d01042e085812b023a39c2085cead023e396a056c3cb079e13ea032c341037255b202bc057056a2a640d7805714de128c0568065085a0f441e783cd07a60f2c05a82af021e042c05c826328e20a048c7887b0322062456082f30daa06c422a84fb09a20fbc3c4872b0cee07945798ab10dda29a222ac3f50cb2197a179cac114de094c1a08a6b0c7e08a20d7c0ad035e015c15a8a98835f10b41e983cf07960f4490b8057070e0fa453780b5231601941e682af021e042c05c802b035e198c33686b50e62064443d8d6b0b5632fa0d7c057056a2bec21683cf00ae0f4c1e6802b035e01941e5810b016a0ad413181b109ee0f4490b82af021e03cc1d8942f0a82062456088832ada2bcc55682f31ef106be032842d079e0f2c131846703122b04441947d09f5019621683cf079a0f4c1e580b500ae042c05c82b504c62a64a3880ad036245ac22a8065272214b484486e480cb11543c9835f085a0f341e982b500ae2a64056916b01e6019453783cb095e094c0d78a6b0d7632fca1544af885a0f341e984ae88ab10b41e683d3056a015c54c80ad22d6042c05a80f30362019453784a3055e043c29986d121a60fbc2628455095e33b222ac2430cbe346422a87332592026a399ca3f161e295c1768a3c88ab01f43eb86ed08aa026a376c1fd147d197e32f807d14e24be22d5c733048608e42d58b1503d62c7a2d5ca5508ee24da216c2af016a16ac9068943085a1bb24a1c05714de02d415780b9149524de1268a4a885b0abc05a842d00ae11dc7c08061149d1cce5958b2f08ee2cb2216c5ab241a51f415a80b9055e02d41408a73015a015c13180f315324e9c030806505360d14466957728e245ac0c88937219e10b42998d192a5e125426a872b0cee119452645ab856a02e415780b5050229cc056805701e60184032805d0e6616ac3c98937128600aa49bc0b90322062456586bb149916ae53b82b501720abc05a828114e6015c079805d021602b40d8806506be16ac0878263126e51c48b5819103122b0444186bb2aae2bcc533865d149124de49b8477127d29de02b82b501e6019402e873301720abc05a828114e629dc53e473384c61ad4a1785c3110616dc0c48733291d29f615a828114e6098c5a5894716ae51c42358189169e1aec4414a7780ae0ad4079805d00ca01841af80ad016a0abc087810b0f221e4c3c58947165e2da4a38916b03222c640d782ed197e33c2539c939283e24f4236846b129234144a04a699bee32b4163888314e63932533cac115de2ac2524ccbf1ac121ee0ed8065031a4a6ca384733845606fa376c057056a03cc0308a548b57021412080888947042c05680b5150d0bae175807d1e023c4c76e8ef485d738d47238edd1c510abe25182af021e0bac36886ec85d70abc0878a9a835f0ad4ab681af2b0a)))) (q (q (ReplayFast.packedGroup 6 0x193c7ad83b70b2624cc7b04a7d94fa05ac04b8dd3005e0ddc10782171a9e354479783df079a0dec01183d50c3a187c2a386a1221a1cb43708edf07063d8459a881e9997268c17489b294fb0dd4783816b86ea334c9199299041e05ac6dc931f025e332a0b5ccd325320ddc1ff816b1b8e00bc66a881f1052208c7cb87b5108e45a20b5c3ff19a64a64107923302d63354017931f025e37746cb9187286105ae01e8ecd07ba0f5440f8829104629f47cb87b5108e378c89a95a102d6384266accd32532083c7ea83770be60f7c1e6837b06ea0e0c1c085470d26474430e86590496093410b8593076e05344e1896d13c20d5c0d585350b421f9a669c3cd06ea2264960809719aa04f40978cd299ab0f349608899012e081c1bb8ceb19aa04bc83483ff230e3a1c9888d9699d70f349614cd586ee0f7401483d51ee63ce46ee83f9007a00bc7f78ecd1ede3da40ed8a7d24320682669cdb919973c4497e8e7a99430ed44c44c9b99360b7c17189909937261c17689d2930326044c382e51345260616f82dd1301323605a88de98cb20144214c519db63912622d243235e168491c4ba7974e4d1a582c3df079a08345824c418b7e23a261fc451140130961ba8377076a23a2611c37706ea0eca60ec9d313620b744df4c1993b2507c4874c0d86f60dd41bc8d211a461c4a603c9f313f2300e1bc837708fa11c448893a513e12fde350857697eb11bc48d4bf188da11ec48942ef926226cc17789d2979b025ca934b8d81de17c2456ce3b00f23c1a27ec04309f919762808e3107fe19745e68e3d171a390c99a84110e86389401e87b32b42051476f884307c220ac4564b8d87fe4ebc425884311263e5c01c8b8d254638925c6c65d03ce16740258ca11946327c652840d00860ebc54393ed074603542bc858d11062e34ab181cb17f52f365e68e4302a238c45f7c51117d74ebc4218bd39f2e2f4610f9376979b4cd417e8e24978301cc24c960a977b19a48974bb9815248f20a5c50f02952ed626680bb09a52e862b385731c36151c71a8ba11c7e10dc1bf8823108e41a25d0c3ff2142211442188211f2e0e0c00092f1011e55346fc4b9fa82e4e22134c187108902a613480a927c12e6e0dd8ffb0c7d2e5e35c86b502052e4e3c286ce9723126c9f04b8f893a4f82453ce211b72229c77d4b878d86149460a45999c8a047c6ff453d86f614f229fc5970b3214fc3a484110c892e161048576821b043460c4595852e1d142ca4b83808606f42cb4b81844e398a5bfc3ab23392df637086990ede1caa259c7550db212ca15ac5a5056909b615281c3260609b25b6c6e70e612da634d8576933b267c3b1899c96cb43c40129152814b01cc01f80a4906f4f2441b415d81a20d44277815d1ff249e42974b6185720d0452582a101aa13fa5afc69104de4c0c5b84313898e1e1c808410982120d2418942f381a20bca5adc49309a52d4e92683a896a33eaca2341c98d2a07225a7c5bf076506ee31f81bb0c892d361f585730c390cc62a0859706f600aa0e5c33103520aa40e54b4b8bce192c31f4b478a3e3b9a5a1c14502923adc7414b33887e111c87943e387c6362a32fc7270cbd29868698a7522e5125e24b86e309a90f8e08c81f1024e36141f18a611666361a530cd9307fe55c46c88b4710a90f8e1ff80750132314c628872707c6361c5a18a61168f10cc9ce4a6187de1354249815b1b1e054453043e38e4e11141f190be9687314c628837d16860ef232fd3f514e6197a5a1c27b14ea084c2b381a70b9a574a59dc60528212cce6298c5121a611141f48a7522e6158c389849709a9043e388872323c615cc220810f15fd2cc661b8c390ec62ff2597c34b05b10e8635d86b907412cae0fd8604965330fc620876318052c8e3279330963f163ca9f4b1d8e3a195c30d4b19851a0a240b046078c0e184c1f34b1787d2111467b4b0d892614a466984cc960b2bbc30f4b03876e279a57fc21328992bf6351844a95ef1c2438a90b495e715fc4e64aef8e221c8c85a4add878e17ea56bc12f24652b4e09a8acb84164182561c1ad0c56160a558c3ff25d9061e8528807030e12e2556c3ff1db64bbc54ec00125fd2a6624f811080df07649fe806f016a067a548c411103e2f0453e46f18bba0ffc100821f115e001400086f125552a1e02183af00d92a0e24c80a1255129fea04913494fb207c4119363108e1404ad04a75814629d253bc459075129d609f827b087e030a539c3e124b649f2538c5291d550e960238591074929be2f081ff220529ae4218a699f2e551a533c5e70c9e52ca532c573243a478a2b7c3eb28aa36942b74a5f857a18e252dc5e70a5a14cc52cc4110c9a42e2199c25b06663eac5244a558ede4cba367c2bb0d9d293615d87910fe9292e1a694f894931a445c74a3d8d3a0b0250bc0df26f1255e0678056928710945d04313862643d247dd23307e215cc8f184430996519244fc1e71a3121ee2199306908302fc060827b028519fe0a292288cfb130c225466b8982112a2c0c581006619e467c8c650cd6326c44282090cf919ae33c84c50cd60a1c33f829504c609a442080f32a3d19f601784c5246e53240e0889e8ce7076c0d345818be621ec262867d0cd6081c339858090f700cc0468c9a8cf319e443d8c8519f122162ce807c90f700cc04688848cf3) (q (ReplayFast.packedGroup 6 0x3b2e2e489c2988f0dec1bb8637188d0a0e04d82c71cdd073607b8e5a838f073414181c69d5700a40d04e9d938639342e18d049d0f170c4f648a7914e39362df85bd1a4938467088a330ebe284a708c7650eb22852453c8a71a0938163b28767145d34066808a2f0ece284a6f1c027018137767e180c09ba711b44fe4dc78b9a270a335c6a30cd535ae5188759145d35860b58d010ec61d645d68a309aab05ac4e989d10eaa1d844ea8bad1391353e68285cd1a49352e3b189009a77019c1da423d857e08f268ec46d138934363b089c89a031d8c3b28a10983711b44e34b858c6a164a582c4e908c12bbe5778a28949316844bc4a258d6e1b8485a499593a2167c4e5496785462922470c06101811cde2d189ea861707ac470423586ea0ddc03183b6845f0dd41bb8d030afe347a115c99d132906c6686822b046a182469b830b045608d4304860d06ee34341bd87370b2606c40b58375047a08bc57989671d62326c5128b05130e1d8c4c84b0586f60de45c289bf13a60bc43ae89b1160a28ca5c2c37b06f20bfc17c8755134626cc4ea8b058d523fc2512ca25131d259e4b3897f0b462892579cd3b12f9289651782f913a108be306837706f6164c1268fd5045e259c4bf81fd160925fe1ba83771d5215fc75a422f86ea08bc758430b86ee34341bd87370b260c2a11ec029268508d611583771a1a0dec39b8593036208d411e830b86ea0ddc1d989e0846b0dd40148eb1046a0c2c1dcc24503410c2e1ba8fd5045f386c0fe8375144a236c11788dc846b0f341ba823f049608d40438e1b144a07f44bf423d87be0f3411e82090c4108f6686822b0c220dd40148377287606841db8ff713be167c4f5422b9a1a06c439b823d07be0f3411582090c3908f61bb837b0b2605ac1ba82870522337c6808d111a3a0da41ac8af284570f7c1e6816b1a1a1cdc115861f077206c41bc93e1061608f21dcc37706f6164c1ba8d031a26555468f423d9a1a05ac39b822b07720f7c1e6861f0e1e08f21dcc029112e0afc0cf423d82d6343439b822b131a0f7c1e6861f0dce0ddc1bd8593036228a45108a2d13761d744e781eb13360d041188237291a25e40438c1b0b462e841dc894484570ddc1bd859306ea2e1430a869b1a0a08ac11e899b144a34fe5148a2115df168c4bc4a25843e3c72115c3df079a187c1158d048e6f3434327837506ee0ecc4f3430b87be0f341bd802307aa47ec370900e836334340b583df06ea0f545778d130362347c3278c2e83630dd41bb8d030d6e1ad414f86b907ba0f54013857f1446289c3aa875d0e6e28944e68d0f06160c6c0d890889a7334e45124b0586ea0ddc7098b051c3d259e4c7898b0b46259a582d1c724092bbe10683df079a343458286ed15de18840148d3727cd34ee4b5876312f534e65118763139934de0b5837506ee076415f82491a5f0edc692c9c313d61d8c4f64b0586ea32a45824d23945a28a43ae89ce9a43090447e4d198a3e149c77e4d05945628a43b189ce981b28345158761145124ce2809046916b1b84516875d145122b651687591455229e2e189e687730f741ba802702320ee49548ead0246396a1dcc3dd06ea009c08c812d02424aa4738416b86ea05ac1dc8e21115a0ddc45a814d024e229a45ac375077222b40b58377181a229e4538f06877322b445a83b91a3234121dcc3b90cb20ee41ef8933079a46e21dcc8ad02d60ee46c18e531a0a52bc71d4d199ebe4c446f443b99a320ee44f34d19877201f41bb88ad116a34141bd8d190c9e164c4f0857f1ec252bc6f54d199ebe52bc6f443b986ee22b41dc48b59a32341445683751a4222d46dc4d21811a3466499816b06ea00a47108d190a8e15448a78e529a330dd40b58e21115a360c017838310521ed41ba816b1c4234144568d83005e4482682c16b06ea0ddc6828e2e9a1b0f7c1e68536915b0ddc456816b1c5e0dd4682cefb006234e469b893307be0f341bd802307aa3cbc03c8edb21423ce442291fb0c0933ae22690ba99a71f4c3f8911a973f0b1c06348ad926605ac1ee837506ee334c5cf803119d635446a7807d115a167492783b31d262624474913b059e2c1457795f5216a093413f948099d72e7c669837506ee01f42ce83b319d627ac1fc80311142148c4228843209a2084415846d0706167c1cb4b9f86ea0f741ea8f0707f2148c20a88431f2e0bf489a8d531e32051473d8b9f1d6e14ca67fc9eb19ef11c44ec4ced921e11f44f54ceb803a3f0c7e6806c99ab0de41bb890108fa11c446593a511d9334e0b58cd519a637fa66ac16b19aa38ec291816b1c7655343d94cd582d6391428c83dd07aa0bf47268e3b0a662e7a669d2b71c7532861e6837b06f21c4c67f4c0d86ea05ac7108d231a420f34094811b19423c4473d90b5181a111c67f4ca186ea05ac71083df079a0f5408c811b217a39ea499c20512652cd601e92268f8700b43e1493383f624cc0b58377166a0ffc717958302992cd60b5893303f60f741ea802707f22cd480b8417108600f47668f97105639346a99135271a37fc0a2844d22012cd649983f902d607ec0a683752b06388253ec6a5034524ce0b58e3b06ea3c1c104807882d70f341038089027605340b589331ebe0ddc53e8097040e0dd40ff8ca094fb0f3444c49339faa0ddc0b58f2f06f60dd404b8a7d0cb2) (ReplayFast.packedGroup 6 0x240c0b5890b04fa156404381b10b461a2c68285b5028e00a435481a1048a352a2dac1b106ea05ac2ac80871216168c13e868b1a0a1f5c0cd8197127a1d8c50d85f9131d051e2ce81b106ea05ac2ac80871216168c13e868b1a0a1f5c1bd837915e60aa42da819d0b5224b469c87630dfa1bd435881ab1ad6263c7f889bd038a097419787e5101620040f590350456051c31d8d6112c516d66828029003a068405a824523620dd41bb83b51a4915660d880290b6a1564ad585bd86f60dd434d85bd0aed15662ac827d0b46242c0d8816b0d2a131c5be85c08d2b16d404381b102d60dec1ba8029241a1a540d145b5a88a249a2acc55902d6242c2da808703620dec1ba802928f21a5634d88a70aed15664858559124d1a2e0b584c7063e1a9480685c48beb28342e7c767145117162e28a150eba28422e2c7670ebe28c22e0ca2d0ebe28322dac6b50b460dec1bc8713050e3eba265c9df063b0dd41bb85c907650c1e23d890c84fb242c014827d060e0c74265831f0642069218ec90b005209f4183947905b6021c4e581b106ea1f5c18e89a30d2a16d44e88559960a3f3218ec31f063a274c2fc8986860f021c13e89cb0b46242c0d8816b06ea0dac1bb830713a61a3426587d70dfa1bd42fc85f51d52337467089870b8227443b089c9098627142da819712d616947588559139a16cc4e145598a6a156443a809b0f560fe421092f48b6b272c1bd802906ee268c0d1868b0b6a1ff44e688770b3e14d42ac45c1860e132c13e85a307ba0f3401485c1099a1a74906903703451706043827d0b46242c01384c30b82225c6ee45c18052173cad544cb810e09f40b58d05099648342e244cb80524472183c27d0b46242c04384c7099627244e289cf010e00a4183847713a23fdcae04307810e3b2c23b89d084fb168c4858087036205ac1bd837504fa0c1c26386a10e5627242bb86e113aa1d6c4e785bd13a10c1e04381b102d60dec1ba83071a0a1a6c47a4307810e06c40b58e9d13a60dd43eb86fd06f63ac42bb869b0d86274213ec2051216168c09c8087036205ac1bd8375060e170413e88f59d3a15da2e0c9d302d600a4192819f057e27443aa8f8913a90c1e1bd837523520c7c18345a39216021c0d88375005217042d189d30e5e0c7c190819f034a24144e745cf8b9e270a2d1c16b03620dd447a86f3010e00a44a68d050b46371c74e94788b4705ac0d883750de6021c68287d70df627443aa89d51e162c0c4e685a312722bca4a6c37502d606c447a837b129a2c145b4816b03620dd44a688f500525114a3c4b05805216f42e59478929b021c4e745c582d600a474e89c30b9e068a2e0c90b06ea05ac0d885c511ea08142e049279f92279a45ac37906ee2c122e0c37502d606c447a86f3010e00a42e09479114e249a2e0c0290b820afc0d281db112d17060b587630de6021c0d883751a0a263c3eb85f91436170469b45c5921606c40b58375005217144a6872f063e0c8464d81a50d42241445a87289937253448581b10e5e0c84014831f033d25362e2808702d634144a0c921127b05ac043892d12730dd41bb81db03b234ba496c99102d628bc3ae8a330d6e0ab435680871a0a1bb47028a1303620dec1ba802906f225f40d0819f0d5215dc85a8ff10b3a16a436b89bf1a7209741978c9b035607143f2880b100240d40f5822b028e18ec5d689649243091448145c58b8a2482494c69d089524860d8837b06ea248434d8e870aed2486014920d03463f244f645c5921606c4014872f0d320c7c19081a506f60dd42bb85c52919242e4858949124248344944921804e09ac05e890b129200a47e182c10d36512c4a2490b9216021c498816b0ece14cc4a0490b810e24c40b583dd06f60dd41bc80271296242c4a487670eba25044a689450d6e3e3437086ed0222248438990b51f0e1a94496892905ba052472d490b810e24c44a581b102d60dec1bc86b5121625043af8945129a1bb43898b7c9217021c498894b2076242c260893907ba0f341bc83772bb60a34232846f1279252e0b583dd079a009c4a584d50ec6252451e94a4976711bc50049bb945228b43aa8a2a82831d6c5144087810e05044dd8d2103b600a49f349bb810e05045d9898d1e3e266c18382b306d20cfc0f589ba9e3f021c11b88fc9767021c6904b8580520aecb024a7d80521a8453e48db9766030a185c3171f750c1e0ed948c84870d04aff408784860934043424383620dd4121824d0472092446d88dd062a5234183830a810f0f34121808686331a8c061414183620c640a080290486092449381a0969313bc7fc414186ea0c641e681410486021c0d8831511b52c0e1bd837717090c6647e8141848209340a081b106ea0ddc4c68315012e2c0a18ad3f704022d220a0c14106320c54123948c9e3b263450c85f9145505060a081b1004e09041268247124e13ac44b905d0d9d13ae2758a18924f0dec1ba80290aee09f40cf414186ea06c478d83cd0282249c78e90811c353c7665082451289249e1e683750112386c6508201124d32861ba8d111a26046c0948e751e160b3c6508447216905061aa816b02320c64184852506ea06c478d8f0106ea17841bb8ef507ba0dac01383f90832211442688070fc605f40a281171cea43942468e1b02823c2a78cc5c911d13b9e48c847b13ed))) (q (ReplayFast.packedGroup 6 0xc74155859d0b620bbc4cc897705522d7c90689a885df1a342fc82ee861f0dd41bc869d039a252c22542ef92da265c4f082a9035214d43f342ab83860a8c13e81fb02ba08f418e889713be0be44f7896d132e269458182a916be16844f042a382ba05ac456899b12be22d450086b3019a279c7e48979241a0aa40d48333135909f60e1815d063a262412288e8847f18342de41cd86ea0de4261892882bb05ac3b1835512923414680873702ba258c0e6823f137a1bac7fc834b069e13a43a6822b140618d40668d39035a1cdc3b188c5061e26bc1518332847f05ac3b1816b047e05ac1aa8d050476240211fc3551a0a08ac480824503d6263a0e6c16b1a0a0dec1bb86b10d6634e450186350b3613a414b875082bb05ac39b8d0106aa34141a88d6109de2e2c31d8d39045606b41a884ef02d61d8c5a489bd05c609746b0863b17960ddc2798b8b1862280c0e6815d02d61d8c5fa89f8839b02dc05d891b055626bc0658b50838705ac3b181c3039a05bc48d41cd823205ac0e18d010e6e1f943b181b102ca258a0e1c119004e070c51e920d0185070e08c8027294906c61a88b98828f0d448e940fb88de2762043c5c1139d02160438085028e046401380c3147a02f207bca2b0eca2832043d20d010b051c04381b102d60dd407d823f04fa0bbc04280f71a0a28bc3eb81c304c2286c2fc898f048a24020e1cd01137a0b84013811907ba04541ba8377064e0734754927b09de280c2288da081ef0bbc0a3823f010a26f413e802702320f7408a816b06ea070c7c6896301ee331451283950d4a16d2042c68b05de05ac3b1827d01f6021c1ba83771a0a2c0c69c80850b3e28745a78d24810b0bbc0a3823f137e0b8407d816b010e341404283751c36328475842ef84fa009c0a3811907ba08fc08a80fb010e06c40b5837b06ea0ddc4e889b30d5a09741888d0513a60bbc3eb8b030d0a1bd437d87611a72272440589591aaa0d4427984ef0c4a18ec4e3874f045619940d685771396265429a85831dea3c4c43e845710e50c46043868b13a109f6043816b062227444ea875513a609f42e78087062209f44e8816b13aa1d544e98319028e046401392ea84fb05ac043831113a227543aa827d13a502160a38119079a02241228084862305ac0a3823f01f60dd439b83110eba270451682e10dda15642e286c31d6117161bd837506f21c4c8d486b91a26287c2cf8a268ab309f42e7431182d61cdc0438319028e0c441ca827b0b690e560a38119004e1562188c147023206c401385590e5d08fe0a38119010e06c40b58027047e0c641ca83110e6d0e560b58087047e0c640a381190362009c4e889d50eaa274c188c6e70622236a18cc5c5220d08fe043816b06f60de47f8823f063234044e88d0d13a50c660a381190362009c1888318847f051c08c87e51f1103ee0a38119010e05ac11f880113a2274c3aa876113aa27243f28f89028e0464043880102d608fc4e989d10ec227243aa89d50fca06c41ba8d050fae1bec37e83771366202c4ac8d5509e618d44e389cd114e0dd41b583771cb63aa404d80fb072a51d2453c1470232021c11f904e901726cc08c83dd079a0dd407b8e5b1ce20c9c26a816301722432400c147023205ac11f8d010e6e1f947c48801047e051c08c8087064e202a400c147023205ac11f8d010e6e1f94400827b1017051c08c816b047e340439b87e5010e34140e68653175907361ba880b0ec626f40e6896290170dd44df81cd12c920061bd83791f0e09fc7f847e587ba009c08a8b4902211cde6b587630eba28ca11fc23f0d171a2c13ec1b10622051c013811907ba045413d8119079a4b041ba827d024e04746f7427d86ea09f472d468b828e0464043816b004e0ddc06180bd0d4651dc2e784c10d161d9c2e28a0d0d2b1adc37086ed21691a2e4e384711391173e0a385b58232009c06185a38d460dd41bc844a839b0b840e6423f828e0464043816b004e27440e1823f0ab313040618147010e27440d8855906231a9437383110e55156608c83dd079a0dd40138115137a0b8413d8e5b258209f608d8e00847f0dd41bc8afd03621cbc0a3811910a9070e08c80270b8a284435b86e10b9e1bb485a86a311fd051e043816b1216168c13e8559028e070c11f84c70b8a1adc37085b51422173c37690b503b629f22dac16b010e242c2d1827d0ab2051c0e1823f098e171437086b70ece283437690b514fa17344ee423f805234146a78e4d0345070e0a3855904fa168c4858087036205ac1bd8375047e15dc33286a11a0a16d44d78a2f1ad60a8c4b38b03069e1ff469c899d0fd6070c5798199131e07ac4de88c5069604e416c41c3835a0dd41bb8b7103861cdc02583b68b6b06c41ba816b0ab2021c11f837b0aee1a84682827d0ec6250211fc1470ab209f42d1890b010e05ac01481a3034a1a2c2da8767098e08fc506468b828e00a40d281a30ab209f42d1890b02d61a2c2638a11047e173a345c1470052068c2ac81a5010e05ac2dac23f1a09051e2ac827d0b46242c04381b102d60dd4014868b1a0a1f5c2da8af3028e1a543b186fd1ad62c0c69c826128f2286c2d08eb084c30dec1ba82608d2b05ac2ac80870362242c2d1827d0d1616d468289211259051e2da816b04fa15640d8890b0b461a2c0438d050052051c35481a1048a) (q (ReplayFast.packedGroup 6 0x17e617a94248b7716ec48045cf91fa0e5400e8c2500d623e42e5c37506ee16ce2d983b28b8b0dd41bb8657076516ee2dd8395184a00a4013801d11de019ca0f847111d916ee1ca801d184a019ca0f80f700d623f41ba83770f262d3c1d9859d0b76239407b890305620e5400e8c2500ce23f447688f70b8a2d9c64688ce8b8b0bec3a986850d8e228c436877b120e12cc23a88eb1196057c05c88de8b830dd41bc86ab089516f61ef83cd0c32067430f45bb872a235a2dac1ab26b10d2e1a58c1c8b631a6c00e806b00ce170c573455987be008c00e83d5004e0ddc0dd83310c7d155e4c682ff13590d2e1a58cca8a771ad435b879689e708ac50044ef945228842cf8a18872b0e5447e44e9836616ec2cb4333980e0ccc23d847914210cce48a833312350e962748913074a2442274c4e9074a11cc4f944e993fa11e44f844d18f1e1df4265c4c308af132c22b89fd08fa280a265c915123611c448944c387ba0de41ea837708c2119406e84fa88d30de41bb80dd08d1115e23a847314210e96237846b12290e561ca9094869f00a400e8027069d0e562e688e8869f335447740cb819603344e941c3819a070c519434b85ea0b8c4d0433d865e0b8c1ad43399c021c0c70b423d852a08f20e4c34503910cce23b8c02864f027c5c64321967223ea189c6b709a10c461f99464861f010c33742f385f22dba177c75706790ba61908312857b0af417942c987d64c2a160c58119510ab634c8b928557103c1d240cd8de60332153c4051dc10a96206853a854707fcaee4285881e570a13ec3d119ad096e1e790d0847b0a34add41e587623baa0dfc11f259506b609594cc81ef240c066c0cd02d603dc0d68c0d049a00a400e802712021d8447741ad83ca033411e82b9047206b41bb8b11003a00a41ba83b30b6606fc1da80610a620de49d286ed0386241c35b834509de3674150423d835a0794066824906ea00741bb824d1a7507960d6837506ee0ed40f28919035a018447e41e583ca070c51688b52a4508ae23a891883cb03dc51441ad93ce06b406640f7819a03dc18e81ad849a23a207bc0cd13ce3f245c240cd81ee05ac06589d10ec2272429880cb02d627443b089c903ca268c153825b0386275427484ef138e256406689b30dba0ba411e84751219033606680cb13a21ab40b58d05038627541bd83790dd63fc494f834f0c4a18d41158d39067206b4142887f267211b44e586a7138908f606581c313aa05ac4e88761139213a44e384ef047a02dc68e423d819625644e881e513460a9c348823d126107960e180cb13aa05ac90689d10ec2272413e893103ca271c15184ef12b2058c48680b91a390a8e06581c313aa48344e8816b0ec2272413e87e50546056c4ac42a3819648344e8816b0ec2272413e893107ba0f340b1890d0172135429741e586f2070c06589d5241a27440b58761139209f4498837709d213cc0f2895902c6243213ec0cb0386275405d89c513a222d460d423d8ff60b220e1c1c3019605ac11e875513a21cd44dd816b0eaa0934480426f88f6247211ec1c30196274c0b587351376093448141c987be0f7414d833f0cc5070e0b580f7038608f40e489f7241a09f44d886971f9e345c2ce826f13d909f60b581c3047a07244fb868f01ee3f3c68b859d13ce09be7e485b702d628ac35786d9135a28644bc8a2104b60a9429a827d283e280420f87ab0fee21d413786fd0aad09f62198de2847b28ac3ab8a0c838708f426580f70daa070a11fc9dd0392275a0e1c0f71f9e16742d885cb13c225b490689a5054a06ac0e187ed0389070e4408ac30472265a07bc0cb139e0c744e140cb82d6032c39a87590e6e22b418e89ec81970d540b580cb1466070c6828a2f047e287407b859d0b3e2c0c69c40f7819628cc0b581c306aa28bc156823f143a3494682837506ee03dc31d827d045622043f683b30b9a2dc457940f7819628cc0b581c31a020d5451782ad047e287469288b5140a34141ba8377253e26fc23a846d076a0ecc48e89fb009616cc2e680b91a722bcc07b89b084fb3414312863b0c6a08ac69c81ad0b0508fe0b58355038634940e1816b06aa34141ba8377169d070e06581c313da170c61141c38196070c51541c9804e28f43fa81cd2081070e06581c30b9227b20e1c0cb112e27b47e4815d8052068a0a3c5c928c103de2d081ab05ba0722065c16b0eca070c0ae81470196384407b834f0cca40dc11f40cb828e070c0ae830f04fa0a8c18e8c4713de22d41a786650dae1bac160903712da275c4ef890f13b226d44f082a903561a3c06586b3083e097419793ac854709f40b5837b06ee22b44fb8a19116a3dfc34789e7140228847e486b3083e292429a920d135a096c4b387f70ffa1eac43b86f50aad09f60b5869b058208f445689f7123222d45d94147838605740b5827d05460c3c1558147115a0c744f7414787be0f541bb88b516922eb40a386d706220bbc7fe823d0c850c461ea8c23063a16dc91a42ef8c4a279c4b689d713be27644da86350d1e107c12e8b2713c10aae7e489ef028e199481b89e6854705ac3b282a2847f0aac11f427d838605740b5876504fa0a8e07b944505de08fe1518a07047b08fc11e42ef82d603dc155c5c913b90a8e2a380292b8109f60e1815d054651140e1815d054609f40fd823d05f2) (ReplayFast.packedGroup 6 0x741bc837702be1704066852908c205ac22a84f282bf05ac4d68087004e293400e806902d608fc0af82410aad057e51480cd0ea60dd41bb83b30b3a057a11fca2b02d709340344027804e05ac0438309047e09bc066430988aa0072013c16b010e01a40138779019a08dc120899f13220c6490680c3061207ac4df423f847e28ba18cc34505761de41b4426f8efe0cca124c06907be0f3412682410c3d05ae0b5808703861e4400e84550f263b9c514423f84de27ea0cbcbf920d105ce23b801c82d70074034835b0666021c0e1878f00d200a401380c10d3e16f42348247048206820a3c37b06ee13bc80c84ea82830de41bb863b180e0ccc508846b274a280a07ac5c30039021e0348375004e0ddc00e831d01ea05040b9816b0632021c2e48147076e225c470417381ea0c7400e806908ee01840b9871b049105ce00e831d01ea05cc0a0823f00d211dc031869908d2544c259870b032d11a61bd83750b8615da18fc2650dce12ca0b9c01d06ea0ddc0b983b4838f1a840e34173803a03d403480610f0211e20a0c069049a03d418e817302d6510c0a0417380d2160400e837506ee4ee40b942e99b2628ec6ec417387aa0c7407a83dd02e61e14034957905d203d400e83dd004e0264030831f022e11a422b431f80d201843c2831b02861c2c38b831f21690ba600e802705d2115423d86b5017a03ec385920c88f703d400e845508f30c74265431f8d76115a174c01d00d20dd41bb833501ea0c74124419780c2092207ac01d004e11542e780bf00d2007423c959701ea01fc263811905d21e1c0cb85cf0de606742758c230ba215e4280807d063e4e24718832f886e27da18fc377108a210c852882b292611ea174c479003a565c07a85cf08aa0c74034802702d602fc17482411a450c1e183806881eb009c07a801d08aa173c05f43078b9a08d20e3c37b06ea19ba07ac479003a115405d94410f161e0c18394410f061e1c3a984790d4a02ec2638069063e046400e8455063a0dd41bb84dd16da1cc436b83b3076a14b42ce806309b2012c197806907ba0ddc04b8143298a03d493d81c7117a203439e89c10b6240d20e3c7e9038e25ec5f8896e89bb098c00e806907be0f341ba83770c3a151c91c856703360edc2d28097174111e623c84c7003a115401385a301810c1e4e2830713a11306034837506ee0ecc1da80630ba112ce35a8699216912b64c089b30cc6268223dc4d71c4911e600e802708aa02f218ec01d06ea0ddc18e85b3052a0a1c8128455283a2c84260845688ef0ddc2a2445580d20d6e1ba837706690c7600e806906ea0ddc18e833580c20ed218ec6b70dc203ec6f142fb98460072177c97312e213744a74291a016026a130c2612919072614881c882830504516423f8bea1e6c0b54173898613d207dc37b06f219aa07bc6a1144900764f386ed01f603dc00e81730eea1834065417381ee05cc4ee401d938627744f7801d02e727ac67689dd06ee11dc4eb947719ed00763af816b00520074013878113da05cc17d82f508aa269405a890f017611e44eb41738ebe05ac3c089ed047e22ec43686d90052007401384ad13ae05cc0ba8455016e243a11fd43705de136426d895b08d2276207dc0fb00d208dc1208997131255e40f589b481f727b406680fb0efa279a07dc9ed019a03dc4ee84c319fe1e3c4f340f793ce03dc4b6824b00d103de07b89eb056200a400e8027047e0c744f680cd0f261dec4e189ef066a115407d837506f21a9c33e4335866a1b6406687530d0a0dec1ba82fb06b6206440b88a510da1b1c25987050b3a275c2f98fd8863b01a437687870d4205ac51289ef0eba09344e1423f81ee27ac4ef823f063a173c4f6431d856200a400e8027019a1d4c3c9877b1f1e270c4f788ab16ce0cd480189a506b602ec17d8454847f03dc4f580fb93ae11b423d8c1881ef14041bc83770f1a08fc06689ed20763ebc487828d08ca03ea034c8fd063a03dc03488e881ef17e407b406991fa0dd41bb83b3003a0ed4034941f0b7519be30485bf0aed13a61bd837709d119ae13186a50d01198e1788984869f1b8434c91de8493130c2d183a481ef23f4124816b01ee1e041a745bb9202500c47545b193820b7c4c9432f866a0cbc4e04249849216ec47285b111e517d62fa89ce8b7703dc34c85bb11e518ee1998c07283e11dc6e945bb8492239407b875f11fa1a5448345b18ece2402124c0f704921e2447e424981ee02142c082490d46289448385b10b7623ca0a0c1411419183634c8a248bf303dc2e7c37506f219aa2ddc0f706ea0de43358249849223aa2d9c6a3144916961bd83791a7e13ac35c82b50d423fca15ac37b06ee15642c94249805200740138249056a23bc47e80f70dc21adc1bd83790dda1a0434c8cd4856b03dc1248fd711da23f418e846d1201092648388fd01ee0dec1ba82490d421824620857684930c74480824906ea0ddc47b88e90b4a08e446e82b5158616cc47c42b58472237418e8901049223dc44087ed05690c7618e88e88b6305ac07b875b120223f478c82ac8493235c12488fc8b4328b41cac62b144103de48180f7072a0074612806700d6012c47e941f0b9e16ec3c6878f0b621724a178ae70d0618349ec8973140e269c4e481ab0b4217e2306c395003a3094033806b11fa16ec2e4941911d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e00e8307005207ec13781a080ff03dc00e807f09d2288203fc0cb01ee0074043807f1d55032e03f8023010a0dec1ba8377038e098427581470196344ca468f1d0b260ad439f80fa819703dc510407f803a0dd41bb83b300d203dc0b9806300fe0574043c5ad144101fe03f837500460ddc00e83b51de203dc0fd81ab1c2a021c3db882b09ad021e03d812729d901fe043819d003a01a41ba837709820ed435c8061019601fc0a08377145224644a2847502c6280493d895e8197008c1ba83770196384c0a083ff0a02008c1ba8377082a2114887827b034a3aa2065c3f9003a01a403080f70282140420a88431056032c1cb414184c60f741e68141019a05aa043c1fb01ee0074011806906ea0ddc77b8f0307f20ed403081ab1c3a021c1cb839b089a00044998456810f0dd401183771dee0fe468d8263105e211c20a85010a2a0a0422b8f0d010e42d20d5c09700d1051e0118375028e3c6a0afc375038903de00e837506ee06ac5a78579035628a407b898d033a066457789ad004602143a992a511521fac0af41ab83560074183823f00d106ae2bc81aa838f007411a8068819b008c042837506f21a8c066844a838b2c840a041c380460f7c1ba83d5185e347a0d5c4c1003903de07b85790356070c0ed85d0838703dc0fd801d00520c1c0d041ab83f600741ba802906ee50ec1db40f783f60074011808507be0f3407b81ab01ee08ac0e081fb003a008c042837506f2071c3848aef2bde159c68993e08357171430f40f7845607040fd802903564f9c07b41ab83f609bc51440f783f608ac0e0948d2bde09bc0e181ab004602143a982b1038a1fb445586c70d121a1411780f713ee02e42e784ca845f07ec011837513f6170498f8314845707ec115822f04df007418385bf04c108be00e806912f2171c11a422b845607ec00e8023010a0f7c1e68375045e187c4bc85c71a22344c57b42418046021438e837519be338c57b422f803a008c2e28084845707ec00e8023010a070c2e2859d004602141ef83cd06f60dd41bc83d515de187c350871d033608ac617855915ee1dcc7f884ad19bd08ae01180850e3a01a4117897f15ee099412384ac838716740fd801d00d20dd4130806307790696093820300f505d61fc936326fd03d62d0899a819b1c2c85a40cb845628a2043c023010a0de41ea837708c2119406e8741213d008e011802780d205cc031801c80470c2401380870482032c0d2879902ea0bec0e186c9079a0f7c07a86190a760de41bb8cf9216a1d0423083a506f6021c01380cb05f6070c3648379048206943cc8ff102ea0f341ef80f50c3214ec1ee837500460f542258bb519ea033409b41a584de05d417d8087004e032c0e186c9079a0f7c07a82410c320dd41bc83d506ee14043bb82a90866112c294801d0b6e18fc43881a5082a211442188211f2e4d441c041a586ee0692154c3090482246412089f708de0d2a137c17505f6021c01380cb03861b241e683df01ea090430c853b07ba0dec1ba837900460f541bb814504de0cbc3cc8ff106b6118419982a912fa25a4177896f05c6358c2258cf5026d0cce199832f004e2724184847312190aa6154837b010e009c06582fb03861b241bc8241065e1e647f881750a761d4c2c090b50dae0e541dc82e308e20cf4346881a88e303d40b68a068773021c0b68a12872b05b44db433386f20ddc1ad846106650d6e01380870482032c1978799028a0bec0e186c90a760f741bc83d506ee13dc14ac74108ca0a5485a432f84de0bec04380270196070c364824106ea0de41bb832f08c214a4a8c432f8666021c01380cb03861ddc1ee83d5028a113427f850102ea0bec1e683df01ea090430c8377003a16dc31f832f09c63cf47bd8f51072a4c9cad0432f848228b2137c26f065e0d2e0438027019614040ba83cd07be03d4120861906f20ddc21b833308c214a479a8f4b25c65682199c24114010cbe137843302ea0bec04380270196070c36483cd07be03d412086190a760f741bc83770f32133421b8d5d216a1d042308a0084df090400e845508de24620bac3090482021c17d80270196070c364853b00d20dd41bc83d506ee05d42308465052a037485a87410f32427c225801d08ee023404b832f0cb905d60ba8241004e273a0bac2411232070c1208a0102ea05bc2378a0d04de07344fb41c38482021c01380cb03861e5a18ecf431eea3b747ab426f928a0906034801d060e03d411fc0290771072620b8a9d269106967a882fd1e5503d617d80f50b7e007207ac2fb034a03d40e1c087004e032c00e879d1452115445a84f2834b0bec0438027019603d43cb415f92f216d451040cd804e021c1a54027804e08fc066801d02be11542684027810e009c0e486a702be070c01481a5048201a20e4c087004e057c11f80cd03921e5435b83dd079a0dd41bc83770896134c05b8581216a1d042308456839308fc066815f004e021c1ef83dd079a0dd41bc86b50d3a1de40e4844b09a604fc0998581218e42d211fc087047e28bc515802705761e3c3fa423f810e057c509837906ee09bc50293a5047d09be0af808708e2284a11fc47d1239070e1ee83cd02d702ec26985c082bf009c043837906ee293400e845502be17040b58a2f123a11d450288b508c214a40e1416b804e29340b58a29004e) (ReplayFast.packedGroup 6 0x41822adc03d1d9a3d9445088431f2e354c2ad91348b5f1c0c1f693bf221610cc2a39077253916b61fc85a586de121c96f825e8b47466424292b48b43092483188048b27503473b45858e06426a1cbc6b10d660e5a2c1c489101d15a609784558142382422a455ba6ca3a622acd47b250245f2074c5e5100d014601b802f17b236a402880e9070513d627a8d708aaf0464275c43309d5155697e8ad71ce9153651d8ad71b2115162f384f11d9a210c71e95a105de149c722453b882211a4277450382564b6227ad2ef108a42940958b4725b2360c379865710bd13ce0958b4689e300f47668805082238f2271c03d0f663b342718f6689df10446178fb507cd13ae37992d889d304ac08f8d8489c705140a493171d35138626e822d03cb43a40f244dd87624f5c1c785d30796110422485852a6d131e32784c682db07640b644db840a57c2221c1fd00f505b61f4820923c615cc21e84430c421c3c0b644d18146439a265c20527d1131e10687112661130e04c8aaa8983319483444b58e8614cc9b144b38d721ad42ea401d803a5502052c01d014912b600e8606892f007424b44a5803a46aa23ec01d12ad11ee00e8a1680b7007402d41b5803a06d223cc01d2445033e00e80ce88ef0074a384473803a494a238c01d158911be00e916a88d7007490d40af803a02ba234c01d0dc5115e00e932c88ab007445c4451803a4962217c01d1f65108e00e8632880700742784401803a3e121f3c01d07cd02ae00e80aa8057007401543dd876215b40f083dd21320e3c05c926887bf1d0c29643dd87623e7a087c213021e18821ead3e707664ff21e6c72707290f0e0ec95cd2b310ee624f949c874b04643cf4395967607ec80b437b8c9e0824018834a86f34c3403e43778412159c6a2920925a64aa21bad3cb087e44920b9c1d90412159c63694c702e646421b5c1d9041219642b391c304a607447d3435b886e0dfa1a5c5e707f22284a1188430a8e476c402433d8432398a19ac20717990cce21b90da84c341b413083ba865f5664a788854863f0ffc0d5430998aa17840ff803d07f20dbc4509333108a210c10d903d256a20ac2fe85ff1f7a135c9c6854d0aaa160c37b8422860f231432042ef8bce0bba17dc6ff0a3640a2177c64d054d0b468d3917e856b41249a742b18dde0b5a154c3c329e50a8e21793e0852b1c7c58642618ca63f44869931f20da16b411695b704c109be1058acc84cb1ae4adb42618ca6082c8e483f1027a3f44869906d088a08b42b4855b0b5a1904130849509aa1b843b8872a84c3133c2009141182e1252124c0371f2e20ac9c087a51b5109063a18b9a847f1dbcab242358caa14ca117c3f3041e196429b81db239a445a115c5e1039b07fc2fe41c78926315a0e2c5730c35070e0969126837b1c0c2ff888b2ab106de33484a483672bfc0b493e68357105c422903d14dd067610483eb0ae60e340ed90fc82e703bc02b416f813228fa0b6c1a1034e062c355868082d7007482f4169836616bc7fd415f8bd2485c621415d954a05b40b4816515a1051e35390ee828304f498f8071093203d207dd0d9096903de08e82a281eb00740509277022238240b080d101b60b4405e40cd9e4a140c79340cb807a10149248003249d021e1d6827d245902161f7912d2b9101fe00e81b7037a00aa034c3f9273d00a69b48ffb0205009e08d8023a3d2354a00ec07f003a008c04283df079a0dd41bc8377010e009c3c683b30b86186403484d908c200a461f8ef6805301a4011808500fe009c3c683df0eee0f5400e837506ee0ecc2db863f0a020dac01484511df23bc451684e11fa501a6011808500fe009c3c6801d0f22115448c8069039a273c0b7894480d301a4011808500fe009c3c6801d08aa246423789f680d3008c042807f004e1e341ef877707aa00741ba8377076616dc31f83cd010e170c30c84770a0200a477b8f151e423c0c2018529035610547868e1d108a210c094910f1056541403b40298046021403f80270f1a0f7c3bb83d5003a0dd41bb8069076616dc31f85c3010e0de478e802924f6118484f822d01ea3be47828f0f25c641a2014c07f004e008c042878d1401009e013807f003a008c04282fb0b921b24065802914022834239846b123202e44fb40cb80fe1ad4011808506f20ddc2308295098500a603f801d0052170c0d1408780fe007401180850f0a1a6404386232a2601fc00e8023010a1e0c3b784c30d6a01a41ba8377019a0cd41d2408780fe1a6418f86b5003a008c04284690e12090430a80fb095901fe00e83df079a0dd41bb807f0196021c07b86190b5a0eca07bc08700fe008c042837b06ee193432b8592810f032c043807f003a008c04280f70b8a1e7207bc07f003a008c04285c501ee007422a89171446021c0658023010a1e5c45a847513fd032e043807f01ee090406589cd0282098c13289ab05ba26e20a0c0f701960504504807f0046021438a83dd06ea0f5457b8a250d76421c51389ff09b6343a0a0c0f70196288c03f8023010a0dd42e78ca913ea2bdc35d846d13fd032e03f8023010a0dd435c8ca915ed021e03f8023010a021c3c5871b02821ae4065414180460214043877300fe1c6c3c5878900d208dc07a815f03862bda065c15f15ed021e124807f803a01fc2e5806900fe03dc04382451315)) (q (ReplayFast.packedGroup 6 0x4e62164c35125c909262a3835a80a30c14117804107f200f41248d7d28620b5497e8ecd108605146fc8e471056104424f934d089a0142124c22f0082026418284f104920b24834856d0a3a0fe44228843214a3e5c12f8fa11af6086432981db04a617840fd82050b8e35c46c1929d1cc60f448ca42c9860a50c4421882b1b520b540a2822f008213c42b6837d0132147431282c90a5a0c7455d42c987f220ac9a6844d1b52104427185a084930fe41248d7f0bce0b248f18213086613d2124c03d07f250c416a92fd1d9a210c0a2882b269a11341248dfb1c92104424f91468493179c32582c9100a092410983d708222314a288df689e300f428e83f925ee13c46b794310f663b3442181451af6534c4158411093e0e64afa8cea89e300f41fc943105aa3b34421814510564d3422693111bde386424f841100a313fc02894d289c715b41be86250ca214cc18ecaa7157217242e68535157a29b4343886511350c161178041060a35e448f831d1c8238fc32984e31c2e15b49eb83d109e1138e7cb825f1c7a354c6fa849f226a051464f8ca3061257d4703431d9c7e179c32585232b4213c44214305845e0104850803d1d9a38f420883f910863e5c4158d53226a4d346fa814504d71134a69849f09fe0146afa88c480830fe4271851d040e014467280970a76046444c83cb07a24bbc01fc1d9108621347cb87e31f42086412783550302038c8a2801b007e0104874819f1ff62b04324405189c60c7431283f904d60144977803d25ee14741fc836f108a210c95a8f97090a44d40a28305077616ba182c3ed23322efc7324051807a4bdc1fc836f25de2ac44228843108e051441092b510561ec42428051233239d2028c51d00a246646c8426b8d7e194c103851d0aaa04ac0ff90690e06076c4228843102234a47cb85471f4219cc10c826b060a09422aad0690aaa0fe41b7884510864ad47cb848520aa44d22aad43103b6194c103803d25ee147431288451096210c41088571f2e3e8410c825106aa1554ae7854d1cf6361c37d876b0e6a09222aac8470f62210c4158845104236140288e5a8a77025c44c83d10796339408c81d9040e1474329862704b230bc1aa8065228a038c2e1818080cb006c01f8065033d138e18e84e307da4b0435f83f9082e210c7cb812f1aa63a5a271c4e31e164c446eb8ce51ab2355c184813b1da9138e29d8653012e138c44c453b8ca600f4766853b18de36bc6358dd5152215341848d9e8a9b04ec197453b8a764adc319453b8ca604bc96084e387960f44645431d8aaa188c18e8a3b07f2138c75083ed007a01c47668f75082211e218ec6230aaa147429d831d0f6628ec0a293171d4114ee31185552532179c1f9803d00e200cc2a68ecd2622473c3278ba91e2615c42b0853a8c471afc8e685550c460fe497788431f2e3e8410c862783c2081c329809704a5188e01e8ecd0c46198c6ef4623a622164a2aac5551ed60fcc01e8ecd1ec611cc1778e971ede052429387b28b7712742f783e68aab47342ad44e38bce48cc2b991e30aae0c42117c22f09c616ec2aa851d0c763944311856d1b020ec41c7843307f2212470787030a0516ee2aa8197007a4bdc28e8e1f1bfa50c43d98ecd108a051472590a5093e57d42dd8e0e89c7138c313460d8c1a21ec94e4627807a189c28e92f70c76147401e866b1d461ecc766814521263dda313cc551ed9138e35f84e30a3a189c31dcbf9275d189e271943110863e5c7d08219007a4bdc2d981e1040e025c672825300de16fc8e045b3807a16cc6db8e7905aa3b340a293171e2d16ce28e803d0f663b340a293111b2a4c5c6f044e398aa148c271432f83b60cba117c22f0c4e16cc71f81971ca1189e72a81971c8116ce1178ba10aaa065c01e851d28621ecc7668a3b108605147258dfd1056534c24f938d2bea113446282092a2e13fa2aacc551c8508be11783ed0b661afc2aa8a3b28d23a8201bcde71d4a00dc5588ecd028a4c5c7bd45b3845e1afc7b58555a3d64a641dd422f8aaa1974117831d0cde3b7431d422f845e16cc1fc836f2862210c7cb882b007a28ec5588ecd1f42135c74f81450c4e4a148cc465d8aaa19741178edd1ec5197676e8f648aab155432e86690cde198c51d83351d4119be94c854c8cd728ec0978ea28cd308bc0cb85b28cc714743d98145262e0ba232ec5550cba3dac94c8dd68cbb08bc62a8f70845f4a64117455589b2012c01b865d2622164c11785548cbb19749888f0a8cbb012c11793111e19188e3118e508caf00bc9e9463ba6223c4a319d3111ce1188e65c851d07f20dbca1888451086211c852882b0f624d346d480eb089e014c4248e0f256a1c0c095929d03fe122c6948439164d18363818add0b09181e14f829b02b242222fcd54d1bdd17d675b8dfc8bcb505497445d58fa61fc406345cf9bf2194c17e90691bee210c2088f97105620147d084d707c208642bc9363222219022e5c3c721ed171e37d942725dd17168508e3d108610447cb882b1aa644d49c68df5028a113424f84b5896a13fa2e1d0a7297116be2f081ff0b5d16f62de83cf27fd1706381851d25de2114852903d22ed16f609780a12552295a2dac0970b6916ee21b929c8b6b082c09a80828b2728ec55881450b2516ce01e851d0f663b3451d81451ef64c5c75245b181ea) (q (ReplayFast.packedGroup 6 0x4ad43b486db0b6620e2228c49307d2114232ec0410b86124c2e283e907220d6c0198015196e395c84b88431f2e20ac6a9938d1bf61134228c07308a2423c9e645c5807a010400a85c50ca329fc766814502923adc6fb463b9d9a39222e2c59d06b6010400a83930b86167c53f93cb028a052435985c509523adc6f78c810611171600a835b0082170c2cf803d00d215e453f8145266608649e5844d0b8e1d243a388a1108a40f40a482051d6e04fc13d8def05b217842a893d10655167e02080151cae149c3d9855b828a0524a8144f9a7ce04fc13d953284571544115449783fe4d3a1bac445092e29821adc041002a0fbc1ad8ba1239d0d6e2ce803d00820fbc019801507263b343279161239e2ea42b885610e1e036c656849506ea4f8206dc4710766278a00ec5e707de01cc24c81331d6e02841f38e0902c2036c06894a129ae007423792a92911010600a83f90726010401e835b09f23b349928e4b1c86395451d8ab11bfa051424f95f50a8b06ac70744f986b600f41c98041002a156c1ad803d0726010400a83f914764bbc5588ecd264a37f44228843028a392c24f8821105608249c6844d29a657d446284ff09f20f64299865b169a476c1248e1e86b700f400a8ecd0b8a0e4c020803d002a0d6c76683f906de28ec9778ab1108a210c0a28f9710563e849c684d7043211342a28e491bee06ac95a80a11b42121409881108a8b15e41fc92ef1096215c422903d214a051428e801506de0c742e387350a8a06ac95a859f029a1214afa8dfe8a8b37ec72b849f2bea562c09b435b86b600f400a864f0a890d6e2f3803d002a0fe49778ecd108a210c410864f0412201420891db0a8e0d6c8b08e188c675664a4d82cf24e5189e2f693190715188e2f3864d0c7d156e9928e428a9f1c042a785fa8aa7084c2ad443b8aa610ec1bf460d8e8e3b7a092c48d024917a621e91e280a317ac02845cb8bd254fa2cfc6fb0ed21dac2cf81650b9617ea198c07f0661173e36286c11f5903a624580e88b9b05142fa45c98a42506a2e3c41109fe0f8432445c3903a071c0a2844d203a44d2183c5792bea0c1c08b44b590564e342268f97226a051420884b48b671be440a45af87f20dbc45082010bc221144219053100e40f43f88c83105600140008fed0bfa4d3c1cd83990db6153c2a4825d0d623bba2d0d1bf1b41164e09492d88ab719349e345598bce3324a59814c84d70fbc6cc826b1b6d134e077806c89a312940b0438da69638f217dc5e714b10bae2a3838e84d71c9c5914141878e09aa09ec4870a0a4fcc9b8403f9d6e04f424c8e0924f20fc40388141177e11e443c803e802b585c00a42718baa1f12063c149058e0474063403f89da134a00ac27105d60fe41b78393002a00fc4508a7f108a05140a485e1256a12148cc8e7107da518c5df80971cc20e340ff8547219100fe01f80150ab500fe17d801504e20bac1c983f3042e48cc94c812f2af63ab47388d530f8a1f1c7cb87d3105e210c52090971e1e3c4417794a71e11005601e827105d60e4c17d9325002a025c1038ce528c622645e6811911420f2c1e8851d147600fc73c44b787da01c48678559086617b425b848507cd00de51d8e76802b00f417d93250b4209c4175807107f20e4c10380330a3a4bbc7668a3b108a210c852903d10564e34226859307da0e348308bbf025e00dc30680151b42330c73493bf045e49ca01bc3ed00e200dc74f8cd9045e45cc24d84d08b270fe4977884b10ae211481e803d156205144218a3b1d9a147499285b30b2616bc5df92c1025e16ee0d58e5a8b5f20ac26b85791f2e3e8410c83cb079e0f4440291990c92195439a8e7b0bc21becad787688b5b429481e860c8b4300f413882eb07f20e4c1f982fb264a4a64919812f25de3b3451d88430aaa55ec2d945558bce193c8b08805082239ca138c27106fa0bac1c9841f812e081c67283b300dd0bee03a8393008109c61be82eb00ea0fe41b78393076e01042aa82fb1fde22842a8921f18de31ac4228843000240f4410882b00d20dfc1cc857d0866107c2f092b51f7a17ec36d81ff0d1e19846cf87070f5204ec13d875308da09c40628fc317c90bee2aa80750726010417d94af1bb1155603a839300820bec1fc92ef108a208427a85548a6b40f429a455580ea0e4c02083f925de3b3c331803d1d9a377a29dd55f25b514d62f09043256913d62a8835a8483104412042fb842e0fcc1c9807100ea0fe401e804115ae3b3499282fb041e13d49568e9a89eb193c99891d10a8e1a841828dd51d2a0524815430585de08bc39642fb807a4c9476683f306fa01c41fc92ef14763b3c2d98d851b1e13a42f3841105de0f9c6cb848505f50bae03a83930b3a0102135c515086e54e2117c4110b75014624e83e6808308bc020830500a209ac17591611c9e178401e92f70b5a37e4723849f082241a44218f97105613069b18fa109ae14cc10c8579063b19547c542eb8ada4f5c1e583d10ca61302135c051060a14741178041063a50c4421882b05d610443d98a3b271a05141358df889e3084ca2f431da0d2194c4218f97226a05147d0821907f220ac8c390b70066135c2bc86410b9e0c742b584e38d6e0284ac888c51fe2526c21395f4863b1adc0f085d30ba2572c462831904a2095c02c806100e60284ac8801d0d3a) (ReplayFast.packedGroup 6 0x4ef403d811906f23e8a183c0410046023425783070252049c08d8ead2bce396a257c0bf0cf20104011808d03b20054102959904f64f9c2ae856b27ca009418381190252046c42a95b516ca03bc2578a750b26331c8508c891089164e389868105420b3419544af823216ac68584af059619c2233d45903490f560a287c52269042e02083f9115e3e84002919e817f010400a83d5060e119c08581190252049c54d8ed500e60284869844520da02fc061805d08dd042e0118041060e04a408544a987d21114ae44467860e0f5433c81d900820054acc84510ac604a425484671ab618ea254c041060e0e4c0ec8119040a56d49f383d52b3209eca99838927fa15d457393e5004622840148845049a40f4ab9832c813b02740d24451888a106a1eac041004607642f9801507260c1c08c83c3024e12a21e1c2052ba90e6e7ec953286f34284050916710890dae1009412860f008c8508845221e44cc02041e5a0a206920aec46f0185042e4508845221e01042d7859f2271008e0208033021607640ae80230b4212d2011c15d03b201040119073032f15b40f2402380460c1c085804107f2065c850808b028a052475b8ea0832f042c01181971ed50576020810b00f20764019815d085e0f0a0aec15d0216010403c839a82bb042c02080791e1a065c011410b8066042c0ae924b23e2008c020836b024e4c3403e8eb086d700cc085815d249647c40118041060e01f42d9415da49647c410481d900820e4c1e6872704f604fc32e83d5065a0ecc689824d172d042e10481d9004618940198041002a0e4c1bc859d241e159c32c8c6d1a8a05c41b5807d287648240e88cbf25a60a040c5859b0ba61744030959728860944114834d068e5644a6285230216057457a437983b2008c0208379215615cc8f183eb04f60a04219844108a2049c094930d1da91146019804107f20c1c0348ed519e211421bcc02306f2164a2d9c02300820c1c75883972145164e98681971e150de61bc804088a3489428a85b308a113e64598040860f0104992932900024b82011c0330082008c03c830709f2164c2d0c1d9088a106c09381368b270764019842f824e04dc102842f03164f9a27cc07903b200cc1e184b5825246f46778d5f0c650f0e0948f0c860f00cc011804107f20c1c1e18f712142022c0a281491d6e3a921e1c03300460c1c02080cb1d4a147401e83f91d9a10545588f7b108a051424f910f2bea3d6403d43078066008c0ec8041002a0fe418383c307d2111420d81372b924284422808b221e0524587807a8837081427c43c38066008c0208079060e0e6e1fc88b7062705140a48eb71ced0c1e1838033004601041fc8313073601a409b439b8066008c6af81d900820fe4acc85630c763a6425190a086270c1c019802300820fe499192ef00022114421910f105601ec1cd83990af2113476680cb062607f409b43138066008c0ec95990aea158c1898e9f1aca18ea189cf97226a05147d082190b8e0c4c25a43078066008c0208079007a005478680cb1cee14749c48ecd1562211478a8145221e127cafa831500f5008e01191f1060e076401191612156010413d85a6860f008c8f881d9004642ac907942f22c20e4c1048ae923c61aac219857307d601041fc8441017610b47b68d6d15b6164a011c0410726008c08c83070786049c08d841b1a3e197475a441b80820f341ca8a831cd10f0e011830700820f0c0948f0e878701042d383c300810c1e10480410bce193c18383ef27ea473c2a3841b024e046c9368e5a860f193c08c81d90082049c183817106ee444a183c03d0726193c2f38041060e01f476685a10aab08245b281d92b3209ec2b893e507661b4c014402380820e4c0118555174e347c32e85cf1d691976925820903b21c9c13d813f07aa0cb4126865e8ca307f47694555804601045d38f0f007a0fe483488450116443c0a28ecd019601ec78b8e79093e57d406dc1fd1d69008e10480410bce193c2aa924b27ea2e9c01e83931d9a106c06d8e731b4207f4011455580822e9c183c03d0c9e179c76683071e12104417788050dca3c42183c041019600f432785e720d23b345588843028a3e5c4158555100a3e8426b80a107ae0864183463b859e4c64a4d45cf80820fe403445c5825a110a087d1e30892110491283eb0ae6043a2d9c6f32305169e09481271db1167e000955a88a318840fd9580885f346c08d81751ced106e2f383ef085e00721cbc1fd23cd01a60fe9580808331540348041002a148c3d98145029217d21b9c5a706e6173a1adc3ef22590c26223927c80d3010400a839300d20c241cb835b05fa391a1cbc04106120e4c1ad8069002a32bc0208309072200cc1fc85c31ca6106c4218f971056354c9c68df9089a11421add0e125b90c261cb806906b6010400a803d0c763b347238cab194e38641fc8417061221146d08821089d0e5e1ad80410b86167c034801507f2105c422884310423e5c41591351aa60e5c0a28eb71bde37e4640844f061237b22bec227044a0564441958d24f1113e09f832e82eb29d4a4d82cf29fd01a60208015007a194402085c5072200f42538033002a0fe41b784d90926170c208865d114229fc99993cb02ea01a4422884b028a052410c844d0d6614042bc857d10ae42242e3873508a232046ff86c3089e)))) (q (q (ReplayFast.packedGroup 6 0x193c1078c2f0aa916be01a8ecc8b4314b484e40f98c9a03e22cfc8c528660b4a2aac25b0a3d149e1de90c08a3f187480794c28a3704bca2745139656422a181d499246106b637f81ad06b205149c383028a0f002404a443d89261a0422c90c1086210f41de44f9a6323692277ce350d8638ea257c3ff20d24c8c42180010dd112868d684f70cfe388205fc3eb017e39aa22bd32b27a50fe60a48df0879b4aa4a434393823a230ca90437b9db638fa177cffb0c810b460ec80652969096e2f3841104b60f9a10ec661043a2022141c4a50541061e89b80a70055013e2349006803b186c96992e68007007410791cd263e000a00ec01522c2007410483930bce013c0018e3507660fbc6648e3b0d860bbc22b82d0809f005400e82090c9e179c2b38537279e31b40ed951707de3b7c370827b05fa0d3c8038e332aca398a00ec64f0bce0074a59800303b608249e78c6d062e09442b395171a8e4834ab28ede803b005404d820922c2179c00e804f00060fbc22b91cf175211cc2a38fe721c648e41418982809f007400a809b22c2193c2f3853707de221477e85c501961edc7378f970799007600a809b22c2179c0c3804f003a000a027c0150a6e0fbc1bd85c50f6e1eec7cb8823009d061e00a818721c61f1488787d3268e39bca538efe86f73bf47a381fd1669013e01e801506f6461402743cda26a3e840a28219072b104424f92e5118a51421bdd1a11e8d0c1628994ca8583131416042efa40227a2027d1a11dfd008e11784ee8007005400182ef1b920c140168f4922c2082477e8c450232008c7448121009e026a011c01500063d241778dc9060a458477e8c45023200b40118f9a860b000c00a8e3100e20fcc10b820f013647445918ad70d420c1474481871e8e1f143e994a685df0054001803d253238c43278f490bce458477e82ef0f6e3e5c40291a108223d1a177c01507264e0c9a381fd0232155404d4003a2c2000a168c2fd1c65000e1c9800305a20edc1774023841a1e7c011881e85df01d432784c285a3000c00a837900060b4400a80cb1cde193c01e85e705de026c2e287b71f2e20148d084111dfd0bbe327839302621552168c64f0bce0054168809b025a4d1c91c87b70a8e20141e591ce85a3193c2f382d11f2e201489a83d708220514afa818685a31edc9aa4003802a000c7808e3500e20fcc10b929905dd000e01e8405002a000c70a821724662b5c08c8e6f02920a0c16840038726000c1db864f098601c41f9821705df083c9198ad723a22c8c08c85470de61a841828015030e1f14852882121aa0e0c0178dca830f00f400a91a11aa63a2a001c0152532193c20285e706de0dec42c82090006026c09583950f8a1f1c3e4882f10d6135c2bc82ef1c66121c28481510a0e061c2738e3b07961cd431142ef8bce0dec45f801508220bbc76f8e3b0e6a147cac54395807a005489a91a11aa605147198df30822534c4628ede86f700f400a8f97100a46842088e328007005494c8e15007a10141c981d90aaa566409885471be6354c92487c500064afa1bcc07d1e0106ce2a081b2809f013c3da88290f3d0dae109827b276d06de03981430cf505ae039816a82471dc499740f988d206dc39640bf80e612841f34041852e3fec7be40158082583405f801507264b741b783f900820054091836b108a443c07c436b86d600549948378824701041bd90a3006602fc00a83f906de0e4c95187c7105e048a1bdc37b06d600541bc437b808200cc05f801507f20dbc1c98845108620ac091c4d70af20dec0918dd886f747ac2b991e307d608241dd84410892076c9844379a0d2376a07cc20101f201ec08c925507c50dae450836b008200541fc836f108a210c7cb9135028a443c10080f9256a01ec242811922c60f8a1b5c0bf22c200f400a83f906d637641bc84151d9a149c6ef85c31bd10de605f9161002a0dac6ec88431f2e44d40a28eb71aa6364a1b5c0bf22c2005402083f906de4244091c105024601cc6c9410b80e6042a1a5d3731bbd0c1e574857f07762aa20f6c391098a15cc89e85e90412076c32c954f236d048e8878c79020a364c08585c5026d042e05084c5040a09ec31d95770ac64cda082c7d3221e048c08240bf83da0054183810b1b6a02fc6cc836b114109ae10281db0ca6026412940bf860e00540858db50bc201041008205017e0fe44508845207a0d2c13d85fd0316552a085c307017e0054020839307de09ac6cc83791b6e4c346d985370bb6087c0fe810a86f308241f785e70c9e14dc0fe83b7177509ae10482db2b8e09ac9868db286d70c1c05f801500822114421910f1f2e42b489a954d1b0d0d2e62d8c59190605d46c34307808201e40208ba7023202fc00a83cd072a01f498683071b4e048454183e2860f0dec02040bf817e07b66398040817f00f400a8041017e36bc018807900fa08249928ddb0c9e0d2a05fc01509f202fc6da804102520daa05fc01509f2010409480bf1b6e4c348518db3221e562403d40bf802a13e41fc85e70c9e02fc20a93710a3636c41778db8817f005427c804102522114421910f1f2e201403d8fa1082207b4a2b8db0804720ac26b85791f2e44d40a28fa10432179c32788050c820f5c8ed94730d6e1b840548110802b010400a83f906de008c0ec80bf060e4384424819703f6) (ReplayFast.packedGroup 6 0xe8c0108063033d0b9e173809a87bf1e741ef87968607103c02182f100e6582418140e188ba0382058c0b129dd030e05180c3077a109c47384ac860701cc18144038086103c31a84030751112e0a68ac9158e1d8c551404f8c22183c02781a688530aac2f443518f321e743a290ca869b2314a198fe085eb026c0a6852116523acc61e875917fd0bc635d94b685cb0bc4172939285e32a241788a9285e7148c55d42c985e20b7c5ed414795161b4417182f51511050e3ce873f23dd027e021809e81b3103c06887490c6503461a8834d0c89027e04f80d901de5284070401d881e179c3278c2f05820824674825501a2050c03980a12302051c05d80b5050209dca4c924d08de186c00e866b290a482c3408709112e14bc44a414781a2050c03980a12302046412a82f30136103c2f3864f185e0b04104916119d20b242a385710cc652640cf84ad028e19ec7e384330b3e5644337814506f2385477e85c50a321ef485394ce86f348e41bf8e31104a1464854414781a20824160840f0bce193c61781430142095403982c90cc6067c00d8ce90ae25264256918122c202642f8825904a6051c3f082b9274e292c573852d09c61e520a3c2090c9e0b0420785e7185e03440a180a104aa01cc164866322c2067c00d8ce9028e45847e342c981a2050c03980a12302095432782c104124584a6381a70b9e007212ac40f04a905be04c82588223526408840d1881e0954179809b081e179c3278c2f058208248b08ce9004a03440b785c704ee438c7f0924d08de50b4495892505be24bc1858773207206360dd847282df0824160840f0bce193c6178025017a05bc5b293e524ad05be10482c1081e179c3278c2f004a030c068857105e6026c8b08fc70896167c21490e302dd034610482c1081e179c3278c2f004a0bcc04d9161239e41f4a6383d321c6493425091810056056c0ac80d1059214ec11e94a115c6063434183791c69051e0a383948d1b5304070468b8042067a344cc3b186e1d745fe4687828a56b2342c64f044e4b943a290048d072c1c5ae8b628cfb2cb458a82df166d18ce207863f073a13fa2e7c2c903b20ef2179c2f3081e09547f081431f46179c3278c2f058208248b085cf004a19f43418633008607645b28327094211ccaf4802122a91a0e10482c1081e179c3278c2f04aa00948188b09249a0a7422f823d01a25284164884108de2b8c4a3893b08ea242233ec15b0cf9009600c8025013e03240cf8277054257a48aa467d858218cc5b284a10a4614b449f46338582026446684a10cc609dc88f82588b9f103c12a82f30286179c3278c2f058208248b091cf298e186c1e985cf23021284150814502b603444208fc723760bec10c95ac8a2f145c3e69376888742343e084428b9f027c77444a1a30211ca12ac20904aa19a40ec809888e70a8492680d9074636741de4395877a0e8a179c5cf072a01cc20785e70c9e30bc16080a1230219ac31982c1081e179c3278c2f00e6173c1ca80a1230219ac3318ce922c2082424f867d023211cc30985710a8e067c00d85f10cf63f1ca608433016e167c0339591028a05541798355046e220c52d86830d0a1a1c2918e1709421f8c28b468786fe2094853868724523912343c51d02f91a161ff88b68d071a0c91c8ead0cff41a41ff808a85e7094410c867f01a719bc06982f317c20b945f6467f8cfe1a0e7038aad1c0119fe91c84af1d5917c605082c10132096412985f1274e03041de94c1218117c624f840f0e86220c5b081550be119f605085c717723f1c061466b81420824a63866a872b193c1138157072919ae6b4801c8cc7075c92684008cc319843318be905e23002331c2ff05f22f7a330cba5178a0bd45d8416f841202640b7825514860bfc1728a5710f229122e7c5cf081e179c3278c2f0582082467486610a5a198c33585c68cc7103c10481d90cd2010c0b58073014246042f3864f185e0b04331867a8cd3193c11386688cc745840ec8ce90582103c2f3864f185e08240d3857129320f0408c8073095a151c05086628cf71f849f190b08cc7148c61784331f8e167cac881450cde198c1fd8415109a1f8c0be46638cc605f2337c35517ba034a331c7dd0fc6208428b837f1e110f0605083c10185198603980a12302173c20785e70c9e30bc160820922c2026412a8663081e082404c825522c21982331c277249a11bc00e83bd059119861de865d94f22a3417f82e5155e21e454a45cfa2c2173c3308da10a220b0432e81190a5a198c335c0730142460402182c10412193c20785e704ee02d405d846f285e481c44a839d1efa521400e4663808605ac03980a1230207641fd840f0bce193c617820922c2069c2a38415108a208433184330fc24f8c07895e9054219a6972834504a1198e98e837f1d5919866b88d991dc6367a32ec073014246046d0840f0bce193c617820919d2171c06180bd08663f9432e8d71251a367a32ec40f008607645b280ef074601846d145cf809602648b085ce8c67569423742558c9e089c972834504a90b2620785e70c9e30bc2f48227059117a6a42924d2181173e6d0852d077a144455345c7814201cc140827729323824954924d08de186a2d9c2c100e20fcc918840f08e2179c327820f164630bc66491fb0b1e44122aac3f30bce01c420883e7045e)) (q (ReplayFast.packedGroup 6 0x3aa400fc0310f45007600e801f0042098c6364021881e16245a586e10c96179c7be8c2f0ace33a4010823d0e8607542e8920d0d3249a453b86808043192c20785e70b123df45a58c2f0ace437c674932f024629543b995650286077c0ea845d16a5007e6a2801d805619e400e802108e200ac012840f0e1e1c8400f849300860bc46748681087e48fa012c01d07de2ea2010c40f0056010c178801d17820fbc67485e70c9e08240ec8c85239e2ea4012825102b615c438791fb0d02007c01095e901de0382010c02121e100ae207801d005611c400b82f1003e0fbc67491cf17520b042b8870f087900ae00e802b004b0fbc20785e70c9e082453391cf185e090c664857106d2075c012402b803a2f041f78ce9081e179c327820914ce16cc8e78ba9058230bc1a68cc904aa15c438791fb01321d3c36688e304b223642ac819b05c90096674828705661254345960a803b00ac0ec801d09e2103c015804305e20074012805f03b2027a02fc02b03b2007402f835d014d030e0a881491ce5029e00e8213004a419c01595ef0ae2017c6748303081e010c17891ed0bce193c1b084c71752056c26f831b0319017e01581d9003a084c01290670056103c7e0866919d215c418180c3042657bc207804305e2179c02f87110c1251fc9f081bb054211741d180a7008609640ad806101c1030e13980f8813f084c2f395ef0186452401093e680bf33a42b8830304f6084c0cf832500420b643779230804b15c400e860b0c260094299805f0da601ae1b283de804b179c207860b003a00ac012805f01b2090c1aa804320ea0fcc1e783d30a8e0bc48f6821305b607641b2806b046e190c97285910e8e0a849f0845f014e13dc2378431028a0554219809f0232035c0ca81a9247237fc51d8e448353388433f8f1081af076430583f30a8e012c06b81a883d707ac5f941a9972a2f9c5ea81a904d9036602190750c160fcc1e78213042901ae207804305e201ac03380d92906117c9dd4215881e010c17881d904a20954af4845f2ade08f202fc01d0056010c83a8613081e0bc48f6821305160a24a05827306c2017a0cac3791e0d035e29083791a31017e192832d0cf604c4ab0402580be179c207860b01ae090c015804320ea15c417891ed003a084c0ec827b004a4f9c9f282a10cf603bc34694d702b5017e30580d70ae200ac8f6801d0426502c13982bb06c60ae4297850d0fc2530402f40d78056076400e802b01ae182c021907507e60f4c20782f10426096412882552bd2065406a80cf00c20c3a0cac213008641d4309840f05e247b413d94eb29ae0094ab080c081af14b4015801d0c26084c139832505120a2c146804320ea182c20782f101ae00ac00e827303ba3f0407cc0f10585035e3cc83510dd6535c16c40c389362e3a054c8971f9a069a022c273032a0a0a015c02b003a33a420785e70c9e45841608c2f008a131c8e793e10ae2116401180170729011601582c10152011400e80c30aa614ca061c3d300560b040548045003a030c1b285328187095420785e70c9e30bc1608213004a03e2054c40f0bce193c617807107e648c41178b91239d011600e802b081e179c3278c2f058245846748045098e473c9f0857108b2008c00b8526808b007401582c104aa103c2f3864f185e45841098ce9008a186ca4587230e22493434084590a4d011600e802b058209541e9840f0bce193c617821319d215c406183610132011406b87470d0202a422c866316a618f412940d7985e06ec6b480ac808b193c00e9161077a0112061c2c104aa0f3c1e9840f0bce193c617821302de03e40c780c901ae11ec27b402b842a0074109802b20ce33a420785e70c9e458426391cf17520b0461784df0ae20c6c18b86810c8a08dc0614215803a085c20785e70c9e30bc160802b239e007426393e10146103c2f3864f185e0b048b0821304aa05bc07c80c9002e117429340f9881e179c3278c2f0582084c12a866302dd018e44b902f034d017e6168c3708ea2baa027c44d10dd00ae327801d04f60fac1098ce9081e179c617802b0e461c4430984f129924cdc3408527084a2bb41b5402b87d60ef400e82130c360f3c1f5802b008b0aac2b8840f0bce30bc1f583f307a6084c12a82c1004a198c9f3801b074605bc1b084290542035434688408057103c09895f51c120ef4a5183a1163210a200ecce9081e179c00e807107e63f5410a9231008a010c59282f10056096c24d822f0a3e4f84340831105021a8c027805f276d00ae00e80451faa2c9402183f300e248c410a9233081e146c158815b01f200ac998937b08062d54126852f084e018c058850d05ea11bc3304427881e010c17893ed05563b1c31b835324ae11ca015c40f00860bc4918846900564f840ca84270856018486040f9842a0fcc03885e7062203e430e42c985922fea022c4ad0ae200741f9807119d2103c2f3864f17520b0461784690d02403c051804504ee11bc342924c808b01c42b883f3081e2ea423482c119d2179c3278c2f0d0248c42158573072a103c2f3864f185e08547ea801b008a067c06482330e8a4b92256c01d05bb0fcc8e742a3975e2e8c16e8baa8057103c02182f12c1200ac15192308943148c04d4473881e010c178806d2182063c23d81d2884f010c2b885730146030421394c1095a) (q (ReplayFast.packedGroup 6 0x1c7438d864d0bce458400f807100924a642aa8547076e06ec014807f055a0082014d161003a007c94c83b71faa000c3fc802500461c6c38e85550bce19340248071031e05a411991e504ca1904064834f02460102010c003003a007c94c91610ff20094011871b0e3a15542f3864d0092151c0dd83b7246601c4104870904a201fc5cb82270f061dbc9f088791736304c1eb84a100ae02ec15b80a3086257a406f846e803f0824001801d0ff20094011864d0bce007c3b9802123b618fc972854104620682010c023003e000c00e87f9004a1dcc15691610e1219342f3854704822e6c0c383db020603840118003003a1fe401287730bce19345cd83db06ce0d7c38493e101ae44dc0668640803f008c32685e70412007c8ed91cf07a64584001801d00520bec3a1863f0a8250ec1db802b00d60082014c0230c9a082400f91db22c2000c00e87f9004a1c7438d86f300520764a1d85410c460d3c258809f1d7d00a6011864d0bce082400f91db185e000c00e87f9004a473c1e99161076e00ac010802903722aac2a082330c8a1d1409180c90083033c23d8ad88053179c001801d0ff20094011871d0c9a1c242cf82090e361e0c3b792e5046629e454a8a9f154e0b7c6d0809b0a0a3aea010d20921d20cc4086401f8046193400e85e70482000c00e87f9004a151c104916100461c2438e871b0c9a1bcc02081d904a2089c1128879003e00849f0809f076606dc01480f900ad027e7948f3b1dea38a479984870062141409691c48083000c00e87f9004a151c104916100461c7438d864d076e01040cd816923ca026404f40418412008c326816e8047000c00e87f9004a010415680a700e20fcc7ea9233063609348b09299239e091c1db854701b2008c1b481bb051600a2053d161014d040e3fc83b7005601fe5cb802902064f84051807e8047179c2b085710c12184c01140a7814e10440208003003a1fe401285e70c9e08241218c2f031a076406b830b0c8615040cf418d8c9e029c001801d0ff2009402082ad076e00ac0c69369048e2aaa0c6c5e70ac215c430989e30045029e0208003003a1fe401285e70c9e082405381d9031a476c0d38243061506360ec82090c9e0104001801d0ff200942a380d9265e0c2c0cf85410c82038406b418782d208c432040a7803a193c0534041830e010416e4187a2c201040c38041000600743278209031a0764a1d81a70a82225c258802a831b00741db82090c9e010400187f9004a00ac0c68ff703724064333867503661cb20c6c1a7112e4da20c3c3ef239d01261f995148083000c00e87f9004a179c2b085730ae218243098041004601240ec83b713c50126001801d0ff2009430a86090ac215c402081a90ae6094411283b303310106001801d0ff2009430486150ae601040ec8251044a0ecc02440e19a06349c6968c9900624f4a024c60903b24a642b981988083000c00e87f9004a18242b983b7032a063438781cf0bce038414c829b008201249f083db030d06562b9801d076e000c3fc80250c1218542a385e704a2089c112932f17360f5c0ca8879037600a444b901529de015c58c81171b42366c04d90651cb906ee7948dc11e76195c77a4195800600743fc80250c12299c0c6c52f0a1a304a070c01d02d21824997864100d708cc555405785920a8a012c01d0bce009420880570c9a1d0c5cd819480af2ea40ca83d3004a007402b87490d6e06343a393e100d6038430586170ac20fac20885e701ae190c2a08b83033e11f41d99206831b2ea40dd83f3003a0eec0708fcf004a104400191eb0c9e00ac0c693688377007430583f3077647ac053418d8bce082411881cf2426186a070c025082200742f380e10c9a1d0c3cc8797173606ec31f8529285e4db430c859707a6199c0af8ae715ca4e62070c64f01c102ce059939681c3063400e85730766193c07041a98bce01c41f9802283333f04014802a830f028c20040e1804a10442f38c2f030e00742b085710332063c15f819b02d22e6c02093310c861d1c1e980c9046612940d484e301c106a646280d30895061e0c381958c9e0636104861a830f193c1048fc126620fcc8f5801d000600ac12882250051050e0c4867a81b30a5c1a2834105dd0096104802480d707740c7818703a50096012864d0bce51cc617861b003a4dec02b873f27c201041e980d900d60d9c06b91370c860336051833080d70074012864d0c364dec02b806b118a179ca398c2f01b21cfc9f0804107e60f4c2a38b4d1992000c01080d3014609dc06640f9856e028c066d13708dd01ae012864d0bce186c00e937b00ae2d34664800300d61ddc1d98c130a460332070c2d929d50366012864d0bce00749bd83f3169a029e1db84c280bf3ce47178ee31df5015e2f383cb0c162e6a00fcc991a06349c695801f1a59009600e80030bce193c8b08209175251cc30d83f307de30bc2a385610ae22e6c7fc80a703b214bc286802500be035c32185410b2e2e0c0cf829d0766015c90340d78412458400e823705a1017e5988f2f1e7238bc77d801f1e81009644b86cf004a017a053c2090c9e51cc00e85e70c362e6c020874f0cee2ea41f79161076e14ac7e08fc70a1a11846048c1508da303a04fc65d0041017e1928020805738a403e8ef4804b225c36780d28043026c7018ebb1b42) (ReplayFast.packedGroup 6 0x7ec102853304c640449e0814c832316242b681db0ba500de01b8584822b1bfc1ac823e808f4bf4160804725660454752820f289e428407588470f62014c8f1857323a9045600a851d07da01c4253800319b23a0c207826f0322428493288451d3e429411784b70ac613e48b941118caa132a080c5ad1089011e959851d008e1c0c0ff81bc808f178400a804704de3972023c03507fe0fb49608119040e147403884a720d2309c16a8ecd108e213410c81450f621f8c9b780eb2246001c029835525ea0704128848504de39a46d0840f0caa108c88c401b893e15a200cc1110032006c1fe85e3008e12340a4811f17a21f143e98fb100220402023c0471b6a2b5c6c340c3843e178c24f8a99022a0514162918d17a1011e10f85e30a3a0ff49d7950b147621144218d991b0e1fc47cb8045026a02445e88db100160514a80933c80370a3400cc1110582006c6db8a3b1b0e000c6da83ff003206ac6cc4019840e00546d58071026a3f1404183cf008e00640db4047800636d42f083ff25de210c02281ef1b6101162438ebc806f0b1c3ec401b8222030c02380450006006c01b40478582044400a80c3008a011c123820704f23aa409581ff076a04bc5894279826a127c94182d4848f091c13c86530b12127c208802524ee0a261e888c50c7d09e62f9824b840e127c03880a1025e458c93b8e092302055416986650cea30ac2bb94c6848f081c2f98071026a3f1404181ef00330f4420881db0ca6162485b9085185e00620f7c49f22c607bca6b401980323df431f83a900d61d1c22c95e904f21a020f7c2bd0785011e00a804725fa39b2023c3ff008e4bf42dd4047806a0ffc023906910862efc7cb91972109011e10384110be6309c10c8bbf2a1a09ec09d83c307a2092c123864506461d1c59740458512006e24f905505a9006624f80190036011c8748a99022a067c1a480448187030c0f780030b5e3c520f7cf171e4207bc91940c3818616bc15984a71b421474103812b03fe14b40978b14856704d4154cfc5079e06da061c0c305a90a2697e8e7884d707fc154411182220a241358d72855b4aac10c831c84d700d413583ff1c02000c0d58e1c837b04ac0de428985123664151c12d0ca10a6e1cb8844852f07f467e428985120a3646a91dc85130a24001831511a50a2675a812d28b2457a088c2c1051235cc01a811104d7387c10f93811f2e210ca4b4111851200547098d731922026413d820500064bf46f780730142535c098918101c60a343398653216e09ac2b58e6714960442146c3c320d207049d4428985120a2e10f84ae8513409c6db83ff000625446da42878bc246d2109c27b0426526c09882850ce2310ca4c82cb0e460caa142c27b07810a0e13d8b652bea38249f294a1054106de0db95f484fb0cfc1a194d284e7127c967426d802a3892132c20104c905d61d6804320fe56f44a1817484cb41e41e3817284c71c0c28a81bc84b700547144255802a3bca0b4c3ad1f8605a4760424187620902121cfc325a109060f0856d1da217649068a3d24d506f60de888b078e4fcc209423f8a421b0c3b69096847b1cbc167872881b31c0c1b7848d1f62200c416885901b105a60b48c1e8467005479b4231802a38b20c3c071030d089609981a8842b3b34422800d2569077e017923a80771024284848727ba00ec42c85dd1d7900ee0a8848727ba04ac42c88631f2e20fc75e87e3234200e404984e70bbe05f401d873b06761f3a0eec21f176d0656094851107f633f4822813d0bee06520ebc6b9074d05768698445026602840ae419b87f6066a086c10d1089073e08d81271cb5071605095770181070e0c1819e836706cc75b41bb893204e609c8eb7036f382496b94d68367126403981331c1213420d4d1631c1254240b0419b9fd23b320ccc0151c25065e00a8f34832b001c9af418f8e963ada0c6c66d0509061e09794990b6105d61e592f281af035c4304173825a3ee40e1416f86460b9a0b6c64301a2162a0b4c04307623f8c2dc85d727ad048e016945d20d1043e8628b1e821b002cad141038182062c0b540f9875616242078c2916fd038629682f281bf455c96e40d9824a4a2c25d40d7911a29ba067c209038903360fe8b9e80c7102c944402994e60f9a00fc6990052018a001d161003e179c00183ef0a6d03065508174815332140b640499a120122053cfc10151027e0f0819680ff2dcc087406b881a08f202fc65523c9015e2b085ca809304fc32f4041852e14fa015c3891dad00960398478804714541df401d875a09f2001c023003e159c1048d4518da545c18b86850616007c2b3864b03b632fc1048d452a2e000c00e87f90ee61e1497285d9046e05cc1da4023a2c2007c012924b003e00940f085670c9608246a28251005608fc00f90b7000600743fc85670c9600940f08cbf1a8a0824ac3802b0e121a0438e90e903a2545c33482510432470c90491cd0b3a2d2c02085d90f360184280852d00460124a63866b2bd243e4420845b086636740a284430a2e3892024ce0300fa3aa2020c6cb0b6e134caf4402b80060074012801f0ace0784104864b04a235148e6859d005214ccab280230a461a2402f4029a41a3ebc0ef81a6804b007c8e6864b0412076c0b740239c4601f4778402188de030200fc003003a1fe401280230e12))))) (q (q (q (ReplayFast.packedGroup 6 0x210c009800d00220dc481e87d30f4e3e5c41f8095020e56e427384e50446088436e862b08a60dca0afcd7907fe057c0018dd903e20284644936083e335e41ff91a31b19057e0af8dd91bb635e48508c71043e312c03f94ac82bf376c3788d7880c700640f8806302be095416082c9000600541308f3485930b0413083ff07da00541378ebb082e211496087d30fe204bc07b8e7e82bf00640f8806302be585c1ff939b10863e5c861928928d6051473893171e110b0e66d809082bf0b04958815e85630ac4aa2914882bf0fb4038826f02be4b0408c895519a249940708e94852f04740a492f119a61f12031c1f10032018c14b8255ac2e095214bd2dd052d0ade869931f0a8e07ec6b3406383e2006403182b6857f05249309288856f585c15b42bb817642aa031d2b105760ffc291841310863e5c1f692c1025e51ac7b3946b00c63a5215dc40d0bca10341f6802523e6255474d40e1845e03820f8cc7303e2006415d8e1707fe42844218f9721864a242fc42bb85764b7416082bb057e0ffc20b88431f2e430c0a28eb702a24a246fb42bf837a41b41f4840f09260ffc61384170432210c7cb90c3028a42241c8801b218a1d1c9ad84fe857700d41ff80031c82105c4218f97011e051442287f1194a4dbc7669289000a38f46fa810b29a6381c15cc2c5092d0ade8f98f0e856700547154297802a47cc79b41f1803231cc01a83ff03e247cc20b88431f2e023c0a292890be90a361f4844521a6501426a427980a6070422841d78d76075a0f8d1f31c85078e310948905e24892096c5111ec9043e285906e806f047c24681ff006d04068b987d481c306f400d404783c6107200dd14322e61124087931880330064023801b01c2040400a812d0006370c62f8c5d07da2b4c6cd81911b7e06ae24f84110ad1064609581910075040600a8101025b28ec6c4410181c2005428e8ad3297637146cd812d1b8604049d7412d835651ba07dcf9701f5038609680151aea14541ff80e11b1104b600a851d025a07c41ff80031b861064134cc871089098e00a8dc4825b07c404c80151b8a067409641f1802a35d20c3c21f080d04b63788dc28037011c00d8018820b443c3e9950f2625038613c81050831006e160801b01c209bc1ff8515025a000c134812d02bf103c1f6812f244238342b4808908920f8424f8245045a30bc321858f030d033e8f184eb019d04b61ff812d02be369c5698a3b1b29057e28e8262825b379c51d8ad71b29038600d812d01c2057c4ae828d03e1057e0968c4f1476057a146cc7902150a2e100910f19060f8c03d4105908a001c082415f821635ba096c0e1025a35c44ae8136825b0a8c18f8d7e81c3000c63f807f000614746d383ff025a360200dc0e104de03841fe82c102be006c28a826983e2091c131c1010831091e51d8d8483e328ec6c9401b81c20b040af81f1081a0fb400d41f1a56614741fe8419108a210c85284e90a3a52f425384b905d21c0c7ed8ecd1b41057e253815f15ae091c51d8c5282bf48cc08c820f07fa129c56b94bd051a4c84296828b0a3a0fb41fe8419141609a207dc15102be0112070c2c101f6038413182970a3a129c0f883fd208a106414dc00114d50a5e24f840d2bea055408594d7051e2bec1d0426381c2098ca5e851507fa09e420c8007242909e620c8845221e33041f1904484c70ff4a4b884304c631d408540fb8582038407d8d7f04f235bc2468515275e3f4c421800d14d109e616080e1189e042a07dc3eb189e0ff49e18d7d0a2a41a4422884304f2103407d8073285235bc6c195110bc61b0c4638fb084f335ec131cf97043e508493f40e181c2098c13c828d87fa36148c394968517196c97791871b2d038604c828b01c109e61fe8296825b04b414d841881c335c4070950b1afd03866278073094e4f0c6be81151b06196c070840d00a3127c028426387fa35c46b78a4720d1057e3149376808f0a3402340fb894e08342b780510866121490894950de603ec994405187d601442b7815f2631091e10783ed00e21034028856f0892110491292930c42187432d91ba83c7221c2fd41bd888236920d5c5650cb2083c919947b0aae186a0c8c6fb027906360718840808f011c00c4163831a103c1d583a102c50636329841107562dfc2c483a108be1164336863f1efa1d1c0ea913f0ba505ce085813682c7194c1d581e30319048e1018172808f011c1608099024600540b18c73006a32ec7168e5507d628ec7668dfd1c9601cc916840d23c6014498d416398e6000c01a8015094e32dc715840f20d203ac51d82d51d9a210c423884d1bf605147248f970f621f8c05094d3093e4e040298a99021608640e08119118a448c27d835522f614ca091c047024631cc97e8dfd19760ffc08585448247011c04c812302c5059632983ab0321058e0b192fd0a3a00d4253816520d203ac16a8843108e21340a28f970f621f8c9c08053043207040d58ecd04a6095c10283552246046409594671f4506ae32986551ca505962f984a70ea61bec2998abb157e194c3978caf021637e20b1cc2705aa086483488470f62051425381ab023204ac0b1816500a607040de82470caa136c07090931f45091e2cc8cbd021605320dec6fb047d06ae834884d0fc6211c3d8851d094e448c075835500a6070412b824f0caa) (ReplayFast.packedGroup 6 0x2084011854d0185050641090a5048e030c1ff806306da2ab40a084f5028a3ec498b8d90848f018c0468dd905a6018c0468dd901860adc174420daa7638fa01fc023007e082c98f820d004600fc1238135043e17741b6932929ca4ccc4228843090a002c3f88f9703f22f4416281450225091e1068063048e03f46c64247841a4ca442288211086008c031803f07fa0db4a92886902760cbc6c8420d841a008c10bd415007d08360468063004600fc6ec820d026a178c03183fd011a0db4977884510864d747cb80a11bbe480c5e8420d811a018c17441538a2214746ea4139893201cc09980a11c124604af1902d29ce0a82046c023042e00fe0118063002200fc0618153011a35ec28883fb04c6121424781391add02360a98031011a0ad46ef884507f614448878821208e4d1c0fd83a482a7054c6bd815100062fbc6c041f18cb601220a9c727041a000c302884526e64ca46f040c38022018c01f8099018635e49a28d7a818714b4291837d00fa2a9c2ce83bc807f008c0318011007e030c03c83ff2142211442188211f2e5784000808f25e205140a940c38006030c6c090a110863e5c5e881450292054e75b8d6e81871c9c10680030c0a29c44229329212e37aa01fc0630022008c01f82c900f206fc55683b91add00fe001803f093e57d40a28aad02a6376a01fc003007e35e46c682691bb500fe0018261091a047c19940238046030c01f824681870054031801103e2000c06181f10006091c011806300220a3400182871afe07fc2f083ff051235f48418fbc8513103c329858924f20a2414542b5811a0d2a0f8c01500c600440f894bb1aea4ae46cd41f180c60ad40f88da7038636820f8c01100c60ad40f88d81038635ea0f8c127268e443c42281f126e6378215ac2470046018c00882b51d6e05141ff80791b024fec5e842b5881a0fbc145c4990266115213bc2c7029217543e292f10016002482481f681eb124c20886070a52071c40e86550e86117c22c815922de03d2123c0232c2e091c001806300220a3400182871ade35fc08e818e848f004403182471b0a35c46d38269a75605245e987b6848f091c6b78d81023a092e16381490595091e13493470f6e3e543df87f304c207f406340c39aea02346e1402380c60044160824700460a2c00a8dbd0186000c6ec8d9f025e092c6ea819b1bae17840ff90a11d9a211400587f103e656a4960424b881e000c1be849f24ee15a41e888c50496194c83d40c39bb6030c6ea81c382a22fba061c12f014200546de8c7100e6127c98b8e0902aa081c8c080c9054209dc0e180c28517008c123806300220a2c168851d05aa4d5c1ff812b06da0ad49c481450b46211216ac00305a74d146ef42d18022091c01182b7a62e0514556428b80c60a2c15b83ff05a2379c6d38c7d18f606446f042d1a5de210c16880fb1b410b4607d950b1bbd02060408b1a856f00441238023093e4c5c93b815705a64c5c09780a106fa3f1c92342b58a3a4bbc422884d10421f8c0bc80e329b210cc1c0800115610a2e1238ad70047018c00880231af20a2c00182b6851735e46cf81f11bb5008e03180110046000c145828d80f235c2145c00302560a1c1458d7e850f000c03c402380c600440118d712bbe0a1a011c01100c604ac28e90d71b02087c011424780c6091c6c68d9f058e0a341ff81490596376c0018dd903fe0a5c005800905690b2e2f1821f17a2003e3e287d30fe2003c07f424780c60a3400882cb00060ba4123828b8e060ffc145424780c6091a165c01100c60a3451d8d95043e1474011d38910863e5c9c0800100450b266bc82b7811a3762146c4e91b3e04746c6428b886e4b62143d1311dc6376a134c12107c5098eaae8d7e84c335bc6ca83e3226103d61a1879880530fbc24c81330052537a041c071025e4ffc04183cf01e90956ae48e5c84470db490a932883e307f46f241ed9caa487c728415f9ece000c7b240378bc200da07cc1ff03e5018ea368010803305ac6fc401787d20dd2009c3e910762dfc1d580170d760e2c84780f88023004403180191b5e585c0318011003236bc0af8d73000636d41ff841704d2004a0afcdb7043e057c3438eb682bf361c0a495ac8023018c00c82c10022057c0f68261002a31841908dc5056e370a0f6c01900c600440af81ed000607c400a8d7521a6151c8508845207a0a1a0f6c01900c600440af822303da07c2111c263002a1bc46ba41f1802a370a0afc0151b790046031801900224ac40af418f831e42820afc3ed02be000c6ec92c102320ffc137812f1b3e363420b818f8292334c422415f9bb60fb4960812f031e3632008c06300320b04008815f03e2000c1ff81070446004e1ff8012844729746c941f1800635fc8508845207a1f4c3f885e10722313c86981070ac635bc24a80f7051a04fc6b8401180c60064008815e830f178c0c340fd843e17741ff932926662114421800b0fe23e5c7ed81f901fa024a008c011020e07c48f883ff1bce364c99482218236128a0f8c1071b0235bc0c7c52302922faa0a9c21f2b5900461ff90d30a8e455c22283e90022004c083c133031d00466c085230bba011c37994df0022124c26684d50a5204fc6c186fd1ae1004e850828b108900461ff8c4d189235f46b78d811af6142c0a9848f0bba4dcc7e988451096)) (q (ReplayFast.packedGroup 6 0x27605c809c817f060c0b5409d813a004402380bf250e0ffc85091a3108a321c73040bf88ce011a04ec09d01732574023409d813a011c00a84671d75027602383ff28b20fa400a81a52346111412a4047802202e404e8267001a000c05f804702c60aca023c00d0006011c00880b9013a02fc720851504ce03541d68043081e430483f844d0b1e4284421884728a62144724845901d2494424040e9800632dc35e943f1cae19541b2870d07bd03560068003002202e404e82b3017f02e442480be819f1c3422c852c817f0ffc00680470022148c05f8419108e21444228043075a43040ec8ec101c6113406780d508fe10cc175853481ab276c11a89e4817f033c00880b9013a02fc00a8c990215033e00881d9001a02e404e80470a4638fc13690a1075a010c8608ec10bc22114423844d01c640f4428847f090210cc35e86c3071e39142a3865506ca17ec37983de817f28ec00a8df08173004476281d9001a011c13380030a4602e47208137196e04ac15983ff075a010c99a840f055643047608e4f089a038c06a9069022a210c423884d230e395ca2988510fc637ec32a88831c9211fc24081790e8610cc35e81450f2e4bcc1c794d307a215d438c40b980223b140238267001a02e40b1856d013e194c13693d704820f741e8822d002a398c6498c971c06064471340b980223b140238523001a076413380b9017e0eb402182ab21823b040eb844d01c603540678e0b214217844218847008a21446d0847f090210cc36192f3029a0f447638b810541033e008804703b23b1418f80b8817f0c7c00a8e028173148c00680111c0e09b485085e103fe0eb402190c11d822114423844d01c640f442885fd29fa11fa057ce63170257a40e980f11d81011e008928700220764228801500223b1400680031c0638ac2f081ff24c64282015c65509b500769438010801b0044015801d008e003400a8d35015100ae008800d00560764228402b8022011c00683e9002a02bc01592cd012e4a9c7e58f451d86178408c8e8503f60ffc13b40af808e0054008800d250e3d1471684671d85011e00a804723e20032034c5c90299011e00e801107fa00340238523083a013c7628e2a809f00440ec8451026e049c5a1808a808f00740088ec5001a563c00881d90bba0fa49948523108a213481e87e321a6111422885471c0617f402382f90de60c040be94df07f100760089287001b02bc00e800d2952005475d804f1c4a049c03440af801a0074119801d001a02bc00a8d2b00fd02be006801d002a3cd4008809d0de2389204ec0972a590036006801d013a02bc00a8ec3002a004494c82a31c5902be04e800d003a005469a807e813b003404e83fd0172007400a801125320ff49078e031c5204ac08a8e2f0cb6033a04ec01d001a004494c83fd01720054a4b8a3b108637c47cb80fb1c4e127ca4e8bd0801b003400e8011002a3d141ff809d1c5a025c7e581fb04161704761409d802a007404e81951e7d027600e801507fe0274761812907fe005428e84191476022c1dc8e8480db027c0fd8055a81e0504457400d801a013e7628010801b007402783fd0a3a10644218f97001a41ac991400d94760ff428e841910863e5c4258893108a1fc481e8015192e324c7158e290bba542c10f8bd10a9e558c9c0814f0af6002c0068fdb03f203a42c1404f87fa00440278cfd03f6027a027c01107623b4421983fd0a3a106442290a5002a38ac94e95b0803b00448f68055009e004400e83ff00da0eb402181d71eca04b40a88419011646f40858cee80ab013c008802b00da47b4720404f803a01b40578055002247b40948043075a3dec946843325e60f2c02783a281734bbc14d9322815f004400e83ff005601b401983ad0086075c02a8e4b1caa45b41f584332216157c98c9373230e4c746fe812b059e383a02ac01d015e004200ec01100da04d400e91ed1ee100760368135003a02e40fd8054803b1034008802b00660eb402181d707fe395400e80bf20d2461c6fe4141800a476209ac40d0a460ff4008907f0af2106442588930bc618ba036c06d002200ac09a81411ece390c9b98ecd108a00043dc4141826a0044015806d0de2070c71e413580da04d41ff895d002200ac28e8e4b090e085420c4135802201b4057c3ad191e1474296821f182608ec5e7402b875a025c7c1802b277d01b6008806d015e04d472183ff017208140f28ed8826b04d405780b903f608142d38ed2826b004403680af07fe02e40fd82050b82383a05cc011075a010c20681d9240e030c2b693f1033e02e423b83d325e5030e1d6922b071d02be1fe85dd0022103483f85790a464ebc8b8884a80db0eb4021840d20fe01c47c193bf1dda01b405b80af03264182046c0b70715008e10894e3027609ec0c5839b034d0046011801080c71d0c63b864107c20e748d6403f837a0f3c24e801a8047008c10b803f00c604d46ed8247011a37540cd8dd70ca6008c00a8dbd0b1205440a983ff082a3b3442180011f2e4f4c9bb854703b60864ae8408d80c604d412380c307fe02341be80230282375c90f84170002210ca86813b1f2e4bc40f78d8c8283008c06190a1108a20842a64135848e0ffc031814102a61054422802301860db495a8485297a04d40db414187fe145420a884502820ffc28a8415108a) (q (ReplayFast.packedGroup 6 0x54ec76e8e2480bf013c00c800d1c32003428880110186054499a8beb1c3d013e00c804f00be018c041801119ca081c04b91c10a8e115a041c011252e0fc467280971ec60cdc00a8f3b0086451429680b71565018e0cd8011012e018c008929707e2339408c809701060c7c0c78e9480c754346d0405f802219e4027801907fe017c0878413108a2084031820d0032013c410819b00c7391c27a8e3c80bf013c00881d900320ffc006805f0a16104c42287d31042018c657825b02a204340e48e0b0866529c09c8df880c7013c995937c80bf0ffc6568e470aa242844228843002a508c4108f971c4e00041bf92f1086604e46fb404f8032017c02780630022010c006809707fe148c29688f119ca081c8a2811914f6038c20a884d0fc602ac074935f0bee04f2074c011012e003451d80831ce502ae9338f08809f00640068e1926e6210c055804f1c2d02ae006801103b2043400680191c323b340059373108a1fc470083150bc20e4c0fb95511bdd017e00c805f00c6004404b800d07661682031d2c50021017e0068e131dba386200cc01900c6017c008809711320f3c1e5820719ca01c407d80e90022025c44c83d10796339408c820703b201c433c800d00de0ecc02182f1228a038ca868bcd016202ac05a80b7015a47048c0867b0a8e145421b837f24ea209437d8853029a059c5c0844d23c20ea2074c011012e22641e783cb19ca081c03880fb0022339408c8207012e003403783b30086451407180e92a1a2f348508e610a4621340a4930e80df081c672809700dd04b632a930080bf018c00c8011012e017c44c83cf07963394103807101f72f34032c06f03b219e430391c1016216fc12c8253068201948a280ab08de02dc0a1405f80be004410380e9179a004404b950d001a28ec72d40e98022034e1038bcd015b004404b800d040e339416d806f0766010c8a2889907960bc40ec80710cf2470405a80b1015602dc29e93e50cf615dc5fb866505ae034c1af8343068a14cc056405f801a00446728119040e076404b852321420054421884d1de61f8c021914501c606040bc83550292093c73882190b6a3ab40ff80e88083089c020805e80c703ec00c8063025a148c0088163081a13f4b0183ff089a038c68a4167886e11fa0b1c523002a003400883ff25de28ec21b88451be2429424f8135253a380a096c015002238942069335075e04b472140638a4600440ec80fb00c64e24422882102c60924acc416390424294006843709ea4a7455a406381f600642918015001a0fd471f8e2507fe4e242a88063243e21144218433000240f47cb92f11bea48b4a4d85db039a381a07dc00d0022005470980191c2e0fd48348a3b108a37bc81e849f245a176c07d813582620a1207dc00d06720c542ff40638aa257b41bf401980224b1407d8011026a4cd402181d9001a018c85085e1108a1f4c3f8810d156a07fc07b8df90032408493c406387fe03ec0318011026a4cd4021841105e20764019800d0aa2487c20b8001108a210c81e88211f2e0dfc9788433021a04e41158dec826b018c07d8011082200cc00a8c9921422114421903d0fa61fc441081350ca6113c70180f703fe37c40748eb701420a2c099815504320f448a9816c826b178400a813504b6380c0ff8fbc80c700440ec80fb001a030c99a83ff0bc2148c20b8845207a018c71081630bfe1bf40868e0082c7003400881d9021a0c52031c3ff082e210c7cb8655103a14a40a28c13012608640314141a5e237f207dc0fb282a03ec006801103b2050470f90a1108a2084227810c828303ec102801100660504021840d05e2058c1d784fd27da116422f858d0b0e1c4c0b382a1027e09ec1ae832c82cf07641b0948b0b520614adf4163826a03ea0a9c299053a01ac7ee91e1034105060618135265204fc825832e826b00440ec800d021b04fc1e140fb80224b14086801100861034178803301f6383c29190a1108a210c42387d30fe23e5c428813509fa580c22680e308fe03dc21981391bf904d6707800d1c3e0ffc0f68001052e173404740fb821a03ec008840d075e04b69f68579043e571207dc12d01f60774705412d8a464ebc421800d062a087c074410d80224b1411880151c0603ee0ff80ce81d33e5c3f795672701033e10f85dd2652043499940c3801a066200bc13f002d02761f48294809f17840224047823238247d1401d80e20fb4070400d803a129c04e80470022099c006800301d20eb40219335081e43040eb907f089a076490380e302521474437804f040a030c2ba8ae7019e14cc07d8f7508b2040424e874709f605140bc87dd0216041475040fb802203a41d680470086481c00690c1003a129c133804f03b2075c207907f040a4cd4061857515ce033c299809d0006147409483ff20d22e1c8c38b3d02623a9a074c04f001a000c04e80151a660ffc00e9069230e042c741404f801a000c04e8047003a0a8c09b401d80220764006809d008e099c00183ff009e0eb402181d7003a4284422910f096a022c03d814903fa05cc74c404f808e00541ff809d001a000c79a804f2141033e2c7865506ca4fa431e879b019e0f7a05fc0bf0bf903560a4957e817f0ffc447888d0f82212c3e5807b02ce106204ec09d0022076402390a1108a40f42f082012b6617f205cc0bf269d) (ReplayFast.packedGroup 6 0x2fe0038f24816f001c69340ad800e3722045c00718cd01a60038e1480bf001c71a404f800e3272023c5dd0816087c0ff82c7006757f40484019800e38d441a8e22802b103424983e68023001c71a88331c6d00362a384f0800f006402383ff000e000c00880150086003477180330a464e248268845044210cc8878e9b2936169c9a3403380220054021800d003200c402383ff000e00cc00190a1108a08848878821268e4574af08127086633ec09c8e68801b006403a804707fe001c0198003001a004468f90a1108a08848878e79009e02dc10980db00f5013e0238007000600341ff8019044239e40398d1f038a3adc75a8145024e022a00ac00d000e000c0238019002a0ffc77c803100be4284a4f884503fa2084af08ec2803300440039299009e011c0038003001a006470f404f800e004494c800d000e000c02380330022387c65d8e5103b20824027804300d2390c21b90a1147621146fe90a5104205ac109837f1fba383c2a384f3034e3964a17865b096101a6027800d008e001c0018e1f19760ffc01990a1108a210c4108f9700d2151c1bf83830866000409c814080d3001c001804707de00440278043041207647288cbb006650ec9ef81a72b32062c7ee8e590502383c24a8359047e1bcca448bb503c60ea422c8530809f001c02380030461011e02380690b3a01f40274069808e013c03e80ad008e013c0188007041200440ec83ff0006437489893490a8e046409384332876069c7ee942f09622e2432d853323f256640308068815b013c02380ad00f902ae1a394c4809f00440039299008e013c05b83ff2652087c05540b7800e00cc00680110252049c2d58d0b04263ab2055c8451086443c7cb8f5500ed013e8508047000e08241ff800d108a210c3f88f970442178c10f8bd1189602440a281fd00163adc72d81f90e4e04fca6840478156013c00cc0070412159c32c92d31a8a1bcc00881d9197e0744636924b25320ffc2918171016e0ebcb0180190fa202d4023903b167902de00a826d1c0610dc281404f816e02ac008800725320ffc291841510863e5c05f804f06f502fe055852307fe10544218f97017e151c02790dc817f00440039299015602dc29183ff082a210c7cb884b112608240ec8003001a50ec0d38fdd285e2e2425883b30cb6013c29983ff18a2061c2f1821f04462f441c68631090a051420694e0816f001c1048011253207641ff80b71742148ca1d8415030621142f1821f0fe256640fc8e0b058a0b1c93c8df8816f02ac056d32910863e5caa3800b00024ca44218f971096224c42288210fe2129c1ff90dd07021a4c2a585e3043e088c5e8862d0c6207e436f84210292054412e8490815700440039299001a087c1ff90a1108a210c3f88f970122024c0058145029205446f78e1929a60b14950406381c6035202fc015000e000c9a58f36809f0004aa3401980220ebc021803303d2495c5434007803201e4003400984f629d409f8592800f004400380150012013c2ce805f1476018c04b8207113e2f3474140638022001c00a8009009e167402f906910863e5c00c82b31db64cd400095471ca9017e720809700bd013e004801103b2001c006804f00c628ec0118dfb011f04c41e1406380463902027c011009e010c00483ff0032001c09b80630a3a04ac8348845109a42943f1808f0a5a02ac04b8207228a29ec0718181086e0be496c40aba2a23922047c007026e004400480d3009e0044021840d05e213641ff806320d2210c7cb8039108a208451d8007026e04ac0048019006600346588cb51db6393c1fa8dfb086e0ccc5568001022a10ec03980a102d648b41bf8489091605140a793811cae46042a58873064e09cc10d821f110622ec3d08543118a1ce41ab86551809018e0038137001200447208ce5023204bc0568e9904960e4c0af404f8022001c006841f056500261ff80110032001c01984a7009e4b1465b85232142156c4228843109a1f4c4108f970fc6023c0008009070210cc09c80632bc206bc8c4960280c7004496280071bf60764006810d026e06bc9ca405f9e6a227c7b5404f8022001c0cb92c5056500660068007003238740278f0d0252148c1ff932319fa106451d8001011639dc76680a1028a3c5454c81310629013e8508011000e00340ec80191c3a0ffc019842f0626022a00cc00d000e004404b87d7003228ec73b85b5026e04ac0978a528033001c0068011012e4fe2003c01900f20044027800700324cd429186f10bc2080400881d907fe003420c80bf108a151c8879599034a3ad2003c01904021784291801103b20ffc00690a1208e211442180050002001c88787f11f2e07dc047915900f60b140a284850232044c1e181ce809f006403c80190a4600541ff800d082a21146418c871cd9006602f8019009e14440a88011012e4a5c1f882070a5a298c5e6815a809f0064027805f00224a5c1f88097113e0054798806314763a02031c3350021017e02f804f0156018c00881e72b66115a031c1c302a2144476693730016211442687d30fe21f8c06180b700c5030e00893352c06383c071817f02f20b8417b934e816f005470180f703fe4d3caa88df08157013c00c805f0022005471393351c9632b433c836d0a463f4c24280cf01fa07ec0ff8df71b42020e098828280c7)))) (q (q (ReplayFast.packedGroup 6 0xce0f68011001600cc059cec900d102ae08594d7053e0a3c0794095893e2b84a6940338816002c00880eb0a32003c2ee8035009e0794085809b025649940418197028a534c162821f03fe00ca046c21f14de40fc0484083a4c2430a01ccb45011a2b7a007c11f057d002e005800f0106025401c8ad7037e043a01cc0950a3210dc253820706fa102c31281cf0bba096c087812f231e4b041e791991c1200e404d94d7059e09ec15e8ee5219a069c0118229065a56fcae790128073051428c843704b6043c05081cf042a022c11084a70b020df41b682db02564a74381928f10b2217443181951f2e208c3f1924702aa024c01c84f502fa3f1c7ef80c903962c2a04ac519040e4a6404b8ce5023206fc097950d0282470404d87030a8e49d2041c00f0016025494c8082812b081c98f80ac8107081c2058097258a33940d78119025e543408a809b23820524669821f03fe151c3e2957d012a207c0008382801f002c205801103d210dc28c81d9010602ac32c8c6d1a8a05c4379809b0bc6087c095800f097a0ddc42c80b51f2e580c7d080c28157020c10481e903b2004428c800b086e129c027858106fa0db4205862500be06fc0f28073036e028404d812b0166010c8c0816b03063f742f1821f251e065c0a980ab01b203e41bf81578a8e092ca1781a681f3209c41287f31f6e07cc0fc82ed09790366104865b047614cc11a80a717ad02ae24f81d9228a03c41508e0904fa055c055824e81670044095805f0a32189406183b315d229042bf82591f3a20b460590a5017612f417f8be2810707a40ec80110a32002c21b84a7009e16041be840b03da177412d81e500e6020c05080b30186010c0b595770306087c06c809b026a56642b5949881b34a740ff94bf10c102ce20580110a32002c21b81ed0bba096c0f284a703d20df49b38197093e04d404d929d10c221743f988230702001410f80f88107102c0088519001610dc0f685dd04b607940f4804f0b02017c2a884f5047e209c4128485111a3edc8fa929d03f6020c04d400b881605bc00580690326081c1099299012e33941268bcd0322543408c818f0286177406c809a801705bc0ed840b0d7e15b4424801103d24f5c04d809f0a32483c1d885e3043e0f3c0fd81ed1da200dc21980b303ca4a7443088590fe63e5c95581f500160b147d4809482df102c0b780690326081c109929903b22f340c88023036a050a0b7c40b02de07a4103931f04de4184056809b025e043c0a48233043e0f147c9809282df102c3128ec500be178c10f816f1d8a07640218ec101de05d47ee816b2b2a003a12dc11f0292472ca7442598afe2cfa12acfb10f8a4bc2129c1cd006e03f2109cec5258a061a06cc03d01b106de03f8212824304c40db40cd82420332062cfc301890576039815c849b025c44f406b853201aa125c547096106b609581ac8493443c289423f86da20da115c20320ad088e10f87c2836b09ac04d418980fa061a0b9c07d02e5031644b9461018903fe01780fe803300640a1411d8032043a07fc14914a1004600881c281471494a484019823a09da008c011081600640f48035008e037c86193d500d10066008840b0e66013c0f3924b03da177400c80c3075e580c0218ec701de05ec10f800f040a09ecacc93e50ad615740044019808e438492581ed0bba01a410f93750f8a1f4c3f88821089e026c0ff80f703ea55440f240118816004400c806903d200bc075905b008f05140a48eb703c90066008840b009e006402382090146178c10f80ff0e4e04fc024827b049a0cb207fc3ef001e126414581330142459420683cc801f026c0f2822702920b1c00780928147004400c80470412010c0ec840b0e66013c312914501c603bc078821f0146078c292817b01fe026c9f38fdd047d03fe1ac80fe82f705ac75b92790312500207fc1e504460524163817b0fba1f6c3e98f970a0e03fa051c2090e36196c9ef9165285a094c12c85710ac211ac05181b4808f017c0f681d900d2043404d821f03fe08aca8d8888802300448f88046848f08d451c404783d203ac01a840b008e087c04887c70f6209e2023c1ed25ba07a401a809b008e041c0f24011809e02a49438010847f078c2928235027e1c9c399804f03ca052411f81e30c4a065c298815b06522dea11fc3ef092610345ad84d507525184184952b12c200520b7c8350185004600880c2800f001c0b74235800e13ba119c00721d508c60038290844f001c4914223800e438a110c00718c5085e0038f5c842b001c6344211800e3332106c0071a9107de0038d3c8137001c04d41ef800e38e20f6c0071c6d07a60038d7683cb001c6f941e3800e38ea0eec0071aa1074e0038d4c83a3001c7ab41cf800e373a0e6c0071e5507260038f50838b001c7af41c3800e38c20d7c0071e9506960038f488337001c7a74199800e3d1a0cbc0071c6506560038dca8327001c6d64191800e3c0a0c7c0071de1061e0038efc830b001c77f417f800e3c1a0b9c0071e0105b60038d0682cf001c7824163800e3d4a0afc0071ba1053e0038f4c829b001c7464143800e39ba0a0c0071d1d04f60038e90826f001c7454115800e3a22089c0071d25043e0038d8a81fb001c73e40fb800e3732074c0071a81036e0038f2c81a7001c6dd40cf800e3ca2061c0071c45) (q (ReplayFast.packedGroup 6 0x14640948053008a042cacc813129361ae435a8389055d014e074810b0bc241e404d404d83b20004026813d00a2053c22892870136036c101802680a3052400085190196041406d87dd00c63b02026c00103a6042c04d8891029e41b4222815d00ba40b2025c0fd05fa04da014c019058200040148217041a0644024c65303ce0f742b684e1048100a600c82c1000200a40b39335031e0dbc2028201004e050c0508049030e04cc75b916707a901261008027028617842028129281e169480487bf030a0514446849f2bea29bc04d402983c20f7487083b10ada5664259809b013e049c1018245045a01ec12087bd09ba3edc0a7801f824e14645ac94fd2539006603a80990582006403a8099003e064c0e780fb040200a496e83bb015a29e428c8205008b099404d40298bc2080401480ad21a6041c2a38a97021d00a6000815f0bc2080410a8221011601d404c84a70a3204a4a0787bf0f6e1ef43f98045214e3edc0ca802901c603940768049086610e421a804b0136081413d88d914f24edc1c380e080970804a0787bd1f6e04a42f0812322522d6424580550a92086c10e4049a9d24a7408780ab013500a610a803f081e05e406a81450052043a00fc0eb003e00b4024820d233646940d787af088a4b74887813900ee046c0a0404981d64162014c0730142045cafa809501c20b1429983d1067a07d200cc00103b600640af8193039e059432980df1092034c056809b0402577c2f0840520121694381811d281e01540a281950142127c08b87bf04320b1440995a6803303ac00c801fa0b2064200cc0df1092026c00c919b035d0066075822a802b2c5c145400ba26e040a002c11f02520792000c00b0032000400a8193003e01e4104859d077a01d404c8215000a087c64a8a8501361c9c024813f04f608e4196401f8032000400a819300fa002a00cc00523e20062002c0150002002c0028193116202b2002c01f0b3a131400a8001001601d410a8099015a006410491e3000a10cc2f1928d1d5e0654087840d00e6014200fc01f002a00040058075013203ec00c83ab0339007e8f58019802a000404681ce802b002c075840b0445003629285190335001607d8625060e034a000c1d9001600040948519001a00540028019075e2a1c014804b0ace31b46a28659016a1f4400f903b0f0a2c74128809b23ee19f2025c00b0252064421b8c95070a56cc04d402983f608246a181908033002c0068001002a00142ce81d90816189402982090ace351432c943b291e062c2cd85d1003e2c7410f809b0bc607f402a40158816178c10f806c801b0004006808d094e19e4005840b116201340b6821f0bc6015475781fd028606dc04d400d80021464005840b000a005400680e903a2178c10f805503fa01fc04d401583b2102c8f68ec1041a038c2f1821f0126050402a81fd0023042c04d400d800a002c000812903b2189441a81cd041242ac2b991e315d250bc05d842c800b0004025800a8003002c000859d000a06240058001000a1674925808d00a50016205920f21c200140d74001801600040b9800100161894046804d041200340c3821f192a20d404d80bf0022029c299819b0a4a1b0c5eb8c3704762af2008c043030e08240ec865b0e3a351c9f4801128e615c42b0933f24720ea408d94c129360452006c00b011a0134104867903b2189441a8057002a0064014809b0e4e1814427800d0232566420d827b14ea2d94ada85710ac210cc9f280e301de028c0ee8592801b003491c4029992a002a00cc04307de08240ec80750cb61c6c8b293df0022530c30f82f1247217ac01481191772089a00ac83500ae010c005808d009a05b400c809b005205fc36180150236040c0a1401582fe149410480a702da0fbc0ec9599027e0124301894716ae005429840938292497c06a4029841207c200cc5e300160234026821f0412102c0fe80190052029c0bf86c317922e7411d8a80805301cc0b682090cf21c6c8b2802880af002c046804d0412102c312818f15d202dc02b821f192a026c39386050f8a024c0a480c101f900060058001034a03a494380a9043e033c0e88fa11602080492e87c48003002c20580b3043e4fbc05f91ed000206ba059d287011a087c9f781cd016e02a2046c00b0816001610f80019602080400280010585014e03e8190809b01e40c8404b843e2c04100800512ea503a019c0bf04be0662008c59d0a8e039c0ab400b8816002c01980eb00960044107931f0a36013428c8ec9001e050a026c0eb030e03fc08a40118096002c0598010809700cc8f1804b041e418400580eb006a102c10f80910f8e1ec402981c10575012e0088519094e00cc1f58293001603ac01a804b08160264027820923c610cc10f80910f8e1ec44288053090611fc0e0844d14ca48bc9c58ab680670234019800b009a064476480d8809b0234019800b006a102c2ee80eb01e61464764800f028604bc10f80910f8a1f1c96087f10f620f3c93b82c503ea07e40ff80050306026c41e804c81e7002c075808d0066081c98f8187005e077c5288199028a052498b8114811b00cc005840b011a03ac137809b01b21464095800f010649940a08145262e072206cd617035d0236019800b006a102c137809b011a09bc04d800b07da00d4205820725824c7c09782970229) (ReplayFast.packedGroup 6 0xdc09e40058032001c28c800103de01a4006852d032e0544204936701860eb402190c1089a24d443390a500224f74215809b0242481c0f2800501c645d2008c3ad08c603745ba400d8032013c00081ef0a3219e420881d90bc20124006865503c608d429986fb0022030c1d6804320fe0aac647803f1d8205a4763858f0c6a4d0412280ef09f62f5c5e182a1069207aa008c00103de195411a81e300be076428c801104862e1c5078c3d0e5e56641c3822f2025004601e840506de08d4027824504aa029c0f28c3d02161cba006c00103de013c0248519003a003400881bd07a217bc00d400d800207bc3a185e103b21044027851901861014006802b013604ac38181ff04d6079403980a1093e01049378021004618fc2a0833122f2068a011c3d10bde17b498c90ce8043151c1c385630aea34a411790fb105a4e3a006c03d080a0dbc208804f001a0a9c12a83e507a217b40f293190142433c1c5806100b2008200ec1e3046a14cc37d8c37287230e2008c3ad0086430422f80ae800f001c0d78007003207b40c881cf01d600d41f68001042e1464920814115a6026c095864703560722007c49f29ae57d452f808e801b17bc306400780320b04012800d00d200440c38519032603ac0b68007003a04ec1058089079e00e40c78405001e050c98b8e0902aa032401140398326061c28c8011000e007409d83bd01d600e40a18149023e2bc456790310c7100e609d820b01120f3c1de816d262e028470492470852310c7ec948a800f00440c38519032603ac0b68653000e063c2028cb30286127c98b812f0142382400e924702aa075410580892a9209ecacc83d11f020cb435382a70479001e3298411030e05b42c4806b003a04ec105950d01120f448d990850c7e3df411b95e90e8e09d4003832d05b208f435190ec803b026c0958703006e07fc0a1849f035604bc05085bd25520202008c1870a32064c07581850812499400781190256050c154809a801b006401d801d002200ec00c80eb007202fc0e1840507da09bc0d58231022a354c15f87c70a020034417812c807303ac008803b0582006428c80450776012c03883ed045e4efc137809b035608c47ef87030071012e027809901862a9c2998655054e0f442f78626808b004401d80190d7e030c28c80eb080a003c0f280990ca610440ed8849013617840ff812b0e060144041804d04320514299889d04ae2be4a69401180760b0400c8011003b02b40f4851907da09bc04d81ab006e043a008c011038607dc00e401180220fb402581190089012e1f6851901d609bc04d81ab0096052498a81248097084400e4011809e012c09580110009012e28c80eb00961f7c0f2404b809e042c04c841101361c0c02583d103fe178402685331cc608644458051806a020c04881450f8a09cc3f890ae809b28dc5278abf012a02d408490cd151d012e039804f01c100ee00c852d0096013405681e90442022c0a8826f013604ac9ee803b10b60c12026d2650232013495781c2809b51ac3e292650232102428784870256026c565809911e24ad2025c1970332065428c80eb2566490409b4045811204ac105809a804b00040b3815f03de053c0758519004a036c20282fd001e058c09e8ad3013604ac9b28082804b14640758001008a058c01292410279009620683ed004901161f6926502324b02019c22f093201cc59993a0805b00b48c9401980f20062014c1a5266a02fa013c3991062214c240401f8002014409e401980320b0400f819103b2009c0a0811b029200a40d7928708a2073404d8d53058e07f413840298a32032c02281cd01c63b02013c20d0216009c25481ae804f000410b820d0216026c0fe940f0f7e1edc3de8813214e009c106810b0136028403981d9075a010c207918128a63b0476381c901de00fc07082a1035a0f445c081c4804f073417e81c9093e009a00fc029003201d400f81d9040200cc0a1811b00f61efc3db87f31f2a031c04d810d040a09ecacc93e7030e53bc0c585191fb206340224033803200a400f820103b205b416080a1011e026c093807b0f7e1fcc4488187026649e424c91531c120b1489b80b8804f04a42538411281e40243db814510564d8c9c692910a65007e16081d9009a00cc00f80530402012c2288115004e02fa025c0750136089c03d87bf0f6e22343f98f95018e045407e804b21a617842a385c30c021bf4089405383b20eb4943804303ae3b04763811501c603bc08d8149040257a403d87bf0f6e1ef43f98f95214e033406a809b0222003200fc04d003e08040948519009a0764a0782650f7e1ef404d87f3214e3edc102827b2b324f9c9f285471ff6060c69886fb00a60354a7480e308661f82029c04b055a044a00fc1290a3207641d68043081e075c76082ab21823b1c07180ef089a0a84af490ff008a04dc10081bd0e92503c3de90a71f6e05e40c0801f028a0d5404d8353040a0b340804045829204143ee80d4806701340ec82c1008a014c02a809b040600ca02ac10b08a207da019c2db024e01ec3db84a910563e5c01980bf0822127c2604053814201cc0ec83ad250e010c20781d71d824604763816b2aee41fc08580e301de08040c1809b054257a4093807b229a1efc3de888d214e3fb416286fd05c6066c0bb8595110605141a9404583b2))) (q (ReplayFast.packedGroup 6 0x33404d813f0e4e4ec426a4009800a001c0018001001a4a64000800902cd00360f7813d02ce333c0b14007800e2b5c002400b8002059c0af8ec9029d001e0018007001e00040f7815f2336053a003c0050016000c0078013093e00040e9893703de053c006812901b624dc0e9800723c6026c0fe900903b2051485580bb22c5004e007800b000a000c008c00103de058c0a79367251a036c219916c801f00148f8800a801b0fac043400b8006002c002800103de059c0af8ec9276a00b40a787af024e0924393809a8017002c001800103de059c458814e8017000c002800107de003400583f707b23adc0a2849903de059c09380311f3200f406d922d27620892006c003000a000400581330956126492d8e091d6e49e405083d900e6074c04d8cf306b60b3c9a984ed087e44dc96b8681017a14f418692d48017126400283ef000601cc00083e70266021425581d30611000e0018004800f0284039863b04f6535c2b1818b00b6068a002c0052c2e001a004c00102be077c0b14007800e006400081ee800f0014b0b8007000a00640f68047001207a404c803501d64c14017905b0f5e1eb420288211f2e030c7df83831822017c2a382190ca616240ed844f0ba2095c18c86408013001400c804703da013c0038581001a003c0f393350186101401e800b03ca42dc00482970135002609f841b04f60814ada844716ca4f9407780088017194c2088493009e04cc75b8e0902aa002c93c80a10266013c14588c507a219148a995e88017028409993530015003e1be800f0caa078c11a8525002207940f681d9021a005a008c493009e0df40998eb71c12055400883b3073e09145b2913702f500460508133009e004a007c1ed0022079400a81e3046a149400b837d027e003a00ac411038e207406e815901a201041f283d101e90046027837d0266028475b8155002208d40628c210766004e021915302f5004675b8155014204cc294801107a231dc2be93532bd1004603984110065003600c8007000a011c0f6837d032e143c00880c3266a017c00685510caa14c411a801302b62ddc7e08b7880274cd424c81331d6e06a470480c502c2111c61a80dd15aa15da008c197257a456c247882d03ca1fc40dd81b324f2026c0c182b8801b00640cb850f03da001c02f8551001a14c411a8c371f8230ca006c01900be013c003858106fa0014008849902663adc93c81a9001a382458c8161097e111c21f84c9014a1b4c3ca818b1fe10046003801903da017c2a881970812143c0028047009e16041b681e502b6123c95d80c3081e004c43394dd2a86113439a8d9d0bc2536c11f809b086604fc38f95070ffe0042009d3c503d9003603984990266028475b81a91c122c64223843f25ae44dc3698eb9017a0cc41d9846f0371001e0029617000a0064006867900d2011c22292870186101401e8007032e4af4242848f044a0792003d0e1250e07b402784110026079400381e3046a005429280e30036005e04d8227002d006e222813f1cbe2d04859827f178d001e1f48006802b10441f484930026079494380c321c2434c222804f03c6544411a8525004e113490580150232089c26784d52a12541c39287132bd243145e38539216625840d88648802b005404d80178dfa0d6466988c0802b124c22283e9027e13544a38725178d004e1f48014800f19540e3809d103a001c586400d800a006416081e900d2013c04c804701d64b742078107001a065c0ad926511a2005c113400d8026041c86983e90132013c0de800d2746006c11782a501ea0ac45e3912b01364e9c3548146803740cc468400d946a232481880f512a6091a003c0dd02b211940208bbc800b00142c08019000200340a7800703860df419a81150292025ca86809b03ee06bc038801b03b2081c672806f238202c41d981ff058e010c8c091452aee03bc07885772bd20a84332824f06860b5c5b5401b8462045404d809700e20db42ce8029080a052c0cc83c908221214103806519c9003600c80050b02001c000801b003a085c04b85190002543419a800d0135007600e8335037e050200ec4370a32025ca86809b253a217441184f510a22164415812b0e0606fc93a8547003a0cd40a6401d812e543404d851903ce4cd4329801d0ba215e426b833504a5007604b86bd0906038c033820721d1006e00c800103de001421b80190b02001c0f6801b032e1024243936701864cd402f85510bc208fa00dc1bf03ca127c0df81e5086e146400d809b01ae4a7200dc37d02690046af48644801f07641e14007800e070c00780ad03be0662007c1af015a00d4982802f0f5e1f4c3f888211f7e0e0c1c081a50a8e10cc0ed82072a62068404d81ff018e060c08a8011269d001e1b680011d9210dc003815f001e073c0ca84090036026c09585e1251d006e09d820b01120f3c76481bf0242043a007c4371d9214640e7800f013604ac381929d10c2216410387f31f2a03dc0ff810f0142127c09792a91635003e09d820b01120f3c7648215039e0df40df810f262e49dc7048155058a1784a6b827b001e07548668653065e067cadf88270306086496340079d9207a2002c019000e00140e18ec5030d00160038019000a07b47628190800b001c00280970a323b14a86809b040e2f3401b814280230b1424f9276801b) (q (ReplayFast.packedGroup 2 0x1494c800b00120014001800707d6000409e81ef029e004400f80cb01b60eb4735840d1dda4fb2005c00923e20012004c003001a0024005400f81d614649204009800a516c004400d80124a6400240098012000c0038005000204f40b381ef0292046c9a387bf0f6e1ef43f98f951f6e339c0a783ef0926) (ReplayFast.packedGroup 0 0xb000a000c0038001027a053c007815e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37796 : (runProg 6 (evenMask 217) (s37796,get4 s37796 0) p37796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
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
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h16 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h88 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s37796 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1105 21),(R Z4636 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1969 37),Z5736,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2778 u38 38),Z6982,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z289,Z3792,Z289,Z289⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4810 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6037,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2945 121),Z7365,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4040 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1520,Z5081,Z1520,Z1520⟩,⟨Z2435,Z6534,Z2435,Z2435⟩,⟨Z3175,(R Z7744 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4320,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5353 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2606,Z6729,Z2606,Z2606⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1167 7),(R Z4696 u56 56),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u57 Z2070 57),(R (R Z5783 u36 36) u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2804,Z7000,Z2804,Z2804⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3854,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1393 91),(R Z4852 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),Z6078,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2977 121),Z7392,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z679,Z4124,Z679,Z679⟩,⟨Z1546,Z5115,Z1546,Z1546⟩,⟨(R u44 Z2452 44),Z6566,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3201,Z7766,Z3201,Z3201⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4424,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1812,Z5432,Z1812,Z1812⟩,⟨Z2651,Z6834,Z2651,Z2651⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1241 88),(R Z4754 u8 8),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u74 Z2152 74),Z5852,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2854,Z7024,Z2854,Z2854⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3888,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1430 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2367,Z6250,Z2367,Z2367⟩,⟨(R u44 Z3066 44),Z7702,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z717,Z4164,Z717,Z717⟩,⟨(R u91 Z1584 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),(R Z6616 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3240,Z7790,Z3240,Z3240⟩⟩,⟨⟨Z989,Z4512,Z989,Z989⟩,⟨(R u37 Z1880 37),Z5487,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2686,Z6852,Z2686,Z2686⟩,Z3380⟩⟩,⟨⟨⟨Z185,Z3747,Z185,Z185⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4774 u8 8) u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2217 u108 108),Z5996,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2929 57),Z7347,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z560,(R Z4004 u8 8),Z560,Z560⟩,⟨Z1503,Z5021,Z1503,Z1503⟩,⟨Z2394,Z6495,Z2394,Z2394⟩,⟨(R u121 Z3132 121),Z7725,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4242,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u88 Z1643 88),Z5184,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u82 Z2574 82),Z6676,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3276,(R Z7817 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u82 Z1031 82),(R Z4572 u36 36),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1901 101),Z5606,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6876,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u82 Z1134 82) 88),Z4656,(R u88 (R u82 Z1134 82) 88),(R u88 (R u82 Z1134 82) 88)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z5754 u36 36),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2790,Z6987,Z2790,Z2790⟩⟩,⟨⟨(R Z298 u66 66),Z3813,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1379 91),(R Z4826 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),Z6058,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2949 57),(R Z7371 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z647,Z4050,Z647,Z647⟩,⟨Z1529,Z5085,Z1529,Z1529⟩,⟨(R u16 Z2439 16),Z6546,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3186,Z7754,Z3186,Z3186⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4332 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1752,(R Z5376 u36 36),Z1752,Z1752⟩,⟨Z2626,Z6770,Z2626,Z2626⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4712 u56 56),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u121 Z2100 121),Z5793,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2821,Z7005,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z450 65),Z3862,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1399 27),(R (R Z4863 u8 8) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2335,Z6082,Z2335,Z2335⟩,⟨(R u121 Z2981 121),Z7688,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4140,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1550,(R Z5128 u36 36),Z1550,Z1550⟩,⟨Z2464,Z6578,Z2464,Z2464⟩,⟨Z3205,(R Z7772 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u27 Z941 27),Z4448,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1817,Z5443,Z1817,Z1817⟩,⟨Z2674,Z6838,Z2674,Z2674⟩,Z3339⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3692,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u88 Z1245 88),(R (R Z4758 u8 8) u36 36),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u74 Z2163 74),Z5953,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2858,Z7028,Z2858,Z2858⟩⟩,⟨⟨(R u27 Z518 27),(R Z3974 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1470,(R (R Z4899 u8 8) u56 56),Z1470,Z1470⟩,⟨Z2372,Z6258,Z2372,Z2372⟩,⟨Z3089,(R Z7707 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u16 (R u7 Z726 7) 16),Z4180,(R u16 (R u7 Z726 7) 16),(R u16 (R u7 Z726 7) 16)⟩,⟨(R u91 Z1591 91),Z5160,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2542,(R Z6620 u104 104),Z2542,Z2542⟩,⟨Z3257,(R Z7804 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R Z1013 u18 18),Z4528,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5503 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2690,(R Z6857 u104 104),Z2690,Z2690⟩,Z3386⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3753,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4787 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,(R Z6000 u104 104),Z2222,Z2222⟩,⟨(R u121 Z2933 121),Z7351,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4012 u8 8) u36 36),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1507,Z5033,Z1507,Z1507⟩,⟨Z2414,Z6510,Z2414,Z2414⟩,⟨(R u121 Z3143 121),Z7729,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4268,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1655 u80 80),Z5190,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2581,Z6691,Z2581,Z2581⟩,⟨(R Z3285 u56 56),Z7836,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z1035,(R Z4578 u36 36),Z1035,Z1035⟩,⟨(R u101 Z1936 101),Z5636,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2732 101),Z6882,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3599,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1138 82),Z4664,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1998 101),(R Z5765 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2794,Z6991,Z2794,Z2794⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3823,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1383 91),(R Z4836 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2299,Z6064,Z2299,Z2299⟩,⟨(R u57 Z2953 57),(R Z7375 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z666,Z4088,Z666,Z666⟩,⟨Z1533,Z5091,Z1533,Z1533⟩,⟨(R u16 Z2444 16),Z6554,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3193,Z7758,Z3193,Z3193⟩⟩,⟨⟨(R u82 Z914 82),Z4364,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1763 u66 66),(R Z5380 u36 36),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2639,Z6775,Z2639,Z2639⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1232 88),Z4728,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2112,Z5829,Z2112,Z2112⟩,⟨(R Z2830 u56 56),(R Z7010 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 Z491 74),Z3873,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1403 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,Z6089,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7693,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4148,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1558 27),Z5136,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6590,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3209,Z7782,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z970 91),Z4464,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1860,Z5457,Z1860,Z1860⟩,⟨Z2678,Z6843,Z2678,Z2678⟩,Z3353⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3727,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u88 Z1249 88),(R Z4763 u8 8),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u44 Z2175 44),Z5966,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2890,Z7032,Z2890,Z2890⟩⟩,⟨⟨(R u91 Z544 91),(R Z3982 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1494 u85 85),Z4914,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2378,Z6272,Z2378,Z2378⟩,⟨(R Z3101 u108 108),(R Z7711 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u16 (R u7 Z733 7) 16),Z4194,(R u16 (R u7 Z733 7) 16),(R u16 (R u7 Z733 7) 16)⟩,⟨(R u91 Z1598 91),Z5171,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2553,(R Z6628 u104 104),Z2553,Z2553⟩,⟨Z3262,(R Z7809 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u82 Z1018 82),Z4544,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1892 101),(R Z5548 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2695,(R Z6861 u104 104),Z2695,Z2695⟩,Z3441⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3763,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1332 u10 10) u18 18),(R (R Z4795 u8 8) u56 56),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R u44 Z2229 44),Z6008,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2937 121),Z7356,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4023 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1511,(R Z5063 u36 36),Z1511,Z1511⟩,⟨Z2420,Z6520,Z2420,Z2420⟩,⟨Z3155,(R Z7733 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z790 16),Z4284,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5221,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u82 Z2585 82),Z6720,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3293,Z7840,Z3293,Z3293⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4592,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1940 101),(R Z5667 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2748 u85 85),Z6923,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R Z4680 u56 56),Z1148,Z1148⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5775 u36 36) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2800,Z6996,Z2800,Z2800⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z3835,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1388 91),(R Z4843 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),Z6068,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2973 121),Z7385,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,(R Z4108 u56 56),Z671,Z671⟩,⟨Z1540,Z5099,Z1540,Z1540⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6559,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3197,Z7762,Z3197,Z3197⟩⟩,⟨⟨(R u82 Z922 82),Z4400,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1787 u36 36),(R Z5408 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,Z6829,Z2645,Z2645⟩,Z3314⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 Z1236 88),(R Z4748 u8 8),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u44 Z2129 44),(R Z5848 u56 56),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2840,(R Z7014 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z501 74),Z3881,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1426 91),(R Z4883 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),Z6093,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7697 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z707,Z4156,Z707,Z707⟩,⟨(R u27 Z1570 27),Z5146,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),Z6600,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3232,Z7786,Z3232,Z3232⟩⟩,⟨⟨(R u91 Z979 91),Z4496,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1868 u108 108),(R Z5468 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2682,Z6847,Z2682,Z2682⟩,Z3373⟩⟩,⟨⟨⟨Z174,Z3742,Z174,Z174⟩,⟨(R u88 Z1253 88),(R Z4769 u8 8),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2207,Z5990,Z2207,Z2207⟩,⟨(R u88 Z2898 88),Z7036,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3990 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1499 u85 85),(R Z5013 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,Z6284,Z2382,Z2382⟩,⟨(R u57 Z3106 57),Z7721,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4212,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u16 Z1622 16),Z5177,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2565 u18 18),Z6659,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3268,(R Z7813 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u88 (R u82 Z1027 82) 88),(R Z4560 u36 36),(R u88 (R u82 Z1027 82) 88),(R u88 (R u82 Z1027 82) 88)⟩,⟨(R u101 Z1896 101),Z5587,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2699,Z6871,Z2699,Z2699⟩,Z3449⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3780,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z1348 82),(R (R Z4803 u8 8) u36 36),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u44 Z2236 44),Z6020,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2941 121),Z7360,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z622,(R Z4032 u8 8),Z622,Z622⟩,⟨Z1515,Z5072,Z1515,Z1515⟩,⟨Z2431,Z6524,Z2431,Z2431⟩,⟨Z3169,Z7739,Z3169,Z3169⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4300 u56 56),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5295,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2594,Z6725,Z2594,Z2594⟩,⟨Z3297,Z7845,Z3297,Z3297⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4612,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1959 37),(R Z5710 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2771,Z6928,Z2771,Z2771⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1115,Z4640,Z1115,Z1115⟩,⟨(R u37 Z1970 37),Z5737,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2780,Z6983,Z2780,Z2780⟩⟩,⟨⟨(R Z294 u66 66),Z3799,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u27 Z1364 27),(R Z4814 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6038,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2946,Z7367,Z2946,Z2946⟩⟩,⟨⟨(R Z642 u5 5),(R Z4044 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1524,Z5082,Z1524,Z1524⟩,⟨(R u44 Z2436 44),Z6536,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3178,(R Z7745 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z830,Z4322,Z830,Z830⟩,⟨(R (R Z1735 u36 36) u38 38),Z5361,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2616,Z6730,Z2616,Z2616⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1168 7),Z4700,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u57 Z2076 57),(R Z5786 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2805,(R Z7001 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3859,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1395 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z6079,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2978 121),Z7393,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z680,Z4126,Z680,Z680⟩,⟨Z1547,Z5116,Z1547,Z1547⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6568,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3202,Z7767,Z3202,Z3202⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4428,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1813,(R Z5433 u36 36),Z1813,Z1813⟩,⟨Z2656,Z6835,Z2656,Z2656⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1242 88),(R Z4755 u8 8),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2160,(R Z5853 u56 56),Z2160,Z2160⟩,⟨Z2855,Z7025,Z2855,Z2855⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3890,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1446,(R Z4893 u8 8),Z1446,Z1446⟩,⟨Z2368,Z6252,Z2368,Z2368⟩,⟨(R u44 Z3069 44),Z7703,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4174 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1585 91),(R Z5154 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2532 121),(R Z6617 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3245,Z7791,Z3245,Z3245⟩⟩,⟨⟨(R (R Z1010 u18 18) u24 24),(R Z4516 u36 36),(R (R Z1010 u18 18) u24 24),(R (R Z1010 u18 18) u24 24)⟩,⟨(R u37 Z1882 37),Z5491,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2687,Z6853,Z2687,Z2687⟩,Z3382⟩⟩,⟨⟨⟨Z186,Z3749,Z186,Z186⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4777 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2219 u108 108),(R Z5997 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2930 121),Z7348,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z565,(R Z4006 u8 8),Z565,Z565⟩,⟨Z1504,Z5022,Z1504,Z1504⟩,⟨Z2401,Z6496,Z2401,Z2401⟩,⟨(R u121 Z3136 121),Z7726,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4244,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1645,(R Z5187 u56 56),Z1645,Z1645⟩,⟨(R u82 Z2577 82),Z6678,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3277,Z7833,Z3277,Z3277⟩⟩,⟨⟨(R u88 Z1032 88),(R (R Z4574 u36 36) u56 56),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1902 101),(R Z5612 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6877,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1135 88),(R Z4659 u56 56),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z5756 u36 36),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2791,Z6988,Z2791,Z2791⟩⟩,⟨⟨(R u7 Z317 7),Z3814,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1380 91),(R Z4827 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2284 37),Z6059,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2950 57),(R Z7372 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z656,Z4052,Z656,Z656⟩,⟨Z1530,Z5086,Z1530,Z1530⟩,⟨(R u44 Z2440 44),Z6548,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3187,Z7755,Z3187,Z3187⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4352,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1760 u66 66),(R Z5377 u36 36),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2627,(R Z6771 u104 104),Z2627,Z2627⟩,Z3306⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3642,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u88 Z1229 88),(R Z4716 u56 56),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u121 Z2102 121),Z5799,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2824,Z7006,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z486 74),Z3864,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1400 27),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2336,Z6083,Z2336,Z2336⟩,⟨(R u121 Z2982 121),(R Z7689 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4142,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1551,Z5129,Z1551,Z1551⟩,⟨(R (R Z2482 u104 104) u108 108),Z6580,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3206,(R Z7773 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u27 Z945 27),Z4452,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1847,(R Z5444 u36 36),Z1847,Z1847⟩,⟨Z2675,Z6839,Z2675,Z2675⟩,Z3341⟩⟩,⟨⟨⟨Z141,Z3694,Z141,Z141⟩,⟨(R u88 Z1246 88),(R Z4759 u8 8),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R Z2164 u108 108),Z5954,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2886,Z7029,Z2886,Z2886⟩⟩,⟨⟨(R u27 Z522 27),(R Z3976 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1476,Z4905,Z1476,Z1476⟩,⟨Z2374,(R Z6262 u104 104),Z2374,Z2374⟩,⟨Z3096,(R Z7708 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u16 Z728 16),Z4184,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1592 91),Z5162,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2544,(R Z6622 u104 104),Z2544,Z2544⟩,⟨Z3258,(R Z7805 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z1014 u24 24),Z4532,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1889 101),Z5529,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2691,(R Z6858 u104 104),Z2691,Z2691⟩,Z3388⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3754,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1307,(R (R Z4789 u8 8) u36 36),Z1307,Z1307⟩,⟨(R u44 Z2224 44),Z6005,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2934 121),Z7352,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z4016 u8 8),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1508,(R Z5038 u56 56),Z1508,Z1508⟩,⟨Z2415,Z6512,Z2415,Z2415⟩,⟨(R u121 Z3144 121),Z7730,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4272,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1659,Z5210,Z1659,Z1659⟩,⟨(R u82 Z2582 82),Z6692,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨(R Z3288 u56 56),Z7837,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4580 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1937 101),Z5650,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2734 101),Z6883,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3603,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1139 82),Z4668,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z5770 u36 36) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2796,Z6992,Z2796,Z2796⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3824,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1384 91),(R Z4838 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2304 101),Z6065,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2954 57),(R Z7376 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z668,Z4092,Z668,Z668⟩,⟨Z1536,(R Z5092 u36 36),Z1536,Z1536⟩,⟨(R u16 Z2445 16),Z6556,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3194,Z7759,Z3194,Z3194⟩⟩,⟨⟨(R u82 Z916 82),Z4368,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1765,(R Z5381 u36 36),Z1765,Z1765⟩,⟨Z2641,Z6776,Z2641,Z2641⟩,Z3310⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨(R u88 Z1233 88),Z4732,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2117,(R Z5839 u56 56),Z2117,Z2117⟩,⟨Z2834,(R Z7011 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z495 74),Z3874,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1421 91),(R Z4869 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,Z6090,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7694,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4150 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1559 27),Z5137,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6592,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3210,Z7783,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z971 91),Z4472,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5462,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2679,Z6844,Z2679,Z2679⟩,Z3355⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3729,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u88 Z1250 88),(R (R Z4764 u8 8) u56 56),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u44 Z2177 44),Z5968,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u88 Z2892 88),Z7033,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3983 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1495 u85 85),Z4925,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2379,Z6274,Z2379,Z2379⟩,⟨(R Z3102 u108 108),Z7718,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u7 Z739 7),Z4198,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1603,Z5173,Z1603,Z1603⟩,⟨Z2555,Z6654,Z2555,Z2555⟩,⟨Z3264,(R Z7810 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u88 Z1021 88),Z4548,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1893 101),(R Z5550 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2696,(R Z6862 u104 104),Z2696,Z2696⟩,Z3443⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3767,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 Z1344 82),(R Z4796 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u44 Z2230 44),Z6010,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2938 121),Z7357,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4024 u8 8),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1512,Z5065,Z1512,Z1512⟩,⟨Z2427,Z6521,Z2427,Z2427⟩,⟨Z3158,Z7735,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z793 16),Z4288,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5248 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u82 Z2586 82),Z6721,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3294,Z7841,Z3294,Z3294⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4596,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1941 101),Z5690,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2753,(R Z6924 u104 104),Z2753,Z2753⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u7 Z1160 7) 21),Z4684,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5776 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2801,Z6997,Z2801,Z2801⟩⟩,⟨⟨Z406,Z3837,Z406,Z406⟩,⟨(R u91 Z1389 91),(R Z4846 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),(R Z6070 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),Z7386,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4112,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1542,Z5100,Z1542,Z1542⟩,⟨Z2449,Z6560,Z2449,Z2449⟩,⟨Z3198,Z7763,Z3198,Z3198⟩⟩,⟨⟨(R u82 Z924 82),(R Z4408 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1788 u36 36),(R Z5412 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2646,Z6830,Z2646,Z2646⟩,Z3315⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 Z1237 88),(R Z4751 u8 8),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2134,(R Z5849 u56 56),Z2134,Z2134⟩,⟨Z2841,(R Z7015 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z504 74),Z3882,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1427 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),Z6096,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7699,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4158,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1571 27),(R Z5149 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),(R Z6606 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3233,Z7787,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z980 91),(R Z4500 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5469 u36 36) u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2683,(R Z6848 u104 104),Z2683,Z2683⟩,Z3375⟩⟩,⟨⟨⟨Z175,Z3743,Z175,Z175⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4770 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2209,Z5992,Z2209,Z2209⟩,⟨(R u88 Z2900 88),Z7343,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3992 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,(R Z5014 u36 36),Z1500,Z1500⟩,⟨Z2388,Z6286,Z2388,Z2388⟩,⟨(R u57 Z3111 57),Z7722,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z4216 u36 36),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R Z1628 u24 24),Z5178,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2570,Z6660,Z2570,Z2570⟩,⟨Z3270,(R Z7814 u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u88 (R u82 Z1028 82) 88),(R Z4563 u36 36),(R u88 (R u82 Z1028 82) 88),(R u88 (R u82 Z1028 82) 88)⟩,⟨(R u101 Z1897 101),(R Z5594 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2700,Z6872,Z2700,Z2700⟩,Z3469⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3784,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4806 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u44 Z2239 44),Z6021,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2942 121),Z7361,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z628,(R (R Z4034 u8 8) u56 56),Z628,Z628⟩,⟨Z1516,Z5076,Z1516,Z1516⟩,⟨Z2432,Z6528,Z2432,Z2432⟩,⟨Z3172,Z7740,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z800 16),Z4304,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5297,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2595,Z6726,Z2595,Z2595⟩,⟨Z3298,Z7846,Z3298,Z3298⟩⟩,⟨⟨Z1095,Z4616,Z1095,Z1095⟩,⟨(R u37 Z1960 37),(R (R Z5713 u36 36) u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6929,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u82 Z1132 82) 88),Z4644,(R u88 (R u82 Z1132 82) 88),(R u88 (R u82 Z1132 82) 88)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5749 u56 56),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2781,(R Z6984 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z295 u66 66),Z3810,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u27 Z1377 27),(R (R Z4816 u8 8) u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z6040,Z2276,Z2276⟩,⟨(R u57 Z2947 57),Z7368,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4046 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1526,Z5083,Z1526,Z1526⟩,⟨Z2437,(R Z6538 u104 104),Z2437,Z2437⟩,⟨Z3180,(R Z7746 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4324,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1737 u38 38),(R Z5373 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2621,Z6768,Z2621,Z2621⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1181 88),Z4704,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u121 Z2093 121),(R Z5787 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,Z7003,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z443 65),Z3860,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1396 27),(R Z4857 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,Z6080,Z2325,Z2325⟩,⟨(R u121 Z2979 121),Z7395,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z681,Z4130,Z681,Z681⟩,⟨Z1548,Z5125,Z1548,Z1548⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6570 u104 104),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3203,(R Z7770 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z4432 u36 36),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1814,Z5436,Z1814,Z1814⟩,⟨Z2662,Z6836,Z2662,Z2662⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1243 88),(R Z4756 u8 8),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u74 Z2161 74),(R Z5857 u56 56),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2856,Z7026,Z2856,Z2856⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3891,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1447,(R (R Z4894 u8 8) u56 56),Z1447,Z1447⟩,⟨Z2369,Z6254,Z2369,Z2369⟩,⟨(R u44 Z3072 44),Z7704,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z724,(R Z4176 u56 56),Z724,Z724⟩,⟨(R u91 Z1586 91),(R Z5155 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,(R Z6618 u104 104),Z2537,Z2537⟩,⟨Z3246,Z7794,Z3246,Z3246⟩⟩,⟨⟨(R (R Z1011 u18 18) u24 24),Z4520,(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,⟨(R u37 Z1883 37),Z5492,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2688,Z6854,Z2688,Z2688⟩,Z3384⟩⟩,⟨⟨⟨Z187,Z3750,Z187,Z187⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4782 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2220 u108 108),(R Z5998 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2931 121),Z7349,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4008 u8 8),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1505,Z5026,Z1505,Z1505⟩,⟨Z2404,(R Z6502 u104 104),Z2404,Z2404⟩,⟨(R u121 Z3137 121),Z7727,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4248,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u88 Z1647 88),(R Z5188 u56 56),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2579,Z6680,Z2579,Z2579⟩,⟨Z3280,Z7834,Z3280,Z3280⟩⟩,⟨⟨(R u88 Z1033 88),(R (R Z4575 u36 36) u56 56),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u101 Z1903 101),(R Z5614 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6878,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1136 88),(R Z4660 u56 56),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1995 101),(R Z5758 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2792,Z6989,Z2792,Z2792⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3816,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1381 91),(R (R Z4828 u8 8) u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),Z6060,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2951 57),(R Z7373 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z660,Z4080,Z660,Z660⟩,⟨Z1531,Z5089,Z1531,Z1531⟩,⟨(R u44 Z2441 44),Z6550,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3188,Z7756,Z3188,Z3188⟩⟩,⟨⟨(R u82 Z911 82),(R Z4356 u56 56),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1761 u66 66),(R (R Z5378 u36 36) u56 56),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2630,Z6773,Z2630,Z2630⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1230 88),(R Z4720 u56 56),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u121 Z2106 121),(R Z5819 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2827 u56 56),Z7007,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 Z488 74),Z3866,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1401 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,Z6084,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7691,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z691,Z4144,Z691,Z691⟩,⟨Z1552,Z5131,Z1552,Z1552⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6584,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3207,(R Z7774 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u27 Z954 27),(R Z4456 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1848,Z5452,Z1848,Z1848⟩,⟨Z2676,(R Z6840 u104 104),Z2676,Z2676⟩,Z3351⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3696,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1247 88),(R Z4760 u8 8),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2170,Z5955,Z2170,Z2170⟩,⟨Z2887,Z7030,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z531 27),(R Z3978 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1477,Z4910,Z1477,Z1477⟩,⟨Z2376,(R Z6264 u104 104),Z2376,Z2376⟩,⟨(R Z3099 u108 108),(R Z7709 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u16 (R u7 Z729 7) 16),Z4188,(R u16 (R u7 Z729 7) 16),(R u16 (R u7 Z729 7) 16)⟩,⟨(R u91 Z1596 91),Z5165,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2547,(R Z6624 u104 104),Z2547,Z2547⟩,⟨Z3259,(R Z7806 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R (R Z1015 u18 18) u24 24),Z4536,(R (R Z1015 u18 18) u24 24),(R (R Z1015 u18 18) u24 24)⟩,⟨(R u101 Z1890 101),(R Z5532 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2692,(R Z6859 u104 104),Z2692,Z2692⟩,Z3390⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3756,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z4792 u8 8),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u44 Z2226 44),Z6006,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2935 121),Z7353,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4020 u8 8),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1509,Z5039,Z1509,Z1509⟩,⟨Z2417,Z6517,Z2417,Z2417⟩,⟨(R u121 Z3149 121),Z7731,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4276 u36 36),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5214,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u82 Z2583 82),Z6696,(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨(R Z3290 u56 56),Z7838,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u21 Z1046 21),(R Z4584 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1938 101),Z5661,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u101 Z2738 101),Z6921,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z1140 82),Z4672,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5771 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2797,(R Z6993 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3830,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u91 Z1385 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2307 101),Z6066,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),Z7383,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z669,Z4096,Z669,Z669⟩,⟨Z1538,Z5095,Z1538,Z1538⟩,⟨(R u44 Z2446 44),Z6557,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3195,Z7760,Z3195,Z3195⟩⟩,⟨⟨(R u82 Z918 82),Z4380,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1782,(R Z5399 u56 56),Z1782,Z1782⟩,⟨Z2642,Z6777,Z2642,Z2642⟩,Z3311⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1234 88),(R Z4734 u8 8),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u44 Z2118 44),Z5840,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2837,(R Z7012 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z497 74),Z3875,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1423 91),(R Z4871 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2350 u38 38),Z6091,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7695,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z705,(R Z4152 u36 36),Z705,Z705⟩,⟨(R u27 Z1560 27),(R Z5138 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),Z6596,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3211,Z7784,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z973 91),(R Z4476 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5464 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2680,Z6845,Z2680,Z2680⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3737,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u88 Z1251 88),(R Z4765 u8 8),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u44 Z2179 44),Z5986,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u88 Z2894 88),Z7034,(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3984 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1496,Z4988,Z1496,Z1496⟩,⟨Z2380,Z6280,Z2380,Z2380⟩,⟨(R Z3103 u108 108),Z7719,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z763,Z4206,Z763,Z763⟩,⟨Z1606,(R Z5174 u56 56),Z1606,Z1606⟩,⟨Z2558,Z6656,Z2558,Z2558⟩,⟨Z3265,(R Z7811 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u88 Z1022 88),Z4552,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1894 101),(R Z5568 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2697,Z6869,Z2697,Z2697⟩,Z3446⟩⟩,⟨⟨⟨Z247,Z3775,Z247,Z247⟩,⟨(R u74 Z1345 74),(R Z4799 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2233 44),Z6012,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2939 121),Z7358,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,(R Z4026 u8 8),Z618,Z618⟩,⟨Z1513,Z5066,Z1513,Z1513⟩,⟨Z2429,Z6522,Z2429,Z2429⟩,⟨Z3160,Z7737,Z3160,Z3160⟩⟩,⟨⟨(R u16 Z796 16),Z4290,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5270 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u82 Z2587 82),Z6722,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3295,Z7843,Z3295,Z3295⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4604,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1957 u104 104),Z5700,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2758,Z6926,Z2758,Z2758⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z4688,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z5779 u36 36) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2802,Z6998,Z2802,Z2802⟩⟩,⟨⟨(R Z429 u10 10),Z3840,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1390 91),(R Z4847 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),(R Z6072 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),Z7388,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4116,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1543,(R Z5105 u36 36),Z1543,Z1543⟩,⟨(R u16 Z2450 16),Z6562,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3199,Z7764,Z3199,Z3199⟩⟩,⟨⟨(R u82 Z927 82),Z4412,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1799,Z5428,Z1799,Z1799⟩,⟨Z2647,(R Z6831 u104 104),Z2647,Z2647⟩,Z3316⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3666,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 Z1238 88),(R Z4752 u8 8),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2148,Z5850,Z2148,Z2148⟩,⟨Z2850,Z7022,Z2850,Z2850⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3883,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1428 91),(R Z4886 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),Z6100,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3052,Z7700,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z715 74),Z4160,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1572 27),(R Z5150 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),(R Z6608 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3234,Z7788,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z982 91),Z4504,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5470 u36 36),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2684,Z6850,Z2684,Z2684⟩,Z3376⟩⟩,⟨⟨⟨Z176,Z3745,Z176,Z176⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4771 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2211,Z5993,Z2211,Z2211⟩,⟨(R u88 Z2903 88),Z7344,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3996 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,(R Z5018 u36 36),Z1501,Z1501⟩,⟨Z2389,Z6493,Z2389,Z2389⟩,⟨(R u57 Z3112 57),Z7723,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4226,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1634 88),(R Z5179 u56 56),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u82 Z2571 82),Z6662,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3271,(R Z7815 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u82 Z1029 82),(R Z4564 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1898 101),Z5596,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2703 37),Z6873,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3786,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u82 Z1351 82),(R Z4807 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u44 Z2242 44),Z6023,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2943 121),(R Z7362 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z634,(R (R Z4036 u8 8) u56 56),Z634,Z634⟩,⟨Z1517,(R Z5078 u36 36),Z1517,Z1517⟩,⟨Z2433,Z6530,Z2433,Z2433⟩,⟨Z3173,(R Z7742 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4308,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1712,(R Z5317 u36 36),Z1712,Z1712⟩,⟨Z2597,Z6727,Z2597,Z2597⟩,Z3299⟩,⟨⟨(R u21 Z1103 21),Z4624,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1961 37),(R Z5734 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6930,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u82 Z1133 82) 88),Z4652,(R u88 (R u82 Z1133 82) 88),(R u88 (R u82 Z1133 82) 88)⟩,⟨(R u37 Z1972 37),Z5750,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2784,Z6986,Z2784,Z2784⟩⟩,⟨⟨(R Z296 u66 66),Z3811,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u91 Z1378 91),(R Z4823 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),Z6057,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2948 57),Z7369,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4048 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1527,(R Z5084 u56 56),Z1527,Z1527⟩,⟨Z2438,(R Z6540 u104 104),Z2438,Z2438⟩,⟨Z3181,(R Z7747 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4328,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1750,(R Z5375 u36 36),Z1750,Z1750⟩,⟨Z2623,Z6769,Z2623,Z2623⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1183 88),Z4708,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u121 Z2096 121),Z5789,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2819,Z7004,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1398 27),(R (R Z4861 u8 8) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,Z6081,Z2329,Z2329⟩,⟨(R u121 Z2980 121),Z7396,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4132,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1549,Z5127,Z1549,Z1549⟩,⟨(R u16 Z2455 16),(R Z6572 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3204,(R Z7771 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4444,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1815,Z5441,Z1815,Z1815⟩,⟨(R (R Z2668 u36 36) u56 56),Z6837,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1244 88),(R Z4757 u8 8),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u74 Z2162 74),(R Z5863 u56 56),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2857,Z7027,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z515 27),Z3963,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u21 Z1455 21),(R (R Z4898 u8 8) u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2371,Z6256,Z2371,Z2371⟩,⟨Z3074,(R Z7706 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z725 16),Z4178,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1590 91),Z5159,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,(R Z6619 u104 104),Z2541,Z2541⟩,⟨Z3251,(R Z7803 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R (R Z1012 u18 18) u24 24),Z4524,(R (R Z1012 u18 18) u24 24),(R (R Z1012 u18 18) u24 24)⟩,⟨(R u37 Z1885 37),Z5493,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2689,Z6855,Z2689,Z2689⟩,Z3385⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3752,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4784 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2221 u108 108),(R Z5999 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2932 121),Z7350,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4010 u8 8) u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1506,Z5029,Z1506,Z1506⟩,⟨Z2406,(R Z6504 u104 104),Z2406,Z2406⟩,⟨(R u121 Z3138 121),Z7728,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4256,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u88 Z1650 88),(R Z5189 u56 56),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u82 Z2580 82),Z6689,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3283,Z7835,Z3283,Z3283⟩⟩,⟨⟨(R u88 Z1034 88),(R (R Z4576 u36 36) u56 56),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u101 Z1904 101),(R Z5634 u56 56),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2729 101),Z6881,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1137 88),Z4662,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u101 Z1996 101),(R Z5761 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2793,Z6990,Z2793,Z2793⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3817,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1382 91),(R Z4831 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),Z6062,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2952 57),(R Z7374 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z665,(R Z4084 u36 36),Z665,Z665⟩,⟨Z1532,Z5090,Z1532,Z1532⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6552,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3192,Z7757,Z3192,Z3192⟩⟩,⟨⟨(R u82 Z913 82),Z4360,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1762 u66 66),(R Z5379 u36 36),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2632,Z6774,Z2632,Z2632⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1231 88),Z4724,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u121 Z2109 121),Z5820,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2829 u56 56),Z7008,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 Z489 74),Z3868,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1402 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2342,Z6088,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7692,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4146,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1554 27),Z5135,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6588,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3208,(R Z7775 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z964 91),Z4460,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1854,(R Z5454 u36 36),Z1854,Z1854⟩,⟨Z2677,Z6842,Z2677,Z2677⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3726,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u88 Z1248 88),(R Z4761 u8 8),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u44 Z2172 44),Z5956,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u88 Z2889 88),Z7031,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u91 Z541 91),(R Z3980 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1483,(R Z4911 u36 36),Z1483,Z1483⟩,⟨Z2377,Z6270,Z2377,Z2377⟩,⟨Z3100,(R Z7710 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u16 (R u7 Z732 7) 16),Z4192,(R u16 (R u7 Z732 7) 16),(R u16 (R u7 Z732 7) 16)⟩,⟨(R u91 Z1597 91),Z5169,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2552,(R Z6626 u104 104),Z2552,Z2552⟩,⟨Z3260,(R Z7807 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u88 (R u82 Z1016 82) 88),(R Z4540 u56 56),(R u88 (R u82 Z1016 82) 88),(R u88 (R u82 Z1016 82) 88)⟩,⟨(R u101 Z1891 101),(R Z5544 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2693,(R Z6860 u104 104),Z2693,Z2693⟩,Z3401⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3757,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1330 u10 10),(R Z4794 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2227 44),Z6007,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2936 121),(R Z7354 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4022 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1510,Z5061,Z1510,Z1510⟩,⟨Z2418,Z6519,Z2418,Z2418⟩,⟨(R u121 Z3150 121),Z7732,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4280,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5215,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2584,Z6715,Z2584,Z2584⟩,⟨Z3291,Z7839,Z3291,Z3291⟩⟩,⟨⟨(R u21 Z1051 21),(R Z4588 u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1939 101),(R Z5664 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2740 101),Z6922,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R Z4678 u56 56),Z1141,Z1141⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5774 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2798,Z6995,Z2798,Z2798⟩⟩,⟨⟨(R u88 Z391 88),Z3833,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u91 Z1387 91),(R Z4842 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),Z6067,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2956 57),Z7384,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z670,Z4104,Z670,Z670⟩,⟨Z1539,Z5097,Z1539,Z1539⟩,⟨(R u44 Z2447 44),Z6558,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3196,Z7761,Z3196,Z3196⟩⟩,⟨⟨(R u82 Z920 82),(R Z4384 u36 36),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1786 u36 36),(R Z5404 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2644,Z6778,Z2644,Z2644⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1235 88),(R Z4744 u8 8),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u44 Z2128 44),(R Z5847 u56 56),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2839,(R Z7013 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u74 Z498 74),Z3879,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1424 91),(R Z4876 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2351 u38 38),Z6092,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7696,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z706,Z4154,Z706,Z706⟩,⟨(R u27 Z1565 27),Z5141,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2511,Z6598,Z2511,Z2511⟩,⟨Z3219,Z7785,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z977 91),Z4488,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1867 u104 104),(R Z5465 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2681,Z6846,Z2681,Z2681⟩,Z3372⟩⟩,⟨⟨⟨Z172,Z3739,Z172,Z172⟩,⟨(R u88 Z1252 88),(R Z4766 u8 8),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2181,Z5988,Z2181,Z2181⟩,⟨Z2896,Z7035,Z2896,Z2896⟩⟩,⟨⟨(R u91 Z550 91),(R Z3988 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1498 u85 85),Z5005,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2381,Z6282,Z2381,Z2381⟩,⟨Z3105,Z7720,Z3105,Z3105⟩⟩,⟨⟨Z766,Z4208,Z766,Z766⟩,⟨(R u16 Z1618 16),Z5175,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2563 u18 18),Z6657,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3267,(R Z7812 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u88 (R u82 Z1026 82) 88),(R Z4556 u36 36),(R u88 (R u82 Z1026 82) 88),(R u88 (R u82 Z1026 82) 88)⟩,⟨(R u101 Z1895 101),Z5569,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2698,Z6870,Z2698,Z2698⟩,Z3447⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3776,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4801 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u44 Z2235 44),Z6018,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2940 121),Z7359,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z621,(R Z4028 u8 8),Z621,Z621⟩,⟨Z1514,Z5071,Z1514,Z1514⟩,⟨Z2430,Z6523,Z2430,Z2430⟩,⟨Z3167,Z7738,Z3167,Z3167⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4292,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5292,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2588,(R Z6723 u104 104),Z2588,Z2588⟩,⟨Z3296,Z7844,Z3296,Z3296⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4608 u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1958,Z5705,Z1958,Z1958⟩,⟨Z2762,Z6927,Z2762,Z2762⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z4692,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u57 Z2067 57),(R Z5780 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2803,Z6999,Z2803,Z2803⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3841,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1392 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2317 101),Z6077,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2976 121),Z7389,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4122,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1545,Z5108,Z1545,Z1545⟩,⟨(R u16 Z2451 16),Z6564,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3200,Z7765,Z3200,Z3200⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4416,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1801,Z5431,Z1801,Z1801⟩,⟨Z2649,Z6833,Z2649,Z2649⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1240 88),(R Z4753 u8 8),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u74 Z2150 74),Z5851,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2853,Z7023,Z2853,Z2853⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3887,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1429 91),(R Z4887 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2366,Z6249,Z2366,Z2366⟩,⟨(R u44 Z3064 44),Z7701,(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨(R u74 Z716 74),Z4162,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1580 91),(R Z5152 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),(R Z6614 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3239,Z7789,Z3239,Z3239⟩⟩,⟨⟨Z985,Z4508,Z985,Z985⟩,⟨(R u37 Z1879 37),Z5481,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2685,Z6851,Z2685,Z2685⟩,Z3378⟩⟩,⟨⟨⟨Z184,Z3746,Z184,Z184⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4772 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2214,Z5995,Z2214,Z2214⟩,⟨(R Z2906 u104 104),(R Z7345 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4000 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1502,(R Z5019 u36 36),Z1502,Z1502⟩,⟨Z2392,Z6494,Z2392,Z2392⟩,⟨(R u57 Z3117 57),Z7724,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z4240 u56 56),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u88 Z1641 88),Z5180,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2573,Z6664,Z2573,Z2573⟩,⟨Z3274,(R Z7816 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u82 Z1030 82),(R Z4568 u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1899 101),Z5601,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2708 37),Z6875,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3471⟩⟩,⟨⟨⟨Z287,Z3789,Z287,Z287⟩,⟨(R u74 Z1352 74),(R Z4808 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6024,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2944 121),Z7364,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4038 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1518,Z5079,Z1518,Z1518⟩,⟨Z2434,Z6532,Z2434,Z2434⟩,⟨Z3174,(R Z7743 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4316,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5330 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2600,Z6728,Z2600,Z2600⟩,Z3300⟩,⟨⟨(R u21 Z1104 21),Z4632,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5735,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6931,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37796 ok37796)
