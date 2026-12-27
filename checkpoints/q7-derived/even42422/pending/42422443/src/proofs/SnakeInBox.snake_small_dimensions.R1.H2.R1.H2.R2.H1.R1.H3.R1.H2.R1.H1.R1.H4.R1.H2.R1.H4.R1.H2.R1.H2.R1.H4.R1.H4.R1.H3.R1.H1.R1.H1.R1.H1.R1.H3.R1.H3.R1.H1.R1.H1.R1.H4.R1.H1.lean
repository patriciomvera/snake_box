import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s25218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228217940) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 8412499009715336232988) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679499) (lf 130851279847436) (lf 1679499) (lf 1679499)) (lf 70926083956785)) (node (node (lf 9961593097067773902854) (lf 105563585773596) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131404458762415) (lf 1008898683024703528) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120868889) (lf 122056126218266) (lf 8120868889) (lf 8120868889)) (lf 141304224768237)) (node (node (lf 120407194837147) (lf 136351522422836) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 9372062987713613070400) (lf 16711622837) (lf 16711622837)) (node (lf 141302345375905) (lf 127555966140476) (lf 141302345375905) (lf 141302345375905)) (lf 3178761)) (node (node (lf 53330676293663) (lf 7084252369413516525592) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341883) (lf 127552476479496) (lf 8523341883) (lf 8523341883)) (node (lf 1049465172316979368) (lf 8781713150650979549278) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260753))) (node (node (node (lf 2483101701) (lf 1008892087766876188) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 1135017067730141212) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449747535) (lf 8707556835206096961550) (lf 7449747535) (lf 7449747535)) (lf 8121131093)) (node (node (lf 10537345171) (lf 116558836432926) (lf 10537345171) (lf 10537345171)) (node (lf 35737416605737) (lf 7822257251347178405932) (lf 35737416605737) (lf 35737416605737)) (node (lf 8389304349) (lf 129753110380576) (lf 8389304349) (lf 8389304349)) (lf 141304358985967)) (node (node (lf 2214830093) (lf 126456722931776) (lf 2214830093) (lf 2214830093)) (node (lf 1126004373065261210) (lf 9150621005030519259220) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 13134604257418583777378) (lf 130857722298476) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3162395)) (node (node (lf 123708011454621) (lf 8412490000317058220056) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862567473) (lf 8781650052977196253192) (lf 70922862567473) (lf 70922862567473)) (lf 68726792429613) (lf 3424613))) (node (node (node (lf 1188972292462395396) (lf 954868683447631936) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59927477755949) (lf 9298194926834138529820) (lf 59927477755949) (lf 59927477755949)) (node (lf 1513271053890756686) (lf 127552879132686) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443547829)) (node (node (lf 2080579607) (lf 125355600674856) (lf 2080579607) (lf 2080579607)) (node (lf 105564995944616) (lf 9298276000423524368428) (lf 105564995944616) (lf 105564995944616)) (node (lf 140202833862871) (lf 114360215797796) (lf 140202833862871) (lf 140202833862871)) (lf 70927023808625)) (node (node (lf 52229017165851) (lf 14227996756) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 1117019159479058534) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547813) (lf 114361826410556) (lf 16443547813) (lf 16443547813)) (lf 3506479)) (node (node (lf 99517413499043) (lf 9150548914451132366872) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197695665) (lf 87970325725196) (lf 141300197695665) (lf 141300197695665)) (lf 1957999) (lf 3539315))) (node (node (node (lf 221195) (lf 105563317338136) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 9297942731852075089960) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 981902380739747986) (lf 1261594) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980599003)) (node (node (lf 2214797321) (lf 98967723868206) (lf 2214797321) (lf 2214797321)) (node (lf 1564823) (lf 9298023806540972556346) (lf 1564823) (lf 1564823)) (node (lf 6510338081) (lf 130852890460196) (lf 6510338081) (lf 6510338081)) (lf 141304359002337)) (node (node (lf 122606218076311) (lf 15301738596) (lf 122606218076311) (lf 122606218076311)) (node (lf 139101174472877) (lf 6936669400828223897608) (lf 139101174472877) (lf 139101174472877)) (node (lf 66527500754985) (lf 129757942218856) (lf 66527500754985) (lf 66527500754985)) (lf 3277117)) (node (node (lf 11342766243) (lf 9150341751067296202780) (lf 11342766243) (lf 11342766243)) (node (lf 15302492360) (lf 114358605185036) (lf 15302492360) (lf 15302492360)) (lf 62129856946257) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 1138800) (lf 155655) (lf 155655)) (node (lf 89464347826477860678565896) (lf 900822190524940316) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1925339) (lf 9445669791436188024844) (lf 1925339) (lf 1925339)) (lf 958563)) (node (node (lf 113811198828687) (lf 125354795368476) (lf 113811198828687) (lf 113811198828687)) (node (lf 855780697969049742) (lf 9150611973642008690728) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 778331) (lf 140747824168986) (lf 778331) (lf 778331)) (lf 141304224653501)) (node (node (lf 8043492070650799079562) (lf 123157785346106) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416524441) (lf 1035951073020133472) (lf 12416524441) (lf 12416524441)) (node (lf 140752589553824) (lf 1818718) (lf 140752589553824) (lf 140752589553824)) (lf 3326217)) (node (node (lf 10625612834976808796184) (lf 9371648634557661675544) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575611) (lf 96766150443016) (lf 12953575611) (lf 12953575611)) (node (lf 7449976939) (lf 9445804952201567518828) (lf 7449976939) (lf 7449976939)) (lf 3178845))) (node (node (node (lf 1543577607) (lf 1144000076588236828) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 8265105201110486532124) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449731087) (lf 103363622961166) (lf 7449731087) (lf 7449731087)) (lf 8389566517)) (node (node (lf 14295474323) (lf 136350046027806) (lf 14295474323) (lf 14295474323)) (node (lf 11215908654132681343016) (lf 9371810775139363586092) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1567320846086340636) (lf 8560136014899087638560) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 141304358756543)) (node (node (lf 103914654638235) (lf 139650862661696) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 9298276022413756923988) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307766132963) (lf 114361021104176) (lf 130307766132963) (lf 130307766132963)) (lf 3178785)) (node (node (lf 1008911880453079196) (lf 7896071238244798824472) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268288241696) (lf 78074720927756) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13429788191944845590572) (lf 3211625))) (node (node (node (lf 92919001325703) (lf 1008922874092453972) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403915789) (lf 9298275991627431346204) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556937) (lf 8781650056275731136526) (lf 123709085556937) (lf 123709085556937)) (lf 13872528070710125199416)) (node (node (lf 10671562903) (lf 138549740404776) (lf 10671562903) (lf 10671562903)) (node (lf 1387172460663054372) (lf 900825490267832366) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 140202699612319) (lf 130852890460196) (lf 140202699612319) (lf 140202699612319)) (lf 70927023743041)) (node (node (lf 52228882882575) (lf 123159664394326) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187757) (lf 1135043453861691504) (lf 106115557187757) (lf 106115557187757)) (node (lf 131407277777123) (lf 130854501072956) (lf 131407277777123) (lf 131407277777123)) (lf 3326257)) (node (node (lf 125905692598437) (lf 1035911484695953432) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933595545776) (lf 8560009903114404757516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 69826572574767) (lf 3424633))) (node (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 7822284270745919422504) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14899929298) (lf 130852219371546) (lf 14899929298) (lf 14899929298)) (lf 17114816699)) (node (node (lf 88520954929289) (lf 123156980039726) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543157) (lf 9298113878533520130106) (lf 4362543157) (lf 4362543157)) (node (lf 53332689952801) (lf 8707863092075386617892) (lf 53332689952801) (lf 53332689952801)) (lf 141304358772929)) (node (node (lf 122606218043535) (lf 15435956326) (lf 122606218043535) (lf 122606218043535)) (node (lf 7084401006900703232156) (lf 8781343808202534502408) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66528037642281) (lf 140753327095916) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 11745419427) (lf 6862963500321660567580) (lf 11745419427) (lf 11745419427)) (node (lf 14027399305) (lf 130851279847436) (lf 14027399305) (lf 14027399305)) (lf 62129856913457) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 17046790270) (lf 1138823) (lf 1138823)) (node (lf 97318121824393) (lf 837755300114546716) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712333) (lf 9445777877827245113356) (lf 1712333) (lf 1712333)) (lf 2007251)) (node (node (lf 927837191354310794) (lf 138548935098396) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8781505959783715618958) (lf 9371981909726180720680) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16846151899) (lf 8781695098869074690074) (lf 16846151899) (lf 16846151899)) (lf 1153060609606910140)) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 1117018065336205412) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 2097280) (lf 15772459235) (lf 15772459235)) (lf 3260685)) (node (node (lf 10625756967207516209176) (lf 711652311524687896) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325103) (lf 122054918258696) (lf 12819325103) (lf 12819325103)) (lf 16040943843) (lf 3293533))) (node (node (node (lf 10134560903) (lf 92368305782824) (lf 10134560903) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 9371954881531346681884) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040845519) (lf 130851414065166) (lf 16040845519) (lf 16040845519)) (lf 16980582645)) (node (node (lf 14295670937) (lf 95668786282536) (lf 14295670937) (lf 14295670937)) (node (lf 97318524526761) (lf 7896161321232462676012) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332690001951) (lf 129753110380576) (lf 53332690001951) (lf 53332690001951)) (lf 1153061709118554302)) (node (node (lf 10805813389) (lf 15436677222) (lf 10805813389) (lf 10805813389)) (node (lf 68723570860085) (lf 1117015860944175200) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789605) (lf 130853695766576) (lf 15369789605) (lf 15369789605)) (lf 3326241)) (node (node (lf 15235063971) (lf 963880281621315608) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744817) (lf 6936669403027247153164) (lf 141300197744817) (lf 141300197744817)) (lf 139104127590573) (lf 3309933))) (node (node (node (lf 92369178402950) (lf 1117015862219309152) (lf 92369178402950) (lf 92369178402950)) (node (lf 130304007577765) (lf 954849989938020382) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329751244) (lf 8560009910810986151962) (lf 123159329751244) (lf 123159329751244)) (lf 136905574121656)) (node (node (lf 14429642899) (lf 105564659515436) (lf 14429642899) (lf 14429642899)) (node (lf 12685058213) (lf 9372080992216517935150) (lf 12685058213) (lf 12685058213)) (node (lf 9371954918371161194654) (lf 8781442902787499622436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889525345)) (node (node (lf 105014166282395) (lf 139652339056726) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021045) (lf 76974940848136) (lf 139100906021045) (lf 139100906021045)) (node (lf 130857454854310) (lf 127557308317776) (lf 130857454854310) (lf 130857454854310)) (lf 3359031)) (node (node (lf 1026915284316102818) (lf 711654510547943452) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 9445602263833815416992) (lf 6936714439023520940044) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 140203773485231) (lf 3187075))) (node (node (node (lf 9887652997285959254020) (lf 138548666662936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 109962437984296) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510272597) (lf 8191147086930162090010) (lf 6510272597) (lf 6510272597)) (lf 2072701)) (node (node (lf 101715631349897) (lf 136351119769646) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543129) (lf 1135009369001164858) (lf 4362543129) (lf 4362543129)) (node (lf 8657838161) (lf 114361021104176) (lf 8657838161) (lf 8657838161)) (lf 141303956119745)) (node (node (lf 8191210140627843104918) (lf 16643981424) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808193998979228) (lf 8191093033839028895752) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608659625) (lf 9445732879214366670928) (lf 128108608659625) (lf 128108608659625)) (lf 3162443)) (node (node (lf 15503515783) (lf 8412490002516081475612) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 103363488743436) (lf 745551) (lf 745551)) (lf 62129722695761) (lf 10470121500)))) (node (node (node (node (lf 1335435) (lf 837755301926486044) (lf 1335435) (lf 1335435)) (node (lf 97318121808009) (lf 8265006121918684200988) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679501) (lf 84671925010446) (lf 1679501) (lf 1679501)) (lf 137455329886418)) (node (node (lf 1269907) (lf 98966650126366) (lf 1269907) (lf 1269907)) (node (lf 62125695688749) (lf 6862999537914772619308) (lf 62125695688749) (lf 62125695688749)) (node (lf 1126021967331868826) (lf 90170691190816) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 70927023726687)) (node (node (lf 33537051025421) (lf 116561118134336) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 8265105231896812109908) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772442787) (lf 130856782774366) (lf 15772442787) (lf 15772442787)) (lf 3211535)) (node (node (lf 106113677910169) (lf 756688307798474776) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325167) (lf 140746616209416) (lf 17114325167) (lf 17114325167)) (lf 68727060930667) (lf 3342687))) (node (node (node (lf 747680011046158471) (lf 1135001673426501676) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 33538393350181) (lf 9298185919634883772444) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 8707655914397899292686) (lf 1712209) (lf 1712209)) (lf 16980549861)) (node (node (lf 116560313385106) (lf 13423149096) (lf 116560313385106) (lf 116560313385106)) (node (lf 864788446912544936) (lf 9371900847131911159852) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105785658228184424664121374) (lf 9445777888822361391136) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2105473)) (node (node (lf 846764701413228684) (lf 17047289982) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221977645) (lf 9298194966416557129828) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443580645) (lf 8707863098672456384560) (lf 16443580645) (lf 16443580645)) (lf 3424553)) (node (node (lf 55528894308389) (lf 7896161310237346398232) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557105825) (lf 8559982881516640485388) (lf 106115557105825) (lf 106115557105825)) (lf 1067481769849749676) (lf 3375473))) (node (node (node (lf 109962438312073) (lf 1144052853146370172) (lf 109962438312073) (lf 109962438312073)) (node (lf 103915460010125) (lf 9372080983420424912926) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 7674584209669826576410) (lf 14698586323) (lf 14698586323)) (lf 8389615675)) (node (node (lf 7895918115861830975622) (lf 11543642156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 9298023803242437673012) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 114360215797796) (lf 1843297) (lf 1843297)) (lf 70926621089857)) (node (node (lf 105014166282383) (lf 136354475212896) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138605) (lf 8781280757807751200776) (lf 106115557138605) (lf 106115557138605)) (node (lf 66527500755045) (lf 127558247841886) (lf 66527500755045) (lf 66527500755045)) (lf 3359035)) (node (node (lf 1368103) (lf 900812294920142876) (lf 1368103) (lf 1368103)) (node (lf 15369674953) (lf 8781388846397831544844) (lf 15369674953) (lf 15369674953)) (lf 1144045712696787118) (lf 3416479))) (node (node (node (lf 918828892453707914) (lf 94568469331996) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 91277957943850287122137102) (lf 9298113868637915480104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510272537) (lf 103364428267546) (lf 6510272537) (lf 6510272537)) (lf 8658067517)) (node (node (lf 85232590831888008332066826) (lf 105565196386356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 109964048597056) (lf 8120639513) (lf 8120639513)) (node (lf 6510223393) (lf 140749300564016) (lf 6510223393) (lf 6510223393)) (lf 1157564758855778496)) (node (node (lf 18144022470681) (lf 139654620758136) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592287) (lf 103363220307976) (lf 4362592287) (lf 4362592287)) (node (lf 136904835899593) (lf 8781713142954398154832) (lf 136904835899593) (lf 136904835899593)) (lf 3342667)) (node (node (lf 57727112241161) (lf 9297933718055750565916) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519692063621130) (lf 114358605185036) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 62129722499121) (lf 12080734260))))) (node (node (node (node (node (lf 155653) (lf 14362435670) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 783712104586002460) (lf 57728185999369) (lf 57728185999369)) (node (lf 1794255) (lf 140746884644876) (lf 1794255) (lf 1794255)) (lf 111225898279995991999184944)) (node (node (lf 9961593105863866925062) (lf 13423050780) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403519221903) (lf 9150593959243499175976) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120967193) (lf 127553684439066) (lf 8120967193) (lf 8120967193)) (lf 139105067180221)) (node (node (lf 120409073885339) (lf 138550545711156) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526441) (lf 116561655234644) (lf 12953526441) (lf 12953526441)) (node (lf 140752589668560) (lf 129754989428796) (lf 140752589668560) (lf 140752589668560)) (lf 3211529)) (node (node (lf 35736342732825) (lf 8486204919017992585240) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228243487) (lf 129751499767816) (lf 4228243487) (lf 4228243487)) (node (lf 1117020816129196200) (lf 8781713156148537688168) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3293521))) (node (node (node (lf 2483134469) (lf 85771236016156) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222793) (lf 8412670146501176623132) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436465167) (lf 8781343811501069385742) (lf 5436465167) (lf 5436465167)) (lf 8121131061)) (node (node (lf 12147957907) (lf 117658348077086) (lf 12147957907) (lf 12147957907)) (node (lf 62125695672361) (lf 9297996777246626889772) (lf 62125695672361) (lf 62125695672361)) (node (lf 1567320846489043028) (lf 140748226822176) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 141304358985919)) (node (node (lf 4093911069) (lf 12885819456) (lf 4093911069) (lf 4093911069)) (node (lf 137451571470490) (lf 1117009263874408532) (lf 137451571470490) (lf 137451571470490)) (node (lf 107598678076773038304280612) (lf 140753327095916) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195163)) (node (node (lf 123708011454617) (lf 774702706307989528) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567457) (lf 8707908112678497615880) (lf 70922862567457) (lf 70922862567457)) (lf 13429788193594314408036) (lf 3408231))) (node (node (node (lf 9740061028098481635332) (lf 1008911878976176192) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 1116978477548830748) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513271053890756686) (lf 129751902421006) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443416757)) (node (node (lf 5838675991) (lf 126455112319016) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 9372062976718496792620) (lf 1482805) (lf 1482805)) (node (lf 123710025162911) (lf 122056797306916) (lf 123710025162911) (lf 123710025162911)) (lf 70927023808609)) (node (node (lf 52229017165839) (lf 136353669906516) (lf 52229017165839) (lf 52229017165839)) (node (lf 95509714830349899919622172) (lf 1135033558256975974) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9003074085041039229092) (lf 122058407919676) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178801)) (node (node (lf 125905692565667) (lf 9150593950447406153752) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695649) (lf 6493974566855176880140) (lf 141300197695649) (lf 141300197695649)) (lf 69826572574827) (lf 3252619))) (node (node (node (lf 1155211) (lf 13423018008) (lf 1155211) (lf 1155211)) (node (lf 1062952877965025444) (lf 810740299420041256) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1744981) (lf 122056126218266) (lf 1744981) (lf 1744981)) (lf 16980598971)) (node (node (lf 3825410057) (lf 102266258800686) (lf 3825410057) (lf 3825410057)) (node (lf 1368215) (lf 1135017069743407162) (lf 1368215) (lf 1368215)) (node (lf 6510338129) (lf 140748495257636) (lf 6510338129) (lf 6510338129)) (lf 141304359002305)) (node (node (lf 105014032031887) (lf 136354743648356) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472861) (lf 84671522357256) (lf 139101174472861) (lf 139101174472861)) (node (lf 66528037642341) (lf 130857453863016) (lf 66528037642341) (lf 66528037642341)) (lf 3309885)) (node (node (lf 11745435815) (lf 9297915703657241051164) (lf 11745435815) (lf 11745435815)) (node (lf 15302557896) (lf 122055186694156) (lf 15302557896) (lf 15302557896)) (lf 62129856946225) (lf 3383707)))) (node (node (node (node (lf 286727) (lf 917571) (lf 286727) (lf 286727)) (node (lf 97318121824421) (lf 7822257242551085383708) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794187) (lf 8707863078881247084556) (lf 1794187) (lf 1794187)) (lf 1666398940121808978)) (node (node (lf 783713206178758790) (lf 126454307012636) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176731410598) (lf 1035920280788975656) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 745499) (lf 8560226083593100328986) (lf 745499) (lf 745499)) (lf 139104664527037)) (node (node (lf 8043618172539944263818) (lf 125356808634426) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622825) (lf 1117015866312949856) (lf 16711622825) (lf 16711622825)) (node (lf 1859683) (lf 1900648) (lf 1859683) (lf 1859683)) (lf 3178765)) (node (node (lf 10625756950164884652056) (lf 6862900447727854010392) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 103363220307976) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 3195229))) (node (node (node (lf 2617319431) (lf 1134993976845107230) (lf 2617319431) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 9371909845535072895004) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14966989007) (lf 1163278) (lf 14966989007) (lf 14966989007)) (lf 7852564565)) (node (node (lf 14295670931) (lf 138549069316126) (lf 14295670931) (lf 14295670931)) (node (lf 11216124826914795126824) (lf 1026930677746794540) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1567320846488993820) (lf 8781496943784004911136) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 140204578824415)) (node (node (lf 10537361549) (lf 14362935382) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026797) (lf 9372062998708729348180) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241507) (lf 122057602613296) (lf 15638241507) (lf 15638241507)) (lf 3211553)) (node (node (lf 1008911880453079192) (lf 8486367048604578218008) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228421268019740704) (lf 78074720927756) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 13429788193594314358828) (lf 3178861))) (node (node (node (lf 110511187370119) (lf 1117009265149542484) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723149) (lf 9372062967922403770396) (lf 59927477723149) (lf 59927477723149)) (node (lf 1008921229322191048) (lf 87971265249306) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 140754200461544)) (node (node (lf 10268893319) (lf 139649252048936) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447589) (lf 9150539919346505515054) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699579551) (lf 96768029491236) (lf 140202699579551) (lf 140202699579551)) (lf 70927023611969)) (node (node (lf 52231030431759) (lf 126458199326806) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557187741) (lf 1144050653250650224) (lf 106115557187741) (lf 106115557187741)) (node (lf 130857454854370) (lf 140750105870396) (lf 130857454854370) (lf 130857454854370)) (lf 3391797)) (node (node (lf 125906229469349) (lf 7895918118056491204636) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595545760) (lf 8781370831999322030092) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 69826438291503) (lf 3449251))) (node (node (node (lf 1206980094170578948) (lf 126454038577176) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8707709976289488437388) (lf 7896071247040891846696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122060220809366) (lf 6936768489915630878746) (lf 122060220809366) (lf 122060220809366)) (lf 16846250171)) (node (node (lf 10805780617) (lf 125356003328046) (lf 10805780617) (lf 10805780617)) (node (lf 3825639465) (lf 8486529196882861523002) (lf 3825639465) (lf 3825639465)) (node (lf 794705) (lf 9445795905419894161444) (lf 794705) (lf 794705)) (lf 141304224751841)) (node (node (lf 122608365592719) (lf 136354877866086) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697964) (lf 90169080578056) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13282196226605860028456) (lf 140753461313646) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3440961)) (node (node (lf 15503515811) (lf 900814493943431196) (lf 15503515811) (lf 15503515811)) (node (lf 15638012041) (lf 96766418878476) (lf 15638012041) (lf 15638012041)) (lf 70926084202577) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 702645114081869848) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 9150422815860589019164) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906513101) (lf 8781713105571002810380) (lf 15906513101) (lf 15906513101)) (lf 2056419)) (node (node (lf 7600842271574514024582) (lf 139648446742556) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176664227982) (lf 1116985074618597416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967070875) (lf 8781713113267584204826) (lf 14967070875) (lf 14967070875)) (lf 1139548161054703804)) (node (node (lf 18143888236557) (lf 138550948364346) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414197357364871227) (lf 136352864600176) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 15369789603) (lf 127557308317776) (lf 15369789603) (lf 15369789603)) (lf 3293453)) (node (node (lf 88521357631641) (lf 9371657641756916432920) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325087) (lf 127552476479496) (lf 12819325087) (lf 12819325087)) (lf 16846282987) (lf 3342685))) (node (node (node (lf 11208302727) (lf 783720902490964012) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034123400) (lf 8486529180390187106332) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972559) (lf 6936768483318561112078) (lf 14966972559) (lf 14966972559)) (lf 16712114405)) (node (node (lf 14295670941) (lf 98967321215016) (lf 14295670941) (lf 14295670941)) (node (lf 106114751783085) (lf 8265096202707324796972) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701855) (lf 140748226822176) (lf 69825498701855) (lf 69825498701855)) (lf 1153061709118423230)) (node (node (lf 12684894365) (lf 1638512) (lf 12684894365) (lf 12684894365)) (node (lf 33539064438813) (lf 1135030259722092640) (lf 33539064438813) (lf 33539064438813)) (node (lf 134706081112293) (lf 8560226095687728234544) (lf 134706081112293) (lf 134706081112293)) (lf 3195173)) (node (node (lf 124255955353763) (lf 1008916277895102488) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197744801) (lf 84671790792716) (lf 141300197744801) (lf 141300197744801)) (lf 139104127393965) (lf 3342701))) (node (node (node (lf 109961364447366) (lf 1135030260728823904) (lf 109961364447366) (lf 109961364447366)) (node (lf 103915728511117) (lf 9298113863140357341214) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329751240) (lf 8707583863400931000346) (lf 123159329751240) (lf 123159329751240)) (lf 140754200363192)) (node (node (lf 10671546503) (lf 13423181868) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460773) (lf 7084387492795500675124) (lf 134702859460773) (lf 134702859460773)) (node (lf 9371954918371161129118) (lf 103365099356196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889525313)) (node (node (lf 122606352326811) (lf 125359358771296) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399599773) (lf 7674476113383164837896) (lf 103916399599773) (lf 103916399599773)) (node (lf 130857387704486) (lf 129756331606096) (lf 130857387704486) (lf 130857387704486)) (lf 3424567)) (node (node (lf 1026919682362613922) (lf 9371657643955939688476) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 680003) (lf 90169349013516) (lf 680003) (lf 680003)) (lf 1144045712696983758) (lf 3219847))) (node (node (node (lf 94568470126730) (lf 139648178307096) (lf 94568470126730) (lf 94568470126730)) (node (lf 61026049777679) (lf 1117002670025932840) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120885333) (lf 8560081968405024210970) (lf 8120885333) (lf 8120885333)) (lf 8389615725)) (node (node (lf 828750302635278472) (lf 138550143057966) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120705081) (lf 9298276008120105762874) (lf 8120705081) (lf 8120705081)) (node (lf 6510223393) (lf 122057602613296) (lf 6510223393) (lf 6510223393)) (lf 1157564759124410592)) (node (node (lf 8191210140627843104910) (lf 16912449648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 8707601867903835865096) (lf 1564735) (lf 1564735)) (node (lf 136904835915977) (lf 8707908152260916215888) (lf 136904835915977) (lf 136904835915977)) (lf 3195211)) (node (node (lf 8486285992611741450374) (lf 8486276978811053899804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 8560136003903971360780) (lf 876623) (lf 876623)) (lf 62129722695729) (lf 10604339230)))) (node (node (node (node (lf 1335443) (lf 109961632899100) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 1026930676673052700) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480269) (lf 6493947546356924235790) (lf 15906480269) (lf 15906480269)) (lf 2007157)) (node (node (lf 1728659) (lf 102265185058846) (lf 1728659) (lf 1728659)) (node (lf 35737416622121) (lf 7084360466799689891884) (lf 35737416622121) (lf 35737416622121)) (node (lf 8389402709) (lf 96767761055776) (lf 8389402709) (lf 8389402709)) (lf 14093889002893577404478)) (node (node (lf 1946378253) (lf 117660629778496) (lf 1946378253) (lf 1946378253)) (node (lf 138001394393243) (lf 9150548947436481200212) (lf 138001394393243) (lf 138001394393243)) (node (lf 1053968771944571042) (lf 140752387571806) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3244303)) (node (node (lf 123705863954585) (lf 7822194189957278826520) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325151) (lf 8191291192222633558024) (lf 17114325151) (lf 17114325151)) (lf 68727060930661) (lf 3514795))) (node (node (node (lf 1122313) (lf 95666840666158) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 9371972895929856196636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271053890756686) (lf 103363622961166) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980549845)) (node (node (lf 116560313417874) (lf 116559507521576) (lf 116560313417874) (lf 116560313417874)) (node (lf 97318457409704) (lf 9150548925446248644652) (lf 97318457409704) (lf 97318457409704)) (node (lf 123710025195735) (lf 96768029491236) (lf 123710025195735) (lf 123710025195735)) (lf 70927023841401)) (node (node (lf 1302559) (lf 117661971955796) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 9371981942711529554020) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241445) (lf 8781650074967428808752) (lf 15638241445) (lf 15638241445)) (lf 3457321)) (node (node (lf 88255274378863047984037892) (lf 8265096191712208519192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728433) (lf 8707556834106585333772) (lf 141300197728433) (lf 141300197728433)) (lf 1135037413930401964) (lf 3441009))) (node (node (node (lf 1138699) (lf 85772107743256) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 7822194198753371848744) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698602707) (lf 8707601877799440515098) (lf 14698602707) (lf 14698602707)) (lf 8523833403)) (node (node (lf 1253401) (lf 136350985551916) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 1026919678603984948) (lf 1515687) (lf 1515687)) (node (lf 794719) (lf 122056797306916) (lf 794719) (lf 794719)) (lf 70926620958785)) (node (node (lf 122606352326799) (lf 138553498501216) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138589) (lf 9445363544462503018504) (lf 106115557138589) (lf 106115557138589)) (node (lf 57731273498665) (lf 129757271130206) (lf 57731273498665) (lf 57731273498665)) (lf 3391803)) (node (node (lf 3154452519) (lf 8412471988117571960860) (lf 3154452519) (lf 3154452519)) (node (lf 15369674957) (lf 96766418878476) (lf 15369674957) (lf 15369674957)) (lf 1144045712428351662) (lf 3441021))) (node (node (node (lf 1171471) (lf 95667980976156) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 9371900844932887904296) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120885273) (lf 8560136011600552755226) (lf 8120885273) (lf 8120885273)) (lf 8389566573)) (node (node (lf 85232590957988797898440714) (lf 125356405981236) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526453) (lf 9150620994035402981440) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490641) (lf 1540156) (lf 141302345490641) (lf 141302345490641)) (lf 1157563659344150720)) (node (node (lf 35736342749213) (lf 139654889193596) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523358271) (lf 1114120) (lf 8523358271) (lf 8523358271)) (node (lf 136904835899561) (lf 8707908159957497610334) (lf 136904835899561) (lf 136904835899561)) (lf 3178833)) (node (node (lf 26940786647049) (lf 9371720694350722990108) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695949) (lf 122055186694156) (lf 1695949) (lf 1695949)) (lf 70926084153425) (lf 12483387450))))) (node (node (node (node (node (lf 548869) (lf 15033524320) (lf 548869) (lf 548869)) (node (lf 89464347826477860678582308) (lf 9150368772665060474908) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925327) (lf 8560226075896518934540) (lf 1925327) (lf 1925327)) (lf 111225898279995991730552880)) (node (node (lf 9961593105864873598986) (lf 116558702215196) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131403384938639) (lf 8486529186987256873000) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248956256280) (lf 129752707727386) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 141304224719085)) (node (node (lf 120409073901723) (lf 139650057355316) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 1008923977697722454) (lf 12953526425) (lf 12953526425)) (node (lf 123709957996704) (lf 140750105870396) (lf 123709957996704) (lf 123709957996704)) (lf 3227913)) (node (node (lf 53330676293661) (lf 702645112269930520) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341871) (lf 130851011411976) (lf 8523341871) (lf 8523341871)) (node (lf 1117020815994978472) (lf 9445795942803289505896) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342673))) (node (node (node (lf 1105927) (lf 1116978478823964700) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 9150539909450900865052) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449862223) (lf 87970459942926) (lf 7449862223) (lf 7449862223)) (lf 8389566565)) (node (node (lf 14295441555) (lf 123155906297886) (lf 14295441555) (lf 14295441555)) (node (lf 62126769446957) (lf 9150449846254446313516) (lf 62126769446957) (lf 62126769446957)) (node (lf 1567305452923551772) (lf 8707655924293503942688) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 141304358887647)) (node (node (lf 4093878285) (lf 136352327729216) (lf 4093878285) (lf 4093878285)) (node (lf 137451705688218) (lf 1135023662652325972) (lf 137451705688218) (lf 137451705688218)) (node (lf 13134568226422340206628) (lf 8191201142220318539824) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3277083)) (node (node (lf 864779649745649816) (lf 9150359763266782461976) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862469153) (lf 8781713103371979554824) (lf 70922862469153) (lf 70922862469153)) (lf 13429734148749317144620) (lf 3424615))) (node (node (node (lf 1188972293469052934) (lf 1116998270033264704) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 33538124849165) (lf 1134992876326748188) (lf 33538124849165) (lf 33538124849165)) (node (lf 184725470445649) (lf 130851414065166) (lf 184725470445649) (lf 184725470445649)) (lf 2039929)) (node (node (lf 5838725143) (lf 11275206696) (lf 5838725143) (lf 5838725143)) (node (lf 11363716799950966136868) (lf 9372080991117006307372) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 140202833862863) (lf 127554355527716) (lf 140202833862863) (lf 140202833862863)) (lf 70927023808577)) (node (node (lf 52228882915351) (lf 138552693194836) (lf 52228882915351) (lf 52228882915351)) (node (lf 95509714830349899516968988) (lf 9298276032309361573990) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13208364209916567371814) (lf 127555966140476) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3211569)) (node (node (lf 125906229436579) (lf 8486529178191163850776) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197630113) (lf 6936696424625011425292) (lf 141300197630113) (lf 141300197630113)) (lf 69826572574823) (lf 3375481))) (node (node (node (lf 1171595) (lf 116558433779736) (lf 1171595) (lf 1171595)) (node (lf 1062946280693858444) (lf 7822257249148155150376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1745107) (lf 127553684439066) (lf 1745107) (lf 1745107)) (lf 17114816747)) (node (node (lf 10805780631) (lf 105564793733166) (lf 10805780631) (lf 10805780631)) (node (lf 104465954029718) (lf 954865383100809274) (lf 104465954029718) (lf 104465954029718)) (node (lf 8657838175) (lf 8707800041680603316260) (lf 8657838175) (lf 8657838175)) (lf 141304358969569)) (node (node (lf 122606218076303) (lf 138553766936676) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971885) (lf 8191047997842755108872) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129454227497) (lf 140753058660456) (lf 62129454227497) (lf 62129454227497)) (lf 3350935)) (node (node (lf 11342766215) (lf 9371702679952213475356) (lf 11342766215) (lf 11342766215)) (node (lf 15302557900) (lf 127552744914956) (lf 15302557900) (lf 15302557900)) (lf 70926084202601) (lf 3408255)))) (node (node (node (node (lf 548871) (lf 16644137080) (lf 548871) (lf 548871)) (node (lf 92919941079177) (lf 8264979100320919928860) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925259) (lf 8781650055176219508748) (lf 1925259) (lf 1925259)) (lf 2056437)) (node (node (lf 927828394254614662) (lf 10469900316) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1071953480082833550) (lf 9150620980841263448104) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376087579) (lf 8707800036183045177370) (lf 6376087579) (lf 6376087579)) (lf 1153060609606975724)) (node (node (lf 8043618171440365453450) (lf 126456320278586) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622809) (lf 1035953272043389028) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 1933420) (lf 6913040483) (lf 6913040483)) (lf 3195149)) (node (node (lf 10625756967207516225564) (lf 7084261376612771282968) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575583) (lf 8191201120230085984264) (lf 12953575583) (lf 12953575583)) (lf 15906726115) (lf 3244381))) (node (node (node (lf 1543626759) (lf 774711504212951080) (lf 1543626759) (lf 1543626759)) (node (lf 8560118009301034123428) (lf 1008892085954936860) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040730831) (lf 114358739402766) (lf 16040730831) (lf 16040730831)) (lf 7852564533)) (node (node (lf 12147990681) (lf 139648580960286) (lf 12147990681) (lf 12147990681)) (node (lf 11216124835161333678124) (lf 109962706419756) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1826911) (lf 114359947362336) (lf 1826911) (lf 1826911)) (lf 140203773386943)) (node (node (lf 12684861595) (lf 15034024032) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311931) (lf 9372081013107238862932) (lf 68723839311931) (lf 68723839311931)) (node (lf 128108474425509) (lf 127555160834096) (lf 128108474425509) (lf 128108474425509)) (lf 3277089)) (node (node (lf 1008911880453062808) (lf 864774698855563288) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744829) (lf 84671790792716) (lf 141300197744829) (lf 141300197744829)) (lf 130307900350637) (lf 3195245))) (node (node (node (lf 110512261111943) (lf 1135023663659057236) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915728511141) (lf 9372080982320913285148) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322191048) (lf 6936696432321592819738) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1153058410180968632)) (node (node (lf 14429659287) (lf 95669054717996) (lf 14429659287) (lf 14429659287)) (node (lf 12685090997) (lf 1008901981559586862) (lf 12685090997) (lf 12685090997)) (node (lf 9371954918371161194702) (lf 7674638258362913259556) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590897)) (node (node (lf 86441664369572614550798358) (lf 14362214486) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472891) (lf 1144052852273938544) (lf 139101174472891) (lf 139101174472891)) (node (lf 1071984270166999206) (lf 8781695117560772362300) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3424565)) (node (node (lf 125906229502117) (lf 8264852999531353325596) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595480224) (lf 9445453618654073847820) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 110620845065368920025317422) (lf 3473785))) (node (node (node (lf 1206988890263601156) (lf 10201464856) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1433647) (lf 9150449844055423057960) (lf 1433647) (lf 1433647)) (node (lf 14430126230) (lf 96767358402586) (lf 14430126230) (lf 14430126230)) (lf 16846119099)) (node (node (lf 12416458905) (lf 126455514972206) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 9150620990736868098106) (lf 8120639541) (lf 8120639541)) (node (lf 1056865) (lf 103365904662576) (lf 1056865) (lf 1056865)) (lf 141304224751809)) (node (node (lf 7010483411371519295630) (lf 138553901154406) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697948) (lf 6493992579054663139336) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136904835916005) (lf 8560289163674697580624) (lf 136904835916005) (lf 136904835916005)) (lf 3522881)) (node (node (lf 11745419399) (lf 7822194192156302082076) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035209) (lf 7674638245168773726220) (lf 128107132035209) (lf 128107132035209)) (lf 62129856716849) (lf 3309953)))) (node (node (node (node (lf 1335431) (lf 756690508633669660) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 9297996768450533867548) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432077) (lf 9445795892225754628108) (lf 14027432077) (lf 14027432077)) (lf 2056403)) (node (node (lf 1204243) (lf 94568603549726) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1134999473396514856) (lf 1450033) (lf 1450033)) (node (lf 14698569883) (lf 9445804907121590779930) (lf 14698569883) (lf 14698569883)) (lf 1153060609204256956)) (node (node (lf 33537319477275) (lf 139650460008506) (lf 33537319477275) (lf 33537319477275)) (node (lf 11585104751533025091610) (lf 138551887888496) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 15772475619) (lf 129756331606096) (lf 15772475619) (lf 15772475619)) (lf 3326221)) (node (node (lf 106113677910173) (lf 8412471985918548705304) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325179) (lf 129751499767816) (lf 17114325179) (lf 17114325179)) (lf 1126030764565946594) (lf 3162463))) (node (node (node (lf 10134610055) (lf 837764098019508268) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 1026906484464451612) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16040714383) (lf 96766553096206) (lf 16040714383) (lf 16040714383)) (lf 16712114389)) (node (node (lf 98966516727954) (lf 102265856147496) (lf 98966516727954) (lf 98966516727954)) (node (lf 106114751783081) (lf 9150539918246993887276) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825364418591) (lf 8781650066171335786528) (lf 69825364418591) (lf 69825364418591)) (lf 1153061708313116862)) (node (node (lf 103914654638221) (lf 16644636792) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860077) (lf 1035953266137808996) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906709733) (lf 8781587024572645507120) (lf 15906709733) (lf 15906709733)) (lf 3227941)) (node (node (lf 1351717) (lf 1117002668952191000) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 7674539165976971395084) (lf 106115557171377) (lf 106115557171377)) (lf 1135037413930598604) (lf 3285391))) (node (node (node (lf 109962438189190) (lf 1144037459983581280) (lf 109962438189190) (lf 109962438189190)) (node (lf 130304812916909) (lf 9298194927933650157598) (lf 130304812916909) (lf 130304812916909)) (node (lf 123159329734856) (lf 6493992588950267789338) (lf 123159329734856) (lf 123159329734856)) (lf 2056315)) (node (node (lf 14429708439) (lf 125355869110316) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675520925860) (lf 837768494254080052) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9371954918370892693662) (lf 8707709969688055742500) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889394241)) (node (node (lf 88521357582479) (lf 126458870415456) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021037) (lf 8559919828922833928200) (lf 139100906021037) (lf 139100906021037)) (node (lf 1908841) (lf 130855843250256) (lf 1908841) (lf 1908841)) (lf 3473719)) (node (node (lf 1026919682631049378) (lf 6346436651858344083484) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 811075) (lf 7674584201973245181964) (lf 811075) (lf 811075)) (lf 1144045712696983726) (lf 3375485))) (node (node (node (lf 112160656171146) (lf 86871887822876) (lf 112160656171146) (lf 112160656171146)) (node (lf 61027123585039) (lf 8486457129393218813992) (lf 61027123585039) (lf 61027123585039)) (node (lf 5839167513) (lf 8707655920994969059354) (lf 5839167513) (lf 5839167513)) (lf 8658067565)) (node (node (lf 1269787) (lf 139649654702126) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 9372062984415078187066) (lf 3825541145) (lf 3825541145)) (node (lf 8657838113) (lf 129754184122416) (lf 8657838113) (lf 8657838113)) (lf 1157564759124410560)) (node (node (lf 8191210140627843072142) (lf 17046683760) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592315) (lf 8781388844198808289288) (lf 4362592315) (lf 4362592315)) (node (lf 136904835915945) (lf 8781695128555888640080) (lf 136904835915945) (lf 136904835915945)) (lf 3260747)) (node (node (lf 1384489) (lf 774704905331245084) (lf 1384489) (lf 1384489)) (node (lf 647179) (lf 8707709956493916209164) (lf 647179) (lf 647179)) (lf 70926084186193) (lf 11275427880)))) (node (node (node (node (lf 89070240874630) (lf 954848892238331932) (lf 89070240874630) (lf 89070240874630)) (node (lf 101716168319113) (lf 109961632677916) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 6936669404126758780942) (lf 1695823) (lf 1695823)) (lf 8389599349)) (node (node (lf 14161207443) (lf 105563719991326) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688745) (lf 9297969755648862617644) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510256157) (lf 1310752) (lf 6510256157) (lf 6510256157)) (lf 14093889002893577273406)) (node (node (lf 4093878299) (lf 123158187999296) (lf 4093878299) (lf 4093878299)) (node (lf 104466222637210) (lf 9150593983432754987092) (lf 104466222637210) (lf 104466222637210)) (node (lf 1876069) (lf 129757942218856) (lf 1876069) (lf 1876069)) (lf 3260687)) (node (node (lf 123708011454623) (lf 7895981166252251250712) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 8707800026287440527368) (lf 1581121) (lf 1581121)) (lf 62129722662957) (lf 3375461))) (node (node (node (lf 9740061028098481635332) (lf 954865384912748602) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416805) (lf 1035913683719208988) (lf 59926672416805) (lf 59926672416805)) (node (lf 184724396580942) (lf 114358739402766) (lf 184724396580942) (lf 184724396580942)) (lf 16980549813)) (node (node (lf 116560313417880) (lf 117659019165736) (lf 116560313417880) (lf 116560313417880)) (node (lf 105564995961004) (lf 9150593961442522431532) (lf 105564995961004) (lf 105564995961004)) (node (lf 140202833862875) (lf 103365099356196) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841393)) (node (node (lf 18144022454287) (lf 123159530176596) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311917) (lf 1117018059967430756) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 8707908134668730171440) (lf 16443613413) (lf 16443613413)) (lf 3359023)) (node (node (lf 95119098552483) (lf 9150539907251877609496) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197728417) (lf 8781343810401557757964) (lf 141300197728417) (lf 141300197728417)) (lf 9298226494919463764140) (lf 3457393))) (node (node (node (lf 106507) (lf 86871619387416) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 774711502401011752) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 8781388854094412939290) (lf 14430134419) (lf 14430134419)) (lf 17114833147)) (node (node (lf 18143619768329) (lf 138550008840236) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515671) (lf 1116991671688364084) (lf 1515671) (lf 1515671)) (node (lf 6510338129) (lf 127554355527716) (lf 6510338129) (lf 6510338129)) (lf 116061638501487749844697152)) (node (node (lf 122608365609119) (lf 139653010145376) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 78074452492296) (lf 139101174472885) (lf 139101174472885)) (node (lf 66528037642343) (lf 130856782774366) (lf 66528037642343) (lf 66528037642343)) (lf 3440955)) (node (node (lf 6912548903) (lf 8486258964412544385052) (lf 6912548903) (lf 6912548903)) (node (lf 125358554317000) (lf 103363488743436) (lf 125358554317000) (lf 125358554317000)) (lf 62129856946281) (lf 3473789))) (node (node (node (lf 43433863667727) (lf 98966515908636) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221927) (lf 8412724196293774934056) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967253) (lf 8781496940485470027802) (lf 8120967253) (lf 8120967253)) (lf 8389500989)) (node (node (lf 87421711769747) (lf 126455917625396) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622761) (lf 1116998268758130752) (lf 12416622761) (lf 12416622761)) (node (lf 123710025113761) (lf 114361826410556) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 35736342749209) (lf 5829873772398985314328) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341807) (lf 114358336749576) (lf 4228341807) (lf 4228341807)) (node (lf 136904835670185) (lf 8781695136252470034526) (lf 136904835670185) (lf 136904835670185)) (lf 3211601)) (node (node (lf 57727649128485) (lf 6862972507520915324956) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794253) (lf 127552744914956) (lf 1794253) (lf 1794253)) (lf 70926084153393) (lf 12886040640))))) (node (node (node (node (node (lf 90119) (lf 15301959780) (lf 90119) (lf 90119)) (node (lf 89464347826477860678582280) (lf 9297942725255005323292) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695883) (lf 8707800028486463782924) (lf 1695883) (lf 1695883)) (lf 1007733)) (node (node (lf 96217938911367) (lf 123155772080156) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 1026913081534218280) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 130852219371546) (lf 1794139) (lf 1794139)) (lf 141304224719037)) (node (node (lf 6862900449933387776138) (lf 105565599039546) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 1117010368754810966) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668512) (lf 1704016) (lf 140752589668512) (lf 140752589668512)) (lf 3260681)) (node (node (lf 53330676293657) (lf 9297861658262689251352) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341855) (lf 140746616209416) (lf 8523341855) (lf 8523341855)) (node (lf 1925227) (lf 9445804950002544263272) (lf 1925227) (lf 1925227)) (lf 3227993))) (node (node (node (lf 1006706695) (lf 1134992877333479452) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 9298113862040845713436) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989263) (lf 90169483231246) (lf 6375989263) (lf 6375989263)) (lf 8389566549)) (node (node (lf 12147990675) (lf 10604118046) (lf 12147990675) (lf 12147990675)) (node (lf 62126769446953) (lf 9298023798844391161900) (lf 62126769446953) (lf 62126769446953)) (node (lf 1567320846489042972) (lf 103364830920736) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 141304358887615)) (node (node (lf 10805813403) (lf 138551351017536) (lf 10805813403) (lf 10805813403)) (node (lf 1548349) (lf 1144030862041284692) (lf 1548349) (lf 1548349)) (node (lf 13134604257418583777316) (lf 8707709976285125509168) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3490079)) (node (node (lf 8265006124671624773784) (lf 9297933715856727310360) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241712) (lf 9445795890026731372552) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 13429788193594314407980) (lf 3457383))) (node (node (node (lf 1188972293469052932) (lf 1144019867797536832) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59927477723173) (lf 1144000075715706908) (lf 59927477723173) (lf 59927477723173)) (node (lf 123709085573321) (lf 140747018862606) (lf 123709085573321) (lf 123709085573321)) (lf 8658034793)) (node (node (lf 10268893331) (lf 136350717116456) (lf 10268893331) (lf 10268893331)) (node (lf 1387172460931514421) (lf 9297996778346138517550) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 140202833862815) (lf 129753378816036) (lf 140202833862815) (lf 140202833862815)) (lf 70927023743073)) (node (node (lf 52228882915343) (lf 139652204838996) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187765) (lf 9372081023002843512934) (lf 106115557187765) (lf 106115557187765)) (node (lf 1612345848116297766) (lf 129754989428796) (lf 1612345848116297766) (lf 1612345848116297766)) (lf 3309873)) (node (node (lf 99517413531813) (lf 1026904285441196056) (lf 99517413531813) (lf 99517413531813)) (node (lf 7121298999747529801888) (lf 87970325725196) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 62129856897071) (lf 3408249))) (node (node (node (lf 1269899) (lf 117657945423896) (lf 1269899) (lf 1269899)) (node (lf 1062952877965025420) (lf 9297996775047603634216) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 2007253) (lf 129752707727386) (lf 2007253) (lf 2007253)) (lf 17114816731)) (node (node (lf 10268893321) (lf 13423198254) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 9150539925943575281722) (lf 1515577) (lf 1515577)) (node (lf 6510338081) (lf 9445669804630327558180) (lf 6510338081) (lf 6510338081)) (lf 141304358969537)) (node (node (lf 122608365592731) (lf 139653278580836) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905906333) (lf 8707556831907562078216) (lf 139100905906333) (lf 139100905906333)) (node (lf 66527500738601) (lf 130857722298476) (lf 66527500738601) (lf 66527500738601)) (lf 3375425)) (node (node (lf 15503532199) (lf 6420241642551826022428) (lf 15503532199) (lf 15503532199)) (node (lf 15638077641) (lf 129751768203276) (lf 15638077641) (lf 15638077641)) (lf 62129856913489) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 16912572540) (lf 548883) (lf 548883)) (node (lf 128104447402149) (lf 8412553052910864777244) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053962173398220938) (lf 8707908114877520871436) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 2007267)) (node (node (lf 927837190347636870) (lf 136349911810076) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1071961176731410574) (lf 9298194933431208296488) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967070931) (lf 8781650062872800903194) (lf 14967070931) (lf 14967070931)) (lf 1153060609606975676)) (node (node (lf 8043618172539877081226) (lf 12483166266) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9150449853405299277976) (lf 125357748256868) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 1949806) (lf 15504023779) (lf 15504023779)) (lf 3244301)) (node (node (lf 10625756967207516225560) (lf 8486213926217247342616) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114341567) (lf 8781496930589865377800) (lf 17114341567) (lf 17114341567)) (lf 16846266603) (lf 3277149))) (node (node (node (lf 9597689991) (lf 783718703467708456) (lf 9597689991) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 9298167905236374257692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027448463) (lf 127552879132686) (lf 14027448463) (lf 14027448463)) (lf 7852433461)) (node (node (lf 14295474329) (lf 94569274638376) (lf 14295474329) (lf 14295474329)) (node (lf 11216124835161333661736) (lf 1117002670294368300) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 69825498701911) (lf 127554087092256) (lf 69825498701911) (lf 69825498701911)) (lf 1153061709118554334)) (node (node (lf 103914386186381) (lf 15302459492) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504365) (lf 9150593984532266614870) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676963) (lf 129754184122416) (lf 15906676963) (lf 15906676963)) (lf 3293473)) (node (node (lf 11208532131) (lf 9371810764144247308312) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 6493947545257412608012) (lf 106115691323553) (lf 106115691323553)) (lf 139104127639725) (lf 3260781))) (node (node (node (lf 110512261243017) (lf 123152819290179) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 9297942726354516951070) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199944) (lf 87971265249306) (lf 114912791199944) (lf 114912791199944)) (lf 140754200461496)) (node (node (lf 10671546515) (lf 98967589650476) (lf 10671546515) (lf 10671546515)) (node (lf 12416622757) (lf 9298276001523035996206) (lf 12416622757) (lf 12416622757)) (node (lf 8265145767599913156766) (lf 8707655926492527198244) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590849)) (node (node (lf 88521357615247) (lf 138552827412566) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399665325) (lf 5682227753418909384712) (lf 103916399665325) (lf 103916399665325)) (node (lf 127558852821158) (lf 122059750096976) (lf 127558852821158) (lf 127558852821158)) (lf 3473717)) (node (node (lf 810742502202319010) (lf 8412426952121298173980) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 9445602264933327044768) (lf 90169349013516) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 110621361578709332567638062) (lf 3539321))) (node (node (node (lf 1206988891270258698) (lf 136349643374616) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 34637904994319) (lf 1026930677478359080) (lf 34637904994319) (lf 34637904994319)) (node (lf 14899929238) (lf 7674638252865355120666) (lf 14899929238) (lf 14899929238)) (lf 9372081034554964132026)) (node (node (lf 12416393353) (lf 11677859886) (lf 12416393353) (lf 12416393353)) (node (lf 4362543145) (lf 9298194943326812946490) (lf 4362543145) (lf 4362543145)) (node (lf 794657) (lf 1441840) (lf 794657) (lf 794657)) (lf 141304224555201)) (node (node (lf 8191075032088930599054) (lf 139653412798566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401632412) (lf 90169080578056) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108608659657) (lf 8707863116264642429008) (lf 128108608659657) (lf 128108608659657)) (lf 3547567)) (node (node (lf 15503581351) (lf 8264916049926136627228) (lf 15503581351) (lf 15503581351)) (node (lf 127557309112456) (lf 8707655913298387664908) (lf 127557309112456) (lf 127557309112456)) (lf 70926084186217) (lf 10201686040)))) (node (node (node (node (lf 1204363) (lf 774704907143184412) (lf 1204363) (lf 1204363)) (node (lf 101716705222821) (lf 9371783744745506291740) (lf 101716705222821) (lf 101716705222821)) (node (lf 1941709) (lf 9445804899425009385484) (lf 1941709) (lf 1941709)) (lf 1859795)) (node (node (lf 1237139) (lf 95668115193886) (lf 1237139) (lf 1237139)) (node (lf 26941189365801) (lf 9372080988917983051816) (lf 26941189365801) (lf 26941189365801)) (node (lf 16846119067) (lf 90170691190816) (lf 16846119067) (lf 16846119067)) (lf 2089087)) (node (node (lf 2214830107) (lf 13423345728) (lf 2214830107) (lf 2214830107)) (node (lf 1414197357364863002) (lf 139651399532656) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 15504007331) (lf 127558247841886) (lf 15504007331) (lf 15504007331)) (lf 3162383)) (node (node (lf 123705863954589) (lf 8486258962213521129496) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819226783) (lf 130851011411976) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 3318163))) (node (node (node (lf 11208351879) (lf 94567329038380) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 1071978771065200782) (lf 8191147080333092323342) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 16712114357)) (node (node (lf 116558702772370) (lf 105564391079976) (lf 116558702772370) (lf 116558702772370)) (node (lf 106114751766697) (lf 9298113870836938735660) (lf 106114751766697) (lf 106114751766697)) (node (lf 105784551419033653416149022) (lf 8707908125872637149216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1148555359906676926)) (node (node (lf 12684861581) (lf 16913072252) (lf 12684861581) (lf 12684861581)) (node (lf 68723570860061) (lf 9150621013826612281444) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132901) (lf 8560289146082511536176) (lf 130307766132901) (lf 130307766132901)) (lf 3375401)) (node (node (lf 55528357437477) (lf 1135017067461705752) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557171361) (lf 8191048000041778364428) (lf 106115557171361) (lf 106115557171361)) (lf 1135037413930598572) (lf 3309935))) (node (node (node (lf 900812294652502150) (lf 1144050654123114616) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304007577741) (lf 1134993975838375966) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 90170288537626) (lf 14430150867) (lf 14430150867)) (lf 8523849851)) (node (node (lf 14429642887) (lf 126455380754476) (lf 14429642887) (lf 14429642887)) (node (lf 1396149973103722518) (lf 9297996781644673400884) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 9371950412022486253726) (lf 8781496945983028166692) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926621089889)) (node (node (lf 122606352326807) (lf 15033303136) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021021) (lf 8707493781512778776584) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129454243941) (lf 140751448047696) (lf 62129454243941) (lf 62129454243941)) (lf 3522871)) (node (node (lf 1026919682631073957) (lf 6862945485923151052828) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15369609417) (lf 8707601870102859120652) (lf 15369609417) (lf 15369609417)) (lf 1076488969238724782) (lf 3391869))) (node (node (node (lf 112161729912970) (lf 92369446043676) (lf 112161729912970) (lf 112161729912970)) (node (lf 11142328850567662002214) (lf 954855487496159272) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120967255) (lf 8781442897289941483546) (lf 8120967255) (lf 8120967255)) (lf 70926889492541)) (node (node (lf 32437673631771) (lf 102266661453876) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 9372080998813587701818) (lf 8120639529) (lf 8120639529)) (node (lf 8657838161) (lf 130853695766576) (lf 8657838161) (lf 8657838161)) (lf 1157564759124213952)) (node (node (lf 1318945) (lf 138555109113976) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 96766150443016) (lf 4362592303) (lf 4362592303)) (node (lf 128108608430249) (lf 9445777915210640457808) (lf 128108608430249) (lf 128108608430249)) (lf 3293515)) (node (node (lf 22542605918217) (lf 9150359765465805717532) (lf 22542605918217) (lf 22542605918217)) (node (lf 876635) (lf 8781496932788888633356) (lf 876635) (lf 876635)) (lf 70926084186161) (lf 11543863340)))) (node (node (node (node (lf 872488965) (lf 963856091493089308) (lf 872488965) (lf 872488965)) (node (lf 128105521160357) (lf 1117002669220626460) (lf 128105521160357) (lf 128105521160357)) (node (lf 6376005711) (lf 84671925010446) (lf 6376005711) (lf 6376005711)) (lf 8121131109)) (node (node (lf 14161240211) (lf 13423067166) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 7084387488397454164012) (lf 62126769446959) (lf 62126769446959)) (node (lf 8389402653) (lf 127554087092256) (lf 8389402653) (lf 8389402653)) (lf 14093884496544365527102)) (node (node (lf 33537319477261) (lf 125357211287616) (lf 33537319477261) (lf 33537319477261)) (node (lf 137451705696443) (lf 1035944470044786772) (lf 137451705696443) (lf 137451705696443)) (node (lf 59930430971941) (lf 140753058660456) (lf 59930430971941) (lf 59930430971941)) (lf 3326223)) (node (node (lf 106113677893785) (lf 8264916047727113371672) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221944865) (lf 8707863076682223829000) (lf 35738221944865) (lf 35738221944865)) (lf 68727060930605) (lf 3391845))) (node (node (node (lf 1188963496369373188) (lf 1135009370007896122) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538393350157) (lf 9150620974244193681436) (lf 33538393350157) (lf 33538393350157)) (node (lf 184725470322766) (lf 122055320911886) (lf 184725470322766) (lf 184725470322766)) (lf 16443547861)) (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (node (lf 105564995961000) (lf 1135001672419770412) (lf 105564995961000) (lf 105564995961000)) (node (lf 123710025195679) (lf 1343524) (lf 123710025195679) (lf 123710025195679)) (lf 70927023841345)) (node (node (lf 34636831121435) (lf 126458065109076) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 9372063007504822370404) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906676901) (lf 8781695110963702595632) (lf 15906676901) (lf 15906676901)) (lf 3440943)) (node (node (lf 99517145063587) (lf 8265105198911463276568) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115288670369) (lf 9445426597056309575692) (lf 106115288670369) (lf 106115288670369)) (lf 1135037413527748780) (lf 3482023))) (node (node (node (lf 122891) (lf 92369177608216) (lf 122891) (lf 122891)) (node (lf 130304812884109) (lf 7822203205952626606120) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 96767358402586) (lf 14698569875) (lf 14698569875)) (lf 16980599019)) (node (node (lf 1677910025) (lf 139649520484396) (lf 1677910025) (lf 1677910025)) (node (lf 1564839) (lf 1144013269855240244) (lf 1564839) (lf 1564839)) (node (lf 8657838175) (lf 129753378816036) (lf 8657838175) (lf 8657838175)) (lf 141304359002361)) (node (node (lf 87421577519247) (lf 126459138850916) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557073053) (lf 84671522357256) (lf 106115557073053) (lf 106115557073053)) (node (lf 62129454243881) (lf 140752387571806) (lf 62129454243881) (lf 62129454243881)) (lf 3522875)) (node (node (lf 6912598055) (lf 756690506821730332) (lf 6912598055) (lf 6912598055)) (node (lf 14228750536) (lf 1146892) (lf 14228750536) (lf 14228750536)) (lf 70926084202605) (lf 3539325))) (node (node (node (lf 9961448981879698046982) (lf 102265050841116) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015240155279) (lf 8486511172588747358248) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510256153) (lf 114359544709146) (lf 6510256153) (lf 6510256153)) (lf 114852675792889672658419772)) (node (node (lf 102815008792731) (lf 12080513076) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 9298276011418640646208) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490593) (lf 122058407919676) (lf 141302345490593) (lf 141302345490593)) (lf 3383707)) (node (node (lf 53328528793625) (lf 6198808653873847435288) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341791) (lf 122054918258696) (lf 4228341791) (lf 4228341791)) (node (lf 1117020816129425576) (lf 9445777922907221852254) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244369)) (node (node (lf 57727112224777) (lf 900815593455075356) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925325) (lf 129751768203276) (lf 1925325) (lf 1925325)) (lf 62129454063665) (lf 1638539))))))
set_option maxRecDepth 524288 in
private def p25218 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20340c0880e82ff0064205840702fe1ff471986b900b605dc03380630fe6388c407837902720d5c37580af015a0c9c3fd880d10021fe417986211b1e200e3b482c680332ebc02d80191056203c3708802905705dc00c885500b6306c37084fb186e20aa60dc05b101e33e40c08e2710192ebe00c817710aa38cc3fe480382ee14220c0c30d1b7d05fe26986d482f3019c032838d01aa05b200cc0190ff9016e02d880502f206040bf87ee8303060c05781808dab05dc033806502de31c20bfc06502ee019c0bf87f3071a05b406a84791005060e72287f08303016c402849b100105e602d8177100a1ff436a80190302061c0c287ef1c861fc202dc05b03061ff202dce47183633e40bb83cd1c9a0f3c1c7805b02f220443f886bb1c162034414c6350c9d05e60bc87ee80b739147268e47183605dc1e7838f01b60f3467c818309b2064439587d30e1a20a409e806300ce2ebc338840d0802016c33a8c7500d601bc011823718aa14fc2de482999f219c403286751872393c41486bd1045393e206840106be16ea726cc1b19f20c1c1828e47186e20343f786bb10221304725c47b1005391e72387f29837060c60d87fc9c8b019c031811702422eba60dc6f10dd21ae4723817700ce018c3f988111012203460d83870cae187434e87e10fca1f8c3ec87d50eb6391409c8e130fe21fec19b8e4981ee0c52722c3270cfe167c3fb835f06921fc472287fa9c8f060c0bb806700ca05bc2618e4710061ff41c686f102da2034064847b0fdd391e0bb818305e21ff271cc06700ca18be16e82d902d90bc603380651c71060e0bb818319f21afc178885510210bc631787f283071ae4317817700ce018c03287f310aa05bc25688110cae391c1bd869d0fde1f840c182f10fc61fc43b38139064e0e9a723c8110cae019c0bb806502de12b4064816d06e60e4c3fd8e430d3a0cb43f887e50fb21d6c722c1170629390e0338065019205b41b9816f095a204471d86570d3a39063b38e3f8fc61f82317c39d02ee019c031813b06f238fc35c8e331c4604e419380ad015e1fe440082e90c5e0b1c3b483a69c7f33e4369880898e31fcc61bc06700ca306c638813d186d306e03380650282050c60d4e3d891a051c07c4e3b80ce019406480ad02da1fe41c9838d0ff6363c3fe4e39871a0f3c16e816c9c6f369c3854e358afa194a4dec4830fdd1f7e22b846c8edb0e5c14482e302d9132e3b6876f0fbd00660bb8067003200442038065030205bc265839b02da26f440281870fdd06063f98181100938ce3f9817d0fdd1d363e5874c8eb31f8c3ac4e238fe2388c3f94e318c7a02ea717c7fd101a1b144084e2d83ce153a714c38b1c5114a629486189c5705cc1634e2983c60ad414448458732175a36dc6db108936de102884385ae36dc39b46db90861b6a713c7fd0db22022712c65d0d5d388e0bd87fc9c1f068403380631c1d38861dc86909c3f1f8c3e24e1d901e1b3c3fe47bf9c32081a39dc7bf0e7521560338065098e05ba423cbc1022e2eb236dc8470db621523b5c76b0f931f2c3e44e1b8c721a3a421c6c30d8a210a709c0671c25386639d87bf0f9905ce3a587c682df05bc17081729c2f1c3470ac7d30e551bf637e876c9c270e2418e47a78f7e1e9a708c50f0a9d1da63b4874b8fb21d2a3a8c6690d651bfe37f875105ad1ce63b587cb0e711ef63df87bc9c1f0d8c09c4e0d8cba1862705c01706b602e2704c6630d19381e65d8cf504922f6a702c24b19d9380e1be828f8cb20c4a146c28d05be0a3a700c9a508fa266a34ac1af03e51a4634a860d0d2137fe33183229bfb18cc4e04a6d8c721a4c535c6130a8529a631d86928a9b07ac28b854c87a329b4535847314d10f361e882d9079937ee1858df98c6a19426fbc2d905be08c257ecafd16921afc5a54df58dd20e3c3594df3861208ca6f8c1311bd937be0578ded80c601d26f5c305033203ca6f4c3c107620b926f3c06304ba106c03b485785be0f2213cc27905ae1cfc3e5875290a3018c20c80768ca70c2c329484590ae214436588449bcb15ac3d4c7ad0fa61ea24e1c24f00ed08d60f38550845f08bc16d823493830c2c32849bd8192031c267840b003926ee4dd89bd138211c44e14de3861a194a4dfc30d0ca126ee4dc89bf08e626ea4dcc47708fa26e26f0c065011d377e0f7850f0a993776319864a9bb7008c11d8dd980da375e155870d0fa61d126d1c0631b4537563888dd38f6a1e3a6e8c58b1ba206cc2a7853f0ba60f942da86670c76116430c4dd183d607a42eb4dcf804207fc0204dcd8b16103a6e5c48f0c313726216842f0525371e2c585b89b8b09c40414dc3885e113a6e0c493081d1cd6011873500db01740364dbf8c62193a041c05f010536f611380549b770c141e74db98bc616926dbc7e30ea136d610c80549b67088402a4db1882636be216844e9b3f0e6c32e8d9e9b5b1c2c6d5c7d10e2d36a607482e49b4f1f443904da58f621e5c3894da3882a01da39ac1bb0e1e1f0c39a4da1885e023a22ac51f0b49114e22983fb08a9367e26386e10d650286050801c9b3b079c1724d9b886a024a5a0c1ef0aa52a366cd8b410aca2a326cdc5570ab62a4a6ccc5571625365e0f3854c9b2b079c2bb854e9b2703342354d91844a084c1724d8f85d20ca41d34d8d8a1a15126c5c1bd0039) (q (ReplayFast.packedGroup 6 0x1d1c7228d70984b0ab43a287d30f5a30923a3ccfb0e8e1d860918e1c831304c4653818902221d841a28d408ec306240888ca7026232cc0b282c3068b10546f642c3995a045463f418999f6329c09883f31c8a32cc09d8165193a0e7c0c48e53190a169c3d687d30e5639920c4c1311c8a0fcc612839f07ea0fc43d587ad0f5e1f443e987b50e421cac3b0878f01f206241a2809501b60b0c1f880b908c612a2659c131194e3914659839f1ae1391611b82411c87368c6a94d71883a0fcc61280651cbe1eb2659cca700ca04c420e8cad1962391420a82410f5a02443e9826d0e8a0ab41d08cb31a4b13ec2284ca79a4a35c4653812117e135c60328d7102ca313e7258c4f02322f1a6b8c111024a2f1c7268e4a9a4b0fd41f987471a8e2fc41218d708e8f019409883f31ca234941cf8e4302761d1c5fc8bff0b4e1eb43e9872b0e8a0624156826d01c239b45a847479ca234941cf806502620fd41f9806f0e261c343cb87d30f621d1c39585a7055a06246a9826d01c22e54736c02f1b41390e7218e51848208fc5ff4e4380ca10741fa83f31c861f4c3a28d25073e0ab41368093005e39445a88d71172939465ef8e2f1ca134961fa8e451a4a2f1a6a5c7650e2904c60988d43884630aa098c131083e350c0ad8d089a8704c472e841f07e6352c6a18d47194e05942d38c790f5e1ed43c7811707e213cc2534e6b805e3782732c0e10311398e3da872c9ca7019420e83f3190a2d8c2d3802f0f5a023c3e9826d0e8a0ab2725c11f022a2eca6a5cc9d1cba0fcc6a58c249c8f1f4c3c54d4b8f5e1ed43c78d4a984b169c68641318846108472e841f083a0fcc1f88e53026231146218c3f188e30ec35285a70f5e1ed43c78d4b184a13fc2698493183e047427584a69a970fc4732413188423974729841f083a0fcc03281311a86352c6a38e470b4e1ebc3da878f1c96329c27f8e629c97107c6a183f109e6129c08881171c9a31e2098c06508423974729841f083a392c72a813117222e5c5cc84ff0d4a398e26984d1091e023401a846c8263107c73181311a11398e3488972826339747258065083a13fc731808d006e00d40984e6989a6399e268848f08d904c61e181310351398e6868e2f17bd392e64e8e5d07e60fc473184f31c9539962798e589cc7169c27981231cc31ebc6e984a69cbf1f4c3a282ad04da024270ec3f507e6387272eccfb1cb709046864e4f80c6393a72cc123094d395e20c853b07c139560328e4e9ca70fcc72985a70f5a1f4c3be84f69c5f007c7174e5389e2392a728c0651a8e0a5420e8bff1c861f4c3a282ad055e09b40fa8093002a00bc5ca801f03f601b466f87130f2e1d8c09283450586099c0e744f789ee1112721c065083a390c727c02f0119392e2118c4300ca351c20f8d5b1c96044408e8c851c9b026424981089c970fc4253878f0f6a1e042224e479a961a946a44e4587e632c465382410b4d390e38687ad07e6169c5ca8bff1c77007c0364e39888a0abc719cc370f0538be1f98e0a9c4f01ac385870d0fa21f4c390870301f200240204e1f803e010270eccb11bb22f1a392c7b50e49383e35284d29bb707f46ed4e0b98aa01b26fac24d0571376633e824b024a35c62d38d259b4a01ba638c5a718d721543c843c387660f0c1724c559b4a169a61cc01f0402376261bc7970e8d30ce3c28793087a0fc42524c1b89d613b426d8d70975f05540ac82e4937b13cc22248558f2e1ec226ac30901e5134626a840309a120d62028409099d20ae068846a8ea30e543a84819869e0b5418e81c1102f026400e480f8cae1af42e4869a8fef00fc38bc7170fa21c023bcc77900c62f6a3bcc11b0ef11fbe08d8bc28fc33874406477980ce317a3b6c0270e0b01b438687d30e0600fa1dbc77907f1061e036843d03071c543b2878481ef0e3c1e440198032203c0c381a1034606740c187f30fe2019c1db87fb01ee317a1dbc0170e09061e1db818719f220142788cf08e0b0d1c05a46db8e1e010436ac7c30e090ede200840708a200640c3880f09fa33e40c18809076e1af43668811101a37d4306864e85e30bc440c8335102d0bc619b83411069061e00c83bd1c2610342008063101e1fec0c182f1032a061c19883350ff21fdc1308267039a16d20c3c7f3077a060c2058067080e01946358c33030e051c4068d250dce134a178c805101e127c3f84187877a060c4028e130ff603dc3f8819f1379060e70987fb00ce06840ce87f10fe60cdc07b8c6a80b70a240f785d28033326c02d880f030600640bb8363079a061c00c81770dc605e436a418780b6203c0c3801902ee1bbc17887f2830f060c61b801900b6061c0bb8179101e0d8c37183cc830f006402d8e0f101d05e6205840709a605e4266401980b6006440741859c3e1f820bfc7d30f59006600c817702fe38e43b686db02ee019c032840b02de101c26680d502da0e4c1b984ad100a1ff440887fb030a061c32d87f10fde1a743f586fd1c751b6e35c8dbf0db51db602d880f0eda05fc033817700ca05bc2618e39003220ac67c86eb101a392c3f7482b8d7236fc717476d803220440bf817700ce0194064816d07261fec32d805b101e0dcc0b784ad0eda1a743f08e450fc61fc43b38e3a8edb1ae40c08e2e86af019c032876c82ff00640bf87fd19f2016c40886c51c66) (ReplayFast.packedGroup 6 0x18623d1ce7b0506023c0ac8155175e36441df82be8a471e8c3ca85229e3f053c76c4f1d872201f23b0c4590ec13c6e2c582510b713c6621a8e4e832700bc0c9815902aa3c5e5e280509e2b095c42847618cc21d82789c6710b693c4629f83e49e1f1bec37c8f0d8cba1ada299c3950cd21ada294c5330a511e9e1fd84050b710b5e3d382d69e17023401a82e49e1307d405981d69dc310a47704da989121292078c0f11b513bbe2448eee9e0f352c0354f05882e14f42de863b07c93c0e31d868e9e03105c29a85b89dff093c0394efd8d4a133277dc2e51df3033c069801c9def36ac0404ef58e4a1c740404ef3883237c2778c1f5057d16ae33a85f70b553bbe26d84a49ddb10c46e04eeb87be3ba631f85429dcf19d42fb85a69dcb02dc32081cd05fe0b52771c4191bd93b860138dc49dbf046c0374edd8d6e1bd2296c1b10a593b6e00980151b6e0b3c0e983d901713b660938eba9daf18542364ed584fe0c7a769c4650c313b461e282be9d9f1a7c18987eb8ebe1faa766c5a71d970fdc2534d99824e3662764c5310a821862763c4930fa515b62b6850f0a8503a60748bc49d8b1edc2e64ec19b4e122c76080f89d87118c25240fb9b4e122c07d8ec1801e1d5275fc027007d3af610c80509d7702640844ea3875e3a8a75cc01f00d53ade07580509d6b0a0c6f04eb3804e0202758c2431c753abe07280ed05c914b629685490a3539ee1418e3d886a02426e8c0270105366604c80b69b1f134c6a3c669072a0c7a3e5c1470f9634960048080984b006c05a45cf8b1209c42e74bc58422088c17249c3804e1c2c6d5808285eb007c17a49b9880637423f6c2411d251f8e21687ae8fb310d473d47d7886234921fac43107e91f4e2188c248fa310d46a347cb80c238f23e1c06313851f0624189b881f7018407d47a18ab2366207cc06101f1021602f808480ff017c03f408180be02023cfc3751b1d01ae02e806a80df0174037407180ba01c23b7c43317891d7e3b7875e8ea71f2c3a947658f961e8238fc7650e3d1dce3e987728e671f4c39947978fb21f5a3cac7d90f3d1d6e3ec875a8e7b1f8c39e47878f2e1fb23b1c7970ec51dde3e187868eab1f443aa47758fa21e52305c7c10c150fe63ba83f88ee71dcc1fc47718eee0fe23aac77107f10b5e3aa82d68ea71d4c16b480f870a203a415c45d1055042e033810a820f019c083410d80ce0432087c067021d022e032808a9b3701946cd409380ca024a084c067021101e6031807880e7018c039408d80ca02326d0c0651b4101de0318076811f10d40474dfd885e39522bdc57b1bf93ab632389709d4b03ac73e822304222ebc75281a49d5709ec17247b78f2e1eda754c52b0a721862753c3ef07c13a965d78065075e0ad4172803501153a8e1df8db7806236da750c3af05020afa6dbc03305c90bd670f803f05ea36da384c7650e111c5638a87650f0a10fa74fc24919793a7611380589d3719f42534e9981c213bc0c8421f843e0b92047c065006e0a140474e9788b2126274ac15f05c908a611482e48eaf0b5c3b787568e471f4c39147b5808a1cb63da872c9c2b0c0c1e3478b9c2a1e2a742c5850b06143c2a94c4d88220f7a5e2c065092605947424bb1989a2f1408b8bb0989b048408d8c4c9d27090c5ee4e9184020112747c7030e1b1f4c3864e8d89fa1142745c1c9045d3a261d28d049d0f090c68144a988fe12a2742c10900260232741c125023a2eda740c6670d65389e00f8e269cff0c1470e80f29cfb00bc0284e7b8d4e0a1c2ec4e798e1a1f4c3818e7781c200fa72fc3f307e2397a73ac41508a139ce494891d0d862492738c4f5094d397e33e8e5e9cdf0e7c1564e6d8cfa169a3d2c7cb0f491d263b287489ccb1bdc34986310df1398627f86a50ded397e73085a69cbb04ac04c80ba8f3700540e847278f361c9a72dc13b01211ed63da87069ca710441f24e5181c20112726c14109ce392e070818a9c8b1294721ce470ef91eb63d687d30ef901d638a87650f0a26f2023ccfb00ea3432022c04700020112717c41107ce112a03ac67d00e9387617083c69bd703246f54e0f8e22398c0c84d7183c60a2a390c7210fa21ca2398c7650e6135762c985910c31351e0ad8c24812301940484ca7873e06320c4c1d3059e0b92098c1311aaa10946a741318842107c6ae407599f604c403a82370482390c728407580ea062465981311a0d309627f8e0e8f63183c309869287eb1a942ec407580ea04441fa80630262329c6a347618c76186203ec663063d01d672d83f5193a0e7c03a8131083a0fcc3b08d0d1a0e169c20a87ad0fa61cac615807d1c391d861cf83f318490fd63b08e5107ea0fcc68685a70f621e5c389806f17bd351e0918cac9a830c141e3474789be129a03ac1310e8e01d46838cb3882a37c23d7c50108a11d1e03a81310e8e351c5f88d41048638bc5c5802f07d21e3e07580528e8f39440c4c29504ce236203ac06502620fcc3a381891a8e350420a8e5d0b4e1ebc3da878f1966044403a4cb3883a0fc46b841898e8e04c40c48111024601946568ca7882a01d20c4c1310e8e062420e83f1193a0e7c653813b1966105472287d30f1635c66b884a69c8b105420e872b1c3b06346b8c4d908a132ce1cf8e4507e6353c6a985a70f5a1f4c39584e70319329e64e839f0262))) (q (q (ReplayFast.packedGroup 6 0x13e40708fe4a0e3104c227506f884210fa836c537083609746e3506b8836097c03c42af873e0aba834c4150f85419e245811701f1419609184e109123a6a831c3eb07c141860fd8040a0bf090c03641ab811a06ac01a80370785417629b85b69e0f129c7838792813f027c230505b8402387a827c4f901c2413c22250599c6e01aa82bc6890b6d0ed61da8217058140ee81d806e987317fc61c5055803e3f92829c41907bd2af62fd8444805700ac37f4ab3957a12045595051871e41323a7c2050e9e0b2221ec7810879413e7e98044a09b0c141e5504b85c20b640794fe5804e108c7f2803e8e0b009c00f8704a093223c23e8886a08f04ec6cd4d278036074a66ac4e908792fd67b2805097af108c21e4b0b828e3aca583c24500e12c16217808c955f18ec3464aab898e0e6c35a42f985f203043a94a9f91fe248c194890e953b2ab45558563155d2a6e20f84e3087926d611f8e0519e926c64d889a3936a268a4d8c9b11c0a2f6a4d8c9b117dd2a6654c8aa7153a0ca45514a9995322a7c1988a9a95330cb419d8a98818f032c063801c8fef009c3fb8082936b090c4d847cb9b4e36ac21387ca9367158449a49b19362349c1228cce936308fc11d8cd49347268c5fa823917ad033e067801c88f3009c03f4477936211e44d98477136911e623d8479161526c658289b109062c1a5e8c4e30887107c22149a7884610fa4d1c243047a09045e849a1934e268c2cd89a0a08b10241fe85b49f43188c7d04fbf8f921eea597c56114792c763ac87d49637008458cc027008129ce01390069377025c05a47c193761f04539847908ea2c72539cb1b08fe2cba3e0c4810f8211ec58c456f8ade3842538cfbf016d29be5378a71161e159c5894a718aca15a45884a6f94e229cc2b18a6ea08710b422550418b1210843aa503f8bf2110281ec77d1fad40ee6ea84a4a0731df481a50378912107c3b9503589d610f2819c0d30192014a818c42f089940be34c84b886130c241184c5598aa01c2816c3b9057940ae21a8e54a053053c0465027883637b2812c1830881408e00f80271ba2020470f803f0706030414b81db05e94086077901f859a02d280ece430881406e21a8e6a8b7f15f44e045b78b6e0ffc2df5019803a07a417247398e720eaa32fc65f0cc2103a80bc3850d35405600a81d4a0270a1c808c15901211bde37c86f70c6227026d2c0230a3e3692807c65b062940360d0835b0795402e32b869aa01310441f05007884610fc7ec8082a00b162c2dd50038cba1aca3a3c4890e8d4006011824900d93ffe21085e7087d093e12780789ffb0e6c35b4ffb89e217ac21d474f8e761d3a7cfcf9f1d753fe620485b89fef00d46f44ff588ce3b4a7f9c4931fe304ac75d4fef8a76086c1f2824f03ae02cc03c4fed9fd23fae0c18fd69fd3007c7f3c12100d53f967e9843c9dfb10c477e4ef79dee1c021fcc3f91ba6128a7f1c12702a63aea7f0c2491a053f7e29a8dc69fbb10cc0ad808c9fb70f141604fd98e3e1e127ebc4f308793f563bd843a9fa71c243c24f698a7e3da2799c58b050610d40478f330b713f4672184aa9f9f10cc2674fcd8f0610fa6d2c5a51b4a01b27e5c18300d93f260ad8e7a857339ec1418baf077e085c15c47439b561d0a7e3c01300ad3f1624981749f87162c2ec4fad8c823eb27e0c21d041a362c7dfc09705c93b167c582b1019239f23b8cec50ee13ef618f866b081d3eee755816982d202327dcc4671f6f11947dacf3d0b713ece28786189f6312442478f969f5f1d5c3e74ee58132397477280729f5b073416a4f5f81c23d7a7a3c3eb1e8d3eae35285d29f53393c1cb8e6a9f4f10cc0b58e4e9f4b09c40424f53821a3d4c0844dc5885237127d1c67509ea12aa7d0c2ed0c9119a6171828a872b19a41ca86b09f3f0e4c0864f9d8a3206ca7cdc72d03153e6624b84951f2f14bc29e86189f2b36a47ab871f0f253e4e09e8eb29ebf009c7af4f9183d6145c0d94f8b805e3aac5e28f8a9f1f057c0b18bc51f1b0b947c5c0ef1cf93e2606a846e9b7316246dc4229842a08a27c3c4250ea93e1604c801d035e0b940b1827f01153aae0468eab1bc13af60178ebc9f0711d40c54f8182d23dfe0b582e49d570e5c755445d88ba11b26d4c4e11b513df61368de09ef702640864f79881e0434335831e9eef1c0c3868eb89eeb036c0c5475f838a0072305c75f0c153dce16c81709ee3050424680f89edf00d401b82e49e37105c78d4f6d87fa125c24a8f6b9d920f9274ac1631d293da612881d68e43122c09e80f90e42062a77ac48b027a3bd407c4f6781de36da7b2c01503a53d8e6ae8eec9ec304ec0404f5f8286139c7aecf571eb7062c7acce630e393d5e2138143010136b60408dad00d53d562c58eed80ce3bb27a9c39300f93c6e29f8f1a9ea30bfc0794f4f81c23afa26fc4df09453d3620d8df09e97106c12b80789e9308ec0364f2f8c6e3cba7a3c4171e8b14d41f04f43884e051c0424f41816a190c05b4f3f82b610cc72a4eb5886a3ad279ec58f0b1a186279dc0b5016e190c16a4f3981d63af279bc67109453ade29f82510432074400a8eb69e6b105c2074f339c22175a794c4171e513cc6770871700793cbe180864e9e5b026c2304f2b80360742794c53f07c13c9e11d81fb1e4b38ec7478e1e9e47053c0494f21892a) (ReplayFast.packedGroup 6 0xb8433451a38bf2463a8d0c41f1a55467e12c919aa33b000c833518f8a0a463a8cdc13700e546660738097016d465e10e820d05c94656096810c9cdf090473740d981ce025c06c51938be2178469f51918bda17fc6c1518f89d6255a8c6c3910515462e08a8ca69cdb090473651878916461a0c8c1910f1612aa8c4c8550b55461e08b84a4843f083c10f4c71a0ca19f46385185813204b405a515f80c2457a87cc49321f1460e1c683c6a30304ac627517f82461384832878b194d45f609184e10cfa28ba8bdc4f5074606328bcc27f01220e3415e495f92be25848bbc55d12c545d687c8138a2e737540384169806a05a28b8c48b0236129a8b7c013021d0dc6168813307720dc28b6c3fd081216ea8b5c0371d5545a613f8090a2cf0494655415984fe0564045516581d639f27e5cfcb087d458e0908da8a2c3107c8afc48d0ea93eee219802f1f754576046815f1d55456e219816501194566009808ca2af026409682d101753c8624b8f20a2ab00bc3c7444389d2110a2dec3fd081216f28a9d02500d5454603684210e29453e219815b01213c2e32082d4975f2ebc7854f7d804a3df28a6c8fd0b8a24128a5c0e71cf945260c1909e98ab092c62a4ef5822e3bd2390c1170e4103ee03080fa9d83018476047519c4a1d4271bc11b1c6d0ea636783a89b4b09246d24ee59dca451a7fdc4211ff5173e2f185ce9bb301746ec4dbd87da36f20b9c2ed02e51ebe20a87aea15f17fc857484982222122314c6cd0c5126d619389b49c0b090c7024e9f84963a7a806c2fb20193fbe20c8feea273146489c425f8836097a78ec38d1e3936362ab8d8ca1930e0486445478ab6151a164c6230591404e20a8078a01f0e048074ec7886a404a0a9c1531d8d435e1ae90d683031bac0c0514788320f92296c5910a59451616881d685a7186416981d4a28725e449486cf12f545061dc82c0a27f03240ba513d885613f488c43cf85f60f3a89dc22100b112de24484b6a27319ac2ca51378d66176289ac22f061d422e2098dc69d471e3c075812701d23a8c845513381d63662422c8450ba5365e28785711b2d44c629d83e28f8710643e1512f87d24022074d12f00a603a402a512f806600c40788bc500b1097e12f8076a25b04dc6f6512b8b16175a894c30d0c9d449e84f8183216d44960ac8228a2470fac6de51218efa447e2119034a23b13e483a511b84c621423aec7c90eb940f6211903ca233104c22851178146007266ac41f19a944560138f56a227009473b51119ca21c3a3b7c12b0edd443e434847b1291443631a864aa217391c0bf84a507ee1692883c3e7220d442613488d2a20f14ec8044ed5892e024476a8c4ea20b175c162839b0b26131c3594fe389263f8a881c41707c9440636a877f20693d1620b83e71e8910f6252841f1ba610f287fc42321fb046c75c90398e1a40e2788c4171e2143ee0ff80212129425e0a1842709c2122484b50f98132043a87bc01f1e9d43d62118fd6a1e7109c04050f188561142877c45708d143b61f4844e9f0f12247c350eb8b1217742d250e987d2439e2088daea1cb00bc75a50e387ce0f827aec1431eb91136215844ca1c30a3447350c1805e37f486090909e3b066482645db86aa3c722eac3810cb60c4c3f5869a858b176c20285d482e70b140b98fa0a1bf106c03c4c4f8132041a3a8c6b50ea20e3c1b742c78c5a0b1a5d8cc4f176136360ef85c71b19102e205840702f2066426950dd8c3e159c862c2f70c913ebe1c090c4881b03047d7405b881a101c032805b0519436e16881d4a1b318d42df46298c3a15a4324420583b60812265c629058d0ea6179861d065a19641d484cb0cfd0b1631182c4a1af0bec86ac63d05a93f8637683071b7d32f665e8fe117b9434e064816ca1a318c432550cf8b921b2432d9016a19b0e6435a469d8cae1a7278bc3910bb1073e12681ce82af055c0ae8f16a197019c1aa8dfea0ff045c07c4e37891641fc71b806ea193196c34e4f77803e009c7bb8040a18b196c259869c90a718dc4294739871a0f2a177c2ef0e720812429c3010ca11d4e180863705a91cfe3a9873f04ed2126862885309422122863c6890b754316862849d093e2132862c81d0936209a373c805003903de18386e701ed430e2f68444a1830e5c0298055206603bc0f182e4a17f18d44df50bd926a42ee6f1865300b1425e84b84b68f331c7c3cc50b986be0f3285bc12100dd42d615582ef055942ce11c8e6ea16308fc092806e9e93008c7a450af8846009c10090928057044c0354029805200aa713c05d1c4d42b60958dec855f08e41574b0b884e2c2a855c743055501fe01e829b00fd42a612c8076a14f0e7c74c50a5873e048c74c50a384b201e2728c6d51ca1113627e844ca1431564463509f89f210ea84ece43094d3bde77b803ea13703ac02c50998a1e152a84bc7990e3e020284ac423004e10fc7e98040a12710fc7e98e1ea12300bc6d0508f877a423609981aca11705440d240f9827a063439587290e4636ac042807f07e2002407c50898246329a843c2d1039d4216096876ea10704cc1de8370a103025c07380b8a0ff046c07c507d9baa01ba83dc43301193fe61fe8ff885930bb41644c558cfa162462a475786fe1d5a2a3c1dd0a1a151a83cc3610d2141de21085e1088141d62ff8444a0e7)) (q (ReplayFast.packedGroup 6 0x231282cc96b118e157c4b850378aba15a446150138d1209827e7c9310b8a24e23a6c74d0fcd3f36024801c9f1f105c29a85b48e8717fc6ed42a98e860aa27b8c10102712c2620c912c8ee7038442f433191f2241c19889268b33108c584877b21e9003e211813d1d6636ac3bd87191c8e009c02f84f3022e122c77a909f094e003c2cc87729ce740f40374b099b56369c692480387d6089c8298def00b1153614184352255110e19488030f3d017605b82ff0175001e683800717be1784210858901123f3c0908dd9213e2e2c3be877b210a1c345b18fcd00d5001e68385e10b121704044805d16a22fec27484430efa1dec3bf8e470daa1ddc2449065000e2fc47b88bb31ce62ff46e78bd322ae15348a8846301b60fbc2828045090a15845844e73843639cc5e9405d8bc21624044805d1f9e2e44221877d0e1a04847c790369f9f17842108fce9ff703840ff80449ee3045c7b84007800e00348204f9b9f3601123c4c7ab0f121694252851d08c60f8a7b8cda722be003c7b84d9781320c6c8ca4211824608422a6c54d049a0b448438d9703a93f3e8a48fe89f9b00148d24f8f800a01aa7c5c8551f993e1611a90990a9a07427bdc24921013b1604c81388437086c29d91d69d7b0c140794ea5843614dc90b4e73804239da6fecde9058136a624981651f9d354e7fd87ad1ef53376185823086230c440874c71a2de024a4aac49302ca04223c0ce25162d1c9604c91948b87122c08b8e70891b19d48f2442584a604bc80942118cfa12aa0c9c42f08a103be2888594811303bc044802f1e7103be017808904323af47c580e712aa022475e80ef01ce01940178f84811302248728d0e81b304ac7714089805e3e2c06c80891e2a3b148cd8ee3224621440888237032634246868c9d0bc2110c3be8e4702fe473428e914708c636a20c9ccad1a9e354c6a88cfd0b1231c20accee300a602bc82940899f1634245ef80d90112064c64e802f2246318427481590006008c8e18cdd0e4a1e047ff4193a45a341a0acc48d0282044c02e842520b201ac007870b0e1a1dd48b0877d0972170c221408981b23e2c01790e500ca02640ac9123003a15340448e7d2296036c0778eab244e100c04585050276341c64e842509d6084481a88e90f0a172c398895d031614cc7394159a12237f413d8f8e81b33e2c017815922ca3a945e2822303260362583c023160d2556912808b04f609fc7c6421189d22552044c211044600bc03280991d2a45740458403011209fc00e8ebb036604b4309831ea46f14442ca860d0a8548d66018647166148ce23d886aa4633b043c4522f9fd601b2916c3e9218148ae0118fca819b033423752298f5a47328cdc25323353b168488dfd085e368c13f8ec4a44f019413f9018a44b48940b84c718bba31c20b4c43302d104565f9811517914896017827f01160e3415f52098242482279dc0c91e7547c60a791f09f1b452c7c6522384aa47ea044c4030112043a910c0c902e1487e087810902520c7a90ecd0d049232fa833c13305a20da27e2cfc50219082e10b820b05c9349609e8d2520cd485616d9214a437046c3e5521981c2327a90bc5b70b72371c16082bb0b1a3f845a0857ea42b0b641494fb58132049c086468b84aa16dc3458fb4a4270c4487c521182660ee40d647478cf21d1a82bc25520ad483e1c482bea41b109c77b520b8132049c05a52098236312a903c13d20cd481681e806aa407108c7f6502f885212340a3902e9ecf01547b38058a4030aec160838b1bd241328ffc2e51f760afc8fcc38f0bb13eee13e91f89f173eec21982dd05b23e2a81ec70d207947f60968ebaa3f70eec16051f985020b928fbc24b16f147d66c882ba8313005401a8188a3e707d47bb4e79804e048473c806a9ce704440864e179c2e01aa365c6971ce61b143658958a3e304a40d251ef9e1e1bdc4e0860d0d6d47b624c840ea3d70f1415e4cc9849233226fac3b91be93dee33a8f7aa3d3005402951e7890225da4d3c5f1134d47962c485df0b453bde0138ef6a3c712242514c2585a2309200dc01b017547861fb84a2a3bf100c1fe844e971b12245c64c25984a421a8eec5f523a9476e1258c28a3b30fb474ec0eb1d393dee2ef8f7aa3af09348a251d588463f2a8e9c5e118a90bd621480270e161c3c6d586d50102020c17a803e86e309341b851d187da47228e7c5890bc2169a8e6c5890bc216928e5cf21021d4726280845298ab049462a4479827609b423c42f581820e0c13982f4a33307b480c5185824239c633a8e70a2a30b448c250818bc245427bac13b1ee9036606c845788d2184422b9199210204cc16a4f8388e23e0a8d3c1130315025e04b91a680fb0e241a6807c9aeb178c2f98d74a0b3044c82c91c2a38f06c400e51c583de15428e1c1131ee1375e6eb905ea3830bec17251bf8476331a8afc42522bd46f6219815b01251dc62c48770a377023400980b505f606928dcc2cf01793f562f084211fa946de3d6843aa36b0b3c18751b38efa2a6a8d8c22901e201628d7c67d023a129a8d6c38b0515064633e8190a3570e3c35a46dd8bee13d436e51a98cd60c8a8d3c09902e11b761d286750db9411e0129046a34b01848d2444589d611127bdc5890b4d3b36120867d02463b32291c12b1ef5143628685230a89469624590408cd3) (ReplayFast.packedGroup 6 0x41a431988f305622d04316860f12261e7c1ba8903074e0eac05682d510e20b640be80ce8c670e742e08973052a09b42e482bf12f6084c1128d470aa6244c307879f1fe110362b68977082a37b46d1829512e6103446482b1056e23cc49382f30db218cc2b1855d12ca25b42878e2c8c6725cc21c81df12da079c2a287cd0f7a18142e085508a8b19247d08621120602cc4a241df83be171c2a2440d92e615b44bb84151bda42b46d1919b20d20a54659843900c607d417b8569081a25b40ee862d122618cc15988f30b8e0df42a286b90d821b5c4bd895b071e0f2c16e874f818622ac39c85068a8b18143dd87a50f92151430486488c67466c20a90ad03ea018c65990691b4637b42b68977081a25b44b98569124e0afc36c86331a3e1bec27d8c9f1a2e31946808141019f033c455463392e625dc49386d907320a044bd86f50b8a361a316c31d0722483a206c6331f220bdc0fa8295087225cc31682e305b60b7c0f881ef063a028400e88f3057e36844898871014e0df41e5816d12061ae4455840d22dd18b62a78569198a183c28789650372240c16a82fb0c5918ce14a843903b2076c47982b312e618b649386d90ad238442a889650b8220ec86e456d926e41a48cd875312060a542b685790e9e18b44b2456da0d2466c78a856d119243642bd91468adb328c2b689650aca25ca2b6c6330ada25b42af897299471d4c4818cc50372259431983d9137e251405c887101a211d44a7474f8aaa15f42bc8573119225944b682eb037207743a74757815a21c239cc42b082a42b48cd831d122637b46d190691966018c4b99087089e13ec3ab89270e72341436486d912f625dc26286651c6a1ac42e882be8eaf0acc15b900d209a0f2c47988c9120621c4173830703b603044bb87570f9e45bc360847b12f613044a747398652240c056875310e225dc0be86d91945033e20a90ad064e0c744898ded20d232cc06791e7124d033e6d19069052a0c9c03182b3056e23cc46481db06fa030c06980cf1b4205bc261c4fb210d030e4b9817102da421c03d84fb098e130c39c8f1d12f6253c17388710b92030a8f3c3270652240c05980ad0ea625148f38870819f0c9c16e82e301a60f2c06789270c1e0ca47f8c2d512053ef618e831f0132125c7bc422b85be0b64115472d84c6368a390c1170e4204f4001818b0e5a3d3a0b3c4931fe2148c0b38f391f79499e7d885ad1e693a362158e8ca453162c2188f34a44317642e981ef0a9d46ce38691b29c9b045c7265041a09648827ead0411fa93efe1f48db09e1b1d6482e4e2ba45241da58ec41324992b5e24b84951d512b4e20d90ac90773efc30243158cb219fc58e8314906f184c30a846b05c6154a419c2fd21a920c617e82e4905f0e64786433f867e0cd4569466f88061014337482d8c4638ac7d04339867220b44178299106120b6151829710750ce641b882d053a20ca195c32b067a0ce456b526585b60b8c0794e0583f6080466249b5936a381257ec69715f935d62fc8d74a32317e48c851938bf2464a1dac24d076929ce2f88a7287530dd41d44ee582563b922e7c4290b9d43ce20a8dae9f3f02647cf505d870243ca314c25120b9117617b862881a3034422e49b9882e26e27bcc0671ef1498e332840ea4c313bc81d50bd8c8e42f292fc4651d51015e29d822107c6075c0588056a4bb1c343be90749eaf109c02f8dab0eaa00347ab525b886a023c7638baea4b313ec67f4ef5823610a409e8ec10e163f9c00080031de9495e2318c32a2431c34890444d88221132702ce051a05395e1f58e569a4b1df4692877a9007106440150618042418258dc1fb163549560fd904e9d7f10fc7e98ebea3eb3ad401a828322f247d2929c01f1f95494601090729fef3ad40478ff6a49f09742dc41bb847a06ea926c42d08a1492e4228288a493174c4228e809bb717a41388ddaa48f09242ef85891c1549166ee910d07c9490e38b8e909f4b10a47d251bf848646fa46ac8d911ba166c46a524181d604cc0d2523f8c8e2c4a583c125160d48f61218ceea47711b430b854ea473004c02a522d802a01528a5d12b05152bf691c8afd245a452a91cc6c10d921af457f522d8db21b143678b4ca15742ac0415227a2c604847ca8793000248966a58fe69b2f125c6cb52178a3a451a8f2c4631e6d3b461418ed08a230f841ef863f0a22150a692c7231b563492230c61908ca1182226c3e908990bd63858dab1dc20bd28ebc5890bc639b28eaca6d14d20f928c2c48f0922102421886a5200a16e42e986851f653b3627985f9213e1df4723817f1d993b9e12190b70e261c4442a8dd31dce0fdc8c251c382363ae28d2c421206946563ac8312a147007c0384f39825e428a28bc1eb0a2e153a765c06f0e261c4442a8dd30b533b2c2d44edb81d203ac79c82191db5115e22b846ea2df15a47d051618a7e44ba8afca4714861b0c516515d8192032c046514b8d76249a365c6cb12b945262c6851a9c1719d470540cf8366033c172512b9bc20e5c04651239eca015a879c65b0625131626284bd081d43c629f81d0a1cb046c0355091804e04f477a80031ded421e20a90f0a10b009c8795065918a22dc14f88b084f3008c8ea40c3818609e281bc5f1004609246d283f31f9500a601487668ff31fec3fc83290ff925a681b89690ac2)))) (q (q (ReplayFast.packedGroup 6 0x144e289801c8a8b187c2b186488a331994357446b80ca10d46e6444387ce439a206c4f31fa23f5a1e5c6a9072e134a1e0c08d006a11ba17cc3630d2102fe05f82f90cfa0dde78a8d0c85f3466c67d42eb88ce451a173c60d14d50b8628981b28593185c3098498858f391c0bf85a8846b295c52785c914b1077e0d986170c2614648f640dd8dee0afa067c55f1511030e06180cf150e156454540cf8ace158459a40c38ad215742b18a84817f10548568da323363c5483482951966018c06186911bfe1ae405f80cf046a1a4c32e80dd12e225d432f86eb085610bc4ab890f02de229c259875319fe0ca447f40dd852a1a4435c82350d26077c15880dc846b18e431882e71222258c0bec2e9058d037634886130cba037411a865d0caa184c164865f085a05f2164c37506ee238a0bec6b9087205f40c2897911ea245437585c70652114c2be8d4c82fb0b840be88f1059223b2170c97912de0b262ba8e2c846b1a4435c855514da38b41648557121a23b411a896e8593242c4758967046b1e7c72090ce81bb197432a88330d221ae421c88e105c224141bb90170cbe03743f3842d0aaa1e9411a8a6d11fa363447d41df873a1a4435c8295057e0b2417386930c26077c1ba82f90dd61d4c22888b305d610b45a0855f11f90be6480865f21aa0b6c16c8dc885cf18c431e890085931a4435c82e905921a4c31c86311222258c163c79f06521da416342c98d221ae432a81df06ea1e7c19491950ecd077e32e86550c261ae421c88b5122a197c1bd842d168224342af81858b8a0372067c0bf073a466c78a86910d7210548568dff20d20a5421c80630c8a033c15f82e703be061445a856922de1f343e387bd0e96181416485c10372242c53686390d26184c5a083e70b05077e6ff82e705e6077c1ba837b11ee245431e865d0d25077e34886b90872077c459856905d61a4c308861b0c1e19243e687bd0c0a17042ca82f908a2103c27d849885f31704215882f16824532175c4390c26195432e865f120a10b406e8b410b8a23f2173c6910d72243c0c288ff03bf18f486a869305b60b646e4865e830b0bcc0c240cf817e0bcc8cd8f150d221ae420a90ad1bfe41a414a8833019e243c0c288fe819f41a48cd8833017e0bcc78a86910d7210548568dff052a033c2aa856314da242c47d81858c46110a067d069233620cc6d182b1017e0bcc78a86910d7210548568dff052a10e406781850dc2197422986930aee186c32487cf0dfa0b9c3cf88e103be23f2173c8e303be24320c2c2f3030a0b844168329122a172447142e191c2172448241858c0a1eec3dc87c91c7e19247d0860711c2405c48240cfa0d2466c41980bf073a3c54348864505e61ae414a843914da033c37c81850c0a1eec3e486491f42187c47d4185a3363c54834841500c6061432f91d4830b170411a84471f9d033e322839d0d221054370865d210e11442298a690d2610b43088f0f05c237dc235804f0f8102fe8cd8f150d221ae420a90ad1bfe368c8348295087202fc15882b710662394491890711f2033c49282ed030a3e840ef87cd12421ef430285c10b9224a437084530aee08d20c2c5550ac629b448f40cf86fa248c34886b908721b7c375892908a2114c32d85c9085a15f406e8a6d046a247c2ab8920817f466c78a8691082a42b46ff8da320d210e406780bf05ce0bdc17590d512021bb447c40cf8d221ae414a88b7118a22d437182b30dda232c45888c70702196c2e480dd0aaa158c53688c0817f466c78a86910d7210548568dff1bda41a414a8cb30872018c05f8923120e0afc06789250ad206143e287cd1c7e1ef417c86050dc20e642e090871e1d0be649186b9087224a437c83810cb613ec06e85c512423e4486480d7123612d444e816f072e021c04b801c81af20ac00e80d708dd06162b4916f0c9223e431080b31231033e49186910d72105421c86df0dd624a48438451123a3994216842f0c2605bc5a0889d12423ebc2af85c5019d02fe8cd8f150d221ae420a90ad1bfe368c8348cb30dc60acc37790d70dda0f048438451085a10bc0b780bf12e222a44bc88f112b217242598c49191e04f465a40bfa10e10548568cb308a210bc0b780bf11c623bc44b88e911c223d47d7818522dd02fe14a8439017e245448788f70b9215a441d916e817f076c8438415215a32cc228842f02de0a5421c837d017e255c45389751f5e1f9c17c847d10da37bc4a040bf86fa076c2b480bf0cb605f62e480dd8d36033e30280c58f7a1fa205fc569115a24148b787c50f9a1bfc39d80bf0182081c439803b01e5030e20a90ad1b46466c14a8cb30ada25dc4b980c501861ae436086d90dae25ec493895b1a8e0e3c15982b712260f2c47988c906fa0b740ed874e818b0bcc17b8927056e2322061c40d12e610542aa856d12ee37b48568da323360a5465984390a8a1f143e687bd0c0a1704067892705660adc47988c90c5a077c2e481db122625b44bd837d071e1bfc05f80c311561ce406286b7106e253a067c295087210342aa8973082a37b42b689770a8a1f343de86050f9e1bf439d87c51b46466c067896d0b8e1714479897b0562351c464891303ba1e7c1ba86ff040e240c1d580dd0ead033e14a8439081a15544b984151bda15b44bb85450f9a1ef430285c10f9e1bf48568da32336) (q (ReplayFast.packedGroup 6 0x7cc200875f07ae104417f804b01e60ebc1e28f2f0e9e47040f8857f07dd045606780ad05fe07cc1fd8eab0666100400e83fd07fe3cd42088ee3089204543b684cf06820ebc1e291c10d2206bc1348c1b04110d060f983fd0ebe100400e876d08920fec06780ad05fe3aac19984cf07fe3cd42088ee3022a0d0407983eb10a6205441b8de90f721a443688d7e902b06bc86b8269193e08242798cfd1ae645f46b6433383320cca3b6c44903e60ff41fd82ff019a11b430882d5035e20dc6f48f1d09a511260f983fd08020fec056875f019e0bfc0d187a111da1124044911701460ccc3b686e90a0a135c6f4846d035e184416a476d83e61d7c0d184490a11186e3b688248aa70cd44f74209941a28bc30d89ee83e70bfc0f980b1105507ce08a80ad03e63cbc2a98209111d154e056811501622212104c47d04120454056888684130bfc08a80ad0ebe068c3d088ed009e1fc440e911683e70bfc08a80ad036a028c3af8341052a0f14079803b009e012c0f985530dde207400e88151046209c17b845d1c32082240ec1c1035e48022a9c1f305fe02c408a80ad0ebe0f14079804b0aa61db640e847d104107ce3af82ff078a03cc027804b03e60454056876c83e7214c2bc8de90ae606bc0f988b08edb20942a9c76d222d07ce15981f2857720744128473103d045608a8111019e028c08683fd11e104660888072822b154c08880730232154c4248341022a0ebc05182ff23821d3c8cc82ba920324045dc811d17e524060928d00916306bc0e8411991620bfc08c853b1e1522c62a98111019e01cc4588d908233154c08c857f0ea60744797876d835e37a208cc1190aa7044477182ff1f5a033c1a08553075e06641e28901056e2124797876d1222047417f8bb9121a0b92488c34117e64704486c7670afd1db62a980cf075e066448080eb046e036c092811b16c2470400f808b0eda3072480c111189d154e08880cf12020ff42a980a30219154e48083ff07f60adc424811106820bfc5d888f51dfe3c2c16a87530c1e15fc3b391ff0aa5242e88b804b01e5240608888f111ff37b45d848f18222033c17f80a31bda22c447891c09093019c03180b111fe2ec40d1884891ff0bfc058806700c643545d883c51e221a423afc7ff0ebd23c6627810d033223c419948fb93da282c19a8a268ebf1d7c32080b107c523ce5e28f668ebf0bfc16a88f3075e028c47d82b3056a47040d781ed0ebe074247dc8f305fe0b541d780b104160aec0e683e291f325744a484b51149046647582ba822b046408a8bb88233046463d811f18a1046608c8113195123ce47980cf015a413417f82d51dfe22c444146d1a2be23e436886bd146123e652486d7145d23d647a8ca9022e31ea47ac123023a3142479c2ff05aa23cc10c80f291e70ec47b38f5086831554429834091e3100c8b5483f9442282419a89ea8f9f1f3c41c89dd0aba277a41cc569165d1f3e4f08a430abe28fa199c38d0f9d0bc61788839107e0ccc41348ed80961e8241bc38f23810d0641b834091c7012c01c8e3d0aa120de471883711d625a2471c837068223ac47180c291d70e2c0f791c091c70d0441b855505fe41647dd8dde8f9f1f3c0b648b1871a0ebc6278bb08f43068c0794341868220dc15d4341906e1e841a0855505fe07040e6880714de030c3b391170096153c2a880390b2210d48ff4837868208647a8834103961e8417f83af1b3a257a3d0c3410aaa02c417f851d106e086445883af1b3a1e84470ce5307dd22c641b834104323d4241bc51d0aaa02c417f883707ca0fec1ff88b10ece47fc2a848b18a3a030a438c767238120ee4ec8567143d20de28e80b108020f921a0c0b10682100417f882b9e160f921a0c2ff05aa183c05690d70ea63c2c2aa80cf106e47046f4838f107621c42a7834110562bac5198b3716722cec19986bb1a0920ae415896286830d0468288b10ab64282458c96b0ace2a3c35d8a9090e30bfc16a860f0ea63c2c2aa82310a9e013c3d08b11161a157458747a18f4224c241dc2ff0ea63c2c2aa883b056e08c40278a9c90770bfc16a860f0ea63c2c2aa854f018520de17f80a30ea63c2c2b68767018520d651f855b13c10d0641a83350682275c2b38a12906b20d419989e30ace292241acaef0ab6299a415c56111811f3e7e281068f3f28e4507833513e11d9e0f587668c370cd465e40cf85fe0e2430d879f05a9030e0618a8d167a033c59b476783e2445a30dc38905fe02b430d87671b6e37aa24fc4a1093e24f2286c6250b36172c28647679c260bfc1c48767222d1f06125867d1d95186e1c4861b1d760c7230dc4030c351eee1c4831e8f731ee43dd8a29096a28c23ddc4b3096228aa3dcc9cd139612bc4e9427b806e2c12045c03704f6022a3cfc60d063d1da624e88870936221224ec891128a12744ad4767835e0b923abc75f1e151d3e17f82e503ca078488b456d83ca15b23a5c01f1cf11ce62f286471695174620484d7106a17441cc84fb0d611bf62c9840e8d5348943c9464987d600bc0ac46338046061a316c4fb1c5d12a624584a922e1188e276867522e1187e2338f6a8c370ff47de460782864832302c58b011e0a0c2a6856f012217646cf85b48b53192c6ee86310b69160e21791188afb3fa40908e0e8aef050c7d24575838e20ca2b6c1e10039) (ReplayFast.packedGroup 6 0x1db433f87db0f9211744eb804f14110c4e82e89e485e30df418941db854615a417b822b0f8a1f3439e873b03b62b1c4758aef03ba081c01d87a083b70a8c2e481db070a09da11ac04906ba0c9c1c0865b01ee403c864869b01ea12b41a0823514ae23ac2e28a54845701241ae86210ebe43142b081e51685083632d87591c7e03dc80790c9041a294a027c04f0f41083607a84ad0681016e02d8821041907ce1c581f32031016e058805b07c5033e627872506663a5420180ce841f381c11e8bce841b18dc02482ff10a6193c1de83ad01e6470410a8f6680b701241ad835d05fe016c31b864f0de206da08ac4231d7d016e02d811505fe068c3d0912f0a110456024835b06ba06da02dc04905fe0ef4079804f00920ef41d683bb00b60ff41f2405b80920d6410682d103ca030c662835b00e60d1c39281148033006402d833883cb01241ac835d03c90836024835906ba15fc0f2c8eb23821d9c19c801883c346fc70341cb83463d420e2c20d1161045608a81bf837e2ee40908c50837f045c08d8bc8819f00dc06741b788161da208cc6471771045643b8889036e21e2067c2df00ca40646f040cd806e0232025c4010ad9012608a82ff00920b7c1e381a3009602c40f081e50146033400e86e7101a11f440040cd8ea6083c429404b85fe045402480cf0162012c08c863d21aa0b7c1e38199033e0f2437181a3019a06fc268846d0c2a3c4434941bf989e3bcc25840cd895a0334224411980960bfc08a804905be0f1c0d184b281ef0dfc724404b8096045402482ff05be0f1c0cf81a301620714443404b80960bfc08a804905be0f241e3819f03b2033c3a980f70dda06d40d788530232072c88b81f3037e2084448888d10f6224c444850d111506fe2c08fad037d072e16f801100b61a5208cc1af03e208aa025c55505fe045402482df078e067c0d180b110a6186c2aa88530ece1f3a024c04b0aaa214c02580ad0146046408a82ff00920bc420081cb0eae15d20e5d1c10232028c056804b022a01242aa838d07ae072c1e188e3066d072e17f8119015a072c02541bf93b220fc4ff89eb052e33b2024c55505fe08b46f98049009e06fc40d801c87870f0c41a8a3687870f0c4ed855913b90f0e2b0856714650bc602580ad02320bfc17881cb83963c2a178c0b107c9072e2aa81cb1c221f3a025c2ff009618f417886ed0c9d0c5e2e4901685e30454025831705e202b408c80b1110e11f4442431783461bbc1e642f1823202b444741c58da22212025c04b106e071408a82f101d61bcc1e642f1815a02c408c91c105fe03cc1d9874e818b12b406687b880970bfc06280ad023218dc3a981c10c9e0f0c079804b04571fc488b404b8096220a0e2c0c5015a04648e0838d07ae20dc08a80cf03460f3435c86f110f60bfc05883731f5a07141788a0f139e28ec5118a370eda0c5c4ed81c70456013c50d42f185e2223218bc65903b60bdc86287c50eb238fc37f869d028a0c5a178c2ff01620dcc7d681c51126166c31285c9101e1f943f387e90f2a1e943de8d8d0c060a74290850b10ee222c6ca8882838b28545268a07144e28e45228a490cb618ac2e4869b0fce1f2486289e301e6013c51040c5893a02b408c83d7106e045406781c50a3a0bc440a879f0936068c1e685b70d7203144fc8a450b3a33d2062c0c50b4226d45f740c593f627d42e4880f0b360314301449b816223ec28e8553093627e45ed85b713691e7e06783d7023212740568115038a0bc440a879f0532291419a8a108f3f046405688788c4f33b47498d0285e333b428e88791d2616dc68141c5893a02b408c83d7106e045406781c519da0bc43a9879f0396189c4f389d5053a27d23cfca0113e20a6451a42f199da02c417f88891e16072c17886279d26340c29b8d0085e327e44f689fb13d227dc4ea86270d763c343e290c4838b02b408c91c1019e02c43cf88fb038a068c1d985531e5e11f440e41c585fe3c2c0e282f0904315e442942f1819e046405682f105fe03cc88b804b107d20765098a49066a27da40ac9fd140e0cd44f3476d8c42189c524475f8ad2431224ec119022a02c424e83cd0346067c3a7c8851e5e4122368c47d111d127608c80ad0da2409c08a80a300e602b4131849d11051b4617f83c301e5154e5068553145d15d6444888f0ace21da24ec063009600740e08072866f20ec50d4119a3820e340678111189e0cdc0d1811102320ffc47f411985fe045419b81a3079a1bbc5d8849d02323eb42ba849f883616d224ec33703462ec408c8115093e0bfc7d68115066e068c1e68bb100c61bc40e081c7093a23b488b449f8b2e098a19bc11123820e340678337189e127c5d845759a06048c08e8c52896702c4205449f8162102c0888115066e0f3437680cf23820e34627811105fe435403180731f5a15d40e0890b093b29bc2c288f48817044424f849c866f033c41b83d723820e341d98f2f01d602c419b914f081612bc05180b105fe00e43ab83e4895f0fec1fe84d2866f044462784af19fe12c48138cb30d22306c484833712b512be2248d930c22185434784af127a12844ad44af895e12cc4bc847d128d12be450847d1151112647c8449115a12bc45144b19d0633fa224c4b1096625421ebc38b23810d060cc8209871a05c20f9c38b03da470208ac0a3022a))) (q (q (ReplayFast.packedGroup 6 0x5c05a435d897a0d7200cc0e5003118be317918283df174c0f785d88e2f105c29f85b88dff105c1ef46e78a2e0072315c4231a4a1102304c58b0ba5149e34085b48a4b1494304852683c3083c0f08be68c4f189c4da824117b5083e0f0820e8c4b18ac31246d18d120b4412d90828d7f40947a4469d8bf2090c7e54695877a39820aac155224919fe6d585890eaa00346e2464f8d32232a326c23b1f9518f616e82d902e903fe16c82dd032e03fc0b8463786d62a64676462b8c562a9c35d8aa48c571b1435f8ac08c4b2b1455486cf158518867d892288c3b0bec18181d28c370fdc2d144df891219d426f460583f600842854603825e094c03945c985be0b6411943dd88220f722d0c58b082616a22cfc493021110f626e8489087916761138ea101e1166e208858187ce370a2bfc20b057d126e2c4849a8adb090c6dc87ab0f6636ac6a58dc50002417a2acc23d19d9154e78f814f024e100c76a42d39d920b4a290c42b091e103a28ad03302e9143689581708a17009c58c87171b890fb61f690f289a313ac0c344b3886a47d224ec2491c75126e2ee8da488fb05c41cd82c50bb214542a7445d8a7e3ee4788440b885a104c2c186051b850f5e2788abc876f094475243ad90ee22341538880870b1b7c8014381860e19321bec3070de220a21aec38f1d010d6e1cb8efa868f18d489443418cfa473a19cc463242d0cde05b80b905a204e210ac5c10d72179434c878081e303c40198031236103c60298055042a03c2199c3c51cc10ca63388f06862b162421483b68627092481d42f78912137478342f189d645c2176c4eb1e0d0a8e3528e64846b25ac919894a84570fac74e420d938638ea103c28b012107ce27084b683cb104487141db815e01620ecc1370689072e13288cc836f1054854417384e210a4855414586ce06b207bc32902e5033e176882c814704d4771405b92060ca448940498066015200cc04906b60d7400c80b1036d013e215844e803300640d182ff009e1e841f48508809f00640d180b1189a1422025c6bb11bd006602781450032128407b86e900920eb41dd86b9034602c402d8359068e0c9c8e081d9039600ec051859f019e076c0258a6515ce117417b85690f7d012e0f2861d1656012c8078b210eb623ac3f2880f1595079632c867f062a1f6c1c087c91656117453d41db822e046c5e1825f1949033e151829914f6299452f88eb0baa171453a40a394b62ae455a8aa108ba0bdc2b486570c3a0e043e287cd0f8e38fc39d87970d36081c2f1867e809f068c17f80f305fe01241d68d9d028a006425080b1127e01241ad835900e6028c17f83ad028a006425080f7034602c402d8347238208a4067856d037e1574425404b8702171480787eb2015006602483ad01620d7400c884d009629e4051856d2381012e024832706ba068c05886b9028a00641a38ae90dd22cb4106873700b62ca41ac8ab701ee0eb417f82a305ee15a4079803b040e07648e0401981ee1ba402483ad07761ae402d8359068e0d7417f801915462bcc57b804b03b6299a025c04906ba0d1c00c82ff009e2b8a00cc0f70dd201241d683bb00324704024835d10b20d6456282ff01461d9c2b681f3168e2a5c1628ad10b8e0a8c67b401981ee05143748049075a0eec35c81a306b20d6c19383810cb608d43e2822b0d361f943ad900f022e046c0f291c10032078c05182c5009601e45e5401980920d741ac86e9075a0eec00c804901461ba40d1835906b60bfc03981f3058a2f2a0f2c049075a0eec17f8d9d03c908ae02d804906ba17242e282f103ea08ac56788eb16890bc6024835d05fe25b44758d9d14c108d63ac8e3f046903de0a286e90d7202c402d8049068e0d74193831305e21f143ac8e3f01ee12845a6823515e103de5938ae50cb6403c86480f701ea12b41a08a5086272d242508b2285e3051402480b106ba0bfc1788313094229dc0278b0286272a540278b1485e301241ae80b105e205141d683bb0d7207d48628561062612840f28b1e862707d402483ad07761ae4058835d04562c92178c6210c3a2c920a2c6e900920eb435c80b100b60d641ad834706ba0c9c17f83330626208c5238145140617542e5887114790516024832706b61ae41dd83ad05fe0d741a3835900b602c437483330626290c5238a450cb205143e2861d11d60bc44ef804f14390bc641c90c4828b0e043ac8e3f05e2403c864869b140603d425685c106820a2c4e881d903c605144ef82f70dfd0c4e17f8049064e0d741a3835b06b2016c05886b90dd20ccc18989f713f227ec30e865907020cdc3e28e3f0d36203c2e289e711d627ca19bc9f70ebe275402789ea86270c4c17f8049064e0d741a3835b06b2016c05886b90dd20ccc19b8a4d06721f141be89e3009e288219cc65b07021d6471f82f10d36281c2e288eb14810cde32c859f0cfe1db430e8a2486270bfc024832706ba0d1c1ad835900b602c435c86e906661f6c3ea87dd0f921d643de831303ea0cdc1be865908ba0bc450288eb0f9e0ce21bec1f500920eb41dd86b90162016c1ad835d149208ac5134339854611742cf8a3f14961714301433793ee11744fc43138faa1d6417f8049064e0d741a3835b06b2016c05886b90dd20ccc18982ff00920d6c0278882866727a45088a15142e282c509859f0cae) (ReplayFast.packedGroup 6 0x15c42e944a9823612a227ac4f507c928560a7852289eb197c7fa418d874a13d40c6454d882e1532509d0e51fce312a3f7c4171d4e14bc2c584310dda1aac7fa83ef0dfd1536753843505063f0c2c5841708d61534032862113f627d40f38e111d020b8c16d8ed10fdd26e67fa910288bf00bc20b846b00ca14bc50989b908bd278e2c584171e5214fc4f083ef13c616d2509c4170b1610d423586ed0cce3ec47cc849894233a3c8514a0f88c628360909260941708bc4574a098932077c22fc45f0039281e4f08f031e21281635586a10a0d280e04d809909311b8632e86e10d1d1fd63fa8809054e1ff2500c067102d27fe370900293fb492c2eb47b58402048c1cf87b493f7019c7cc840e907f106421a806500ee406c7d48b09050a20fa4a3c1ff199d029e0d880650312471c0e99117014e02ac4a349f981723b144a348c1918a23042b188c693ef2df47028d3303fe33324fac2df1c2221124f9c06713e5275678f89d507fa3db422c8ec91d4d27ce04c824d05a227a48e38531202927c610c8df490473fac41149ef85a204cc05a40578a76015a4f6c12519d927ae0928d0293d3365c7fa915693bf3c4423384651e7a277a4f3d14b1bc127966cb8ff493c73c44233802f086a01942c584170a7e197c3478ff50fb206c48e387171f8202ac0e949e18b16277e12d871693bb2eb44e98bdc93b719e468149d988f624d24ebc4dd23c5275624b8f1e93a7122c8d7431b82520c6c085493f8b1e24fa0eac1d509a620c24e8c41712911c9e20b8eec84ef053c815414d84ee1c9c0a646f78dee3f6a4e7c33f19fd193601185ff0c9927363e08cfe939740846db422596e23d1c674421384aa40b2049c4330426089404949c38a06255a4bdc24909a125be279812122a525b6011823b09a125ae8f2910292d3046c449469d803e1a723a3c1250e8d259e2c583f492cb44847a44961a24240023dfc2430f7d215e28e88568d5b1ab42ec495f8912137484e8bd085471bf41514135826a09624a8c4f31939252e051911a8f971f2c54d493d927a0aba486c90d18e925263108ea68f2b37b403b8111046e1e524a3d1b914e10bae7c782eb11bf10c437e88df0d1e15247d5494589d619f48f08e6c8dfb10c437e493f8922103a49ece331379248612d91448ec33c4479a87611f1d245609d8cf31fe6317a489d0a91a011e563c287310f0630dc21a879491f7166406c8c6684bb162c12e87168c37186c19c8210849f04ac127450981c2142230dc67d0c3623ea488c8e319f20e8c6764247848e19f409182c68f2b00bc7358e4f04da04ec1558795031508a61148f8c921b02642cf8d3892170a24162490388ca365c75440c9819201ca3d6c7ad068123fe0978ee28683091c1a048fb8cfa396247cc463042123d609588f181323e7c7bc48eda28e0bac76948cb88c6232a46fc4310cbe237a259c41b04ae12cc79948eb882e11ac24380651e8e18847aa83e5037e3b0a284c50910d1238e1cf8e8891bf10c46e5840e919719c420640578f36015a458c24d23f51a0e12a86832009224e2fa84f122a5222e32f8498910b118c881487187d614ec110887122760f8c0588f6490e30fac6d948598306439222ac5f108a9215e2c385a48f971f2c3bd48498cf213c484e8bd6907f098c0178fc11f1920ee78c841b08d604046f648398cda0c8a41bc38f0dc6400a049cf81012520d629f85b6905b007c26848199fa62a6a2d3c1251d35020e33e85a71cbe46da020c4eb223e3f943bd877f01c6037c6d586d50102020c020838303ef07dc39f463d8bce43ea291c127189d079e0f385711c2105d677583e081a7051c213811b1b59032604c852302123e7c0ba863d0192034c7a08819016920ae26d8d4e8f6b03843da8e9890533f642bb47bb8c7a3cec0ba41f1989e3b6424b87ba83d707ac0f8801c904f3a0493186b28acf25842b389708fdf05c404944cb82421fbc62542e985d2132a36dc01f0db6428a2acc2470ab1208e08f824b00dd1f1609087c490431a8437a481d85ba3872293c5370a4d0b0e1618cfc903704bc83548158dc64142407c8011a6635d46b94801a322464c69e47a1834636ea265c33b0995134e16e82e3046511b623680d509a5149e2c78526867f09548634305860a1e8219ec33d067d18b6215862c866b0cd470147f7885e40a217cc6ef05f11fc620b8fde870318c41c047e987d231321aec6e906b90bd600f82f48fcb03b48dd47dd87fa46120c4c0370311015e1f580568fb7008c7bd400782ee001a3eac12322f51d061a98d468e4f1c9c3a0438b871647e23e7c38b05111f361858dbe8f930b6c42b47c7a2e6129a3e2c1431b591efe2fc873a8f7b03843dcc01f0fed1e9608f8e728f3f13cc31547979a4a427a3cac1f501b601423c0c2010a151db621980650dfb124437e41c1838200723b5c03108d914461ff85108ed3162c21685d88ecf3d64653475f8a02064a3adc5fb19f1152e3ab854a8eb3122c7834757885a1bb60f78e110ba50e0637683808eab341411f8cf88ea70b7c2a788448e9f188420b83e08e7b214c6fd80b88a8b0d9c78144838bc6090c0b982710002375a23fc39d054e419212cc25900e50eae700847f09062ad2179c38d0716024215bc303056e0f1a14bc2f307561dac2a24205852e081239dc71500dd024e7b780928e6f)) (q (ReplayFast.packedGroup 6 0x285c2a6457190fa22240dc88768a9b16e470d916c89eb04ac86f41df83be341a264c41709ea16d21d1c70f0daa2c62188c6790faa0e8c09d83110685077e0ef8cbe8307060c8e1445f9fc62d7a1ebc9570d9a2562194c65f0b690bc60ff80210846440458c41df80ee077c5ef854d07ae117c275807705e2008c21a80650ae20ca47a487111ba608ec0fd80230b16061c79283f100161cd428e896b1f1d0ca62c58d2b082e0ca47aa84c88ae3162c6968d59082e3d243108f550e22320c6e98f1322e1117e1eb8bdf00ee077c2a682f1086a01940ff845f09e613c464e857104761d0c3268f2504da0fc40128f23237a366c640813b0236389a2b8c43500ca162c6958cf91e6a1a5413087dc88bf26ec2aa89d11a550f5e5ef807703be153426e841f08bd0bc60118b891e921c343be83d715360bc21ebcf490e1a1df42fd83d717311536011858b086a01942a687a3193a13cc09083299e6a3e3c243832887633fb464e42f1972212dc2b841df80ee077c1d88f490e22374c2c5862b12ca30fc20b8eed183e18cc6208f8f0ce20bc2319cf490e1a1df43a183d704da259c623462ba3663d222fdcf490e1a1df4011858b082e2a6c5c88eed12ce15c4136874287632eac5a88229884640d47e98b1a83bf01dc5ef822903be0ec22b8c58b16c617ec5c943b18ae20ec461a90ff18d90ec6011858b0762310460f85fb9f1e046c245867105d90ec687f858b0762320a2b8c58b17122e4c1d8cf0104aa0ec2114c1df0452008c2b885550bf61fbc61f45fb83fe1f2c7bb457196c61a0c5ae4229804608a426e841f1536061c3be82370e1a43943f88c828453008c54d877d0efe1c3436a90e516be307c0ff8b1883bf162c0ef82290e4e34aa114c5710046105c1148f5500da09f481c4571882e162c7aa8b91187e07fc87d8f770bf604944e78d5e850b009c3e241df83be137420f8023030e08a611b87f11a150276013809c83bf2a6c3bf86d516f630ac0aac0271b9d027640c8dce80ef341c65f809d02aa08a420d8df100ee08dc64e81df0c56342a114d01b050a10d47d4883b083600bc0328f8d045205a42b8462ba03609b42ff81fd055630dc3c1911c83bf02240ef850d9e8e34b20efc5551076106c0ef8dec84ef14340464155813a055413b862b011232745ef8065004618cc7a487111ba613cc4dd88ea8c673274265862109e6284c8818d4b24ad18ae04e8155193a2f7c3158f471e921c343be893d19aa35620aac09d17be055401784351bc209b479f86330e863d24386877d0f2f2a6c6ac4633811233ba13bc4b704ee027404484350b1618cc7a38d2d17fa356411d84f30242122420b89fb110a40ea319c62b0bfe18cc03a8f488c6718ac2ff843500ca162c5fd84171e6a27ec5e891030efa118c72389d70ce24112315c08917d64684279845f88be18ca13bc09d04ee3272282cc050c8e30220f9c7111ba6398c38587750242050c21381f322c500260048dac85ef488c2bd86f4813b3d1c04e411f88461e5c636409d9a0e30ac17b809d193a047c2828d0b0bfe13e43158c608a0b1e9464e42f7813a0bdc08f8cbf103632744158505186a31045d5893d89f226ea415c45f17bd1416211881b193a14145fe8023245d141640d8505084619345ef4505993a447c3be870d216e206c5f542f79a0e32fc04e8c9d023e141408f82f7013a327468587a50bfe07f4415879f18f120ae21182af186e1e0c84f47a58b3231b211cccbf19f608e467742f781b20bda282cc35187631042ff81fd12790bde12287a4823f027478a811f1a0e327417b8505004604849028c2a8a0b309c2cc8c5685ef2eac2cc8bb2823f3c5404e811f025a026481082f71a0d12de20b8f5485ef327412a858b082e3c14776833f200a194428284f30ce212dc17b8cc519b6338c09085fb12bd0bde0118d0902420bda25bcbfd246a2ff42fd8c02823f3c5404e858b048a1e9466c8c3d17f233f46568023023e01c438587110eea398c6e984171dda20ac6a78143084e3bbc7c184b6848b091465f47a5813a327450e8c2717a61e946694a1d813a32742c584171dda13cc13e8a1d0c662eaa50ec4f30c662fc45fd8123223e10f40a1877b0f0a1dd439881f39f0607ca122c24517bd02767a6809c937749747a4496d824a454a3adc5ff0eb5216613085b68f97046c6304245848a33ea268c4dd091239145e8409d9a0e02742688cbf17be105c7aa8f4700461f2c7a4870d0efa25b42118c4109d641d23e5cc3518da1a0e42c911e89a302745ef8cbf04fa008c22f84d08993046c636445f847633ba04ecd071e8e162c04e841701d60ec412a83b92422371c80292411b3e1bb21d8cbdf1a8633ec2648cbe813b10c4203841d0b1602741d8845f0d0633fc63c8c3b02361f2a341c1250992309c66d87cb18ad1326011824509a1117e5d58bf117f62ecc08e87ca87f719c4199427d883e108c61f409d882e095434182132282371c13e822305c202721d8c0992266049c75183d907f5077e235802f086a0234047806508be440c054801d0dce077c264860881bb0a0435383b101b90396168813301ca26ea50dc77d1c8e275a50bc58b08621f74207409d85023eec7cb8db7013a007234ac6890d290fee1fd84031ea616d20aac4351caa05548b24a09823a2ed22b8c58b081e282433086670b6a) (ReplayFast.packedGroup 6 0x132e5f5922b199511fe29f8f0a87570a745d7436b8a321abc333840e865f0fc4783431d851a23ba18bc4f112d90a6e5838dd50e8d096e3cc902e843b0eac36441c7843a0c74689407d80fa013414d825b0b663c442818f03183620140e3429b80fa14fc20b8f110c763eda0e3c4370cbd066657c8b130d8a2c5a03ec07d009a18a414685370aaa06d42cb8f8f0a06306c28c895711d2256c4a9895d0cae149435e81c7062d042e832819908fe042a0ccc923053623ba03ecde7009a0cbc8d5807d0966066428184c906d512ce1288834865f379c03e804d106a09440cc853f082e16d428c82eb06d50c762f285fd1a690876300875b0bd634fa0cfc09d063a019c2074199a21a3c42062c13301d6309203ec25b106901de21a82870d59013603b804d0a5a01f421a858b00ca1d8203ec04d0b163e3c03b8f111e360874296807d08620e2c232852880fb01342c58f8f00ee3c44296807d0d023fd203ec04d00ee41b478d858b1f1e3c44877821d00fa3f844f08a07079a12cc60d85030cc225642648fb5221e34146af832f033e066406244c989921a0c4b886c312e913264ae89590d82255a259c38f200512c6201924883e3049c0f8444980d2132a203c12122cd015e110805688030fac2ce43b38b4201321c0c5970c4d0dd602f867e842b12b410a43158a1e152a107c597041d0a5e36c829685c7017c18a429d85c645aa0b3c06702cd0a2620285d0843b01342c58f8f00ee3c4431d89e1082e14b429b85550b2e06d42e0821d095a3d5446f8dff100e1ff43fd852508ca3fd41ba879d0a52195471f869f1021087603b804d1e22105c10e85270a5a3fd210ec077009a162c7c785370aaa06d42cb85c1140e306c28186550cba24744ae89530d2a0dec34d8525038f1d943f341bd8fea33e2085c29d11c903de3d281250ea5013603b89e300ee162c144853f1e22118c3a7804d0dc61b2c338838b0862042c07b84b28217162c026874f051201dc36586e3071610c4788853f037a43bc2038403083a16e403e84630e2e1bbc3448671043a0e341d9844922ea042c6a784b1081906f62c5804d0e9e0a2403b86cb0dc60e2c218853f070219c43d3830309a617247148d9d058903de1c0833a809b01dc3a782890d121d0c20087550aea162c2dc86cb0d021ae40da84171e223ca438b804d038e1a140de84ff08623d545d881390bf603da0dec4630ce212cc0de81c708c615a46c58817015237fc2688a9f0da61c9c2ff84c88da7223c2b1888889a31e942684685838e1be43538d47043a15a43fc8d448aeb10043a782890d0a2702200c07713c61b7c03b87430e9e19c43d3874f00ee1b2c14487430da610042d986df0b1616e43448f55067a2ec409c8575075a34b236fc7430e9e0a2403b858b0dbe1cd403b87430e9e0a2436f86cb0d0a214c32881d305b60b6428b890a8ea704745d946d38e861b2c3694735886a1f640f785d3014e153a369c3ef0e6910362068c9c8d973c6c03b42898e9e01dc20b828900ca10d432f8a06851301dc144874f1e36281c4f086130cba1f242a786d285131b2c3a78077082e0a243b68a06851301dc36584310e9e3c6c2c58a070c2619743a982888f97183c309868e8d971d3c03b89e11a223c44886863b0d1e140c60d865d0d951e9e7888463067612ce6a884b31ab116e620d924e8803162c3d385b91e561e6c20081c50dce27f23e2c933126a157449847a597e2046c63c475587de3ca403b474f8b161d0c20b85b4843b08746db8fc08e8714fc03b4735925e245c45c89330aca0a9c696472793da2faa36bcd2701691b3e3678cfa8097236c02588dc8d9f1b3c67746d38f9e0b12367c23f17bd0dae60187551aae300c6b28d5f1a0a1d6c092841f0e750b2e165836a8d9b191c57f438b87160a22364cab3133d18ce31986c90da61b644bb46c9924a1b3449346c79122223c366888c8d7725c44ba86bb12e51a5648e89570d922572341c6d70d8e25e21ebc3d712b51936491890f065a25ca2b3c5670c9a1b6436489788c9b25c436289748c6725cc4b886cf124503de444888d1102223c43e887f0ac603da315c39b104d176649b89350d7624e2086c0991e4204322b4c8071012158c40644d199fa33b467f85ff09a1159e49189250d8224a219dc8c10663159c2b4856512c50a260f782890bb1016e198805b065a0cec47b4621899233f22a6c39b072e1762197c125065d14a631d8e0c8993049450443a19e42042219ec6a509fe1be2197c11d177d0cae412881f08f6204a0efc1df15320cf456c832f15c10bae57e914283bf0e741958a9880ef341c03b8cbe813b19b418f407783be097c04e807716f502760ef809d0992106c2c580630862103c24784870dfa3d5401082eb0a9a08e4294849f11be1a1467d83a10c4207ec84a86011a2118863158c6c874330d462381fb09e20e843008e388a9b077c03b841b013a018c4a444c98836162c0318431081e1bf412b854c813b0bac04e81df0b1614d47c791470ce2118c68484b394362a6a04ecc2b1a16027468442eb83be106c259806300ee162c310874f05d60fba259c07716f6077c326841b08d60b242648cfb096633bc0fd8632899310d4031858b0a6a1322319c2390c6613cc1cf8d0b0bfe38e2326c0d903bd18ce7a68c9c8c5733e408e88488bf7351c78b831e8a9b))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc06f80e31b561b546e880811c3e0e0c0fb9022822b04541698439009a07e690e8576829b258466240c1803e009c21181770181045621c804d022a34320a4c9f31a05045630082d3003e009c08a81491a12137424480d30c4e31840a5c9f319f5052619981530ce20bb46304115803e108c68885f51126045418b811b01b61672060c9a70be229cc060877b212a36ac0fc82030102052c0a4873e8183007c0138423134e17c4539877d0ef6045484a870d1b5607e48e18081070603040a642d3851e2f7a13ec601051e09f200dc13306e2093416890670cc61a34308860f08ce006c169427d8bd630c45d4832f0c5209f42534629803e309c13e897a865f007c27586550916046c19786288cab3f8c60f465382360cba314cf070ce20ccc62346278496152a253c4eb003e40d40c3877d04961c348e184a71831182e1268c24865f13c433a832f11251806615828f193a480c5ef45ffa4a22f4a253c9f318510a3e20c8df1051e129c64e85990bd710e41ea44a7851e30ac0078c9c851f10e414784a7189617ac2ff8c9304ae437c87a907301c21dfc01086d518ba0114788853f1e1117fe21c804d190917ae611804d1841129e3018439193a0f5401384a715a6359a253c419009a340c0918ee508c6119c2328f951ec6356a1eacc4507a70134621428f98c2180c64e8c2b084633ec33e81231dca118c20640fb8b12122c21090771faa1df43bd83d507a6391c07d84a7051e19ec339860a8ba312247ab45cf8e1a1df48d2458586323aba2bbd1211c7515ae2f880828a5316242f08dd88a4b10847f642ed8916046c17645058cda103a27bc5e323ae09c43d987491cdd138609184e109ed0e261c4838d21f10286219802f00ca106c7d38e6b1bda0a2c6b88e7d03d2028227bc1430ece15da171c48b05c513460518bde868f37641fb854a80a3465c028423f847e3a1a036c243005a01b212dc27117d1069e3f689b517cd066612d8f42805b1c4c016870a800733bc0cc804d034e000c35c8f47038e1ae41a341a79856066402680030d723d1c0e3807b034d0d1e79f8c1b1385069e14688ef185609c468741999a1a000c35c8199034e08841a384d10bea25c43238d2c89a333c41a3c0030d7206640d382210bee25c43238d0a834f0fac0d342219bc63cbc3298ddd17e9069e110853b226216147978347224506664a581988107020c72f83f7213a10ea0ccc19917b606646658003034e066401182490bea400438691dd0efa30d45e88f3f1a55069e678819997be000c0cc85f70486134435c86750ba203ac0d3852518ad13467a4870d0efa17dc27b419981d6000c2fb85290bd619d429485f70d7204cc0d3819907d6141429484d08a0b14a42fb86b917aa301428281fd0a3e15ac3d485aa89a313b426886751e921c4c38888551ba616ac8b8851f1915066635c8aad162a41e41b280b5017a3f1c233868d0cba1f340cc44d198b2173c26845eb8d7233f433b85d184d61a4455f45258236134683e8622834f04cc7f180991b2e306c2818f410d1a2cca03ec6911b2e1a32001cef31a2233bc03e8d07000601347a384ff1e7e00240d384eb180214945d541a79a0e000c03e804d1e8e002479f8fe3034e41bc3be870d1e9232fc3688c610d9e3b7a0d3cc45084613ac26840098bda17fc6b1400399de341c03e85d1000635a47f18f3f18063224623811b08461efa001c0eb09fe04cc1de81a702763f8c79f800917fe3214621811b084613ac0018a2d054a2862004c0eb09fe04cc1de81a702763f8c79f8bdf0bf2090c00485eb183d00262118c610007046c71b8003001117ae08d84eb14591746683807d0ba22ffc6818f3f21621c343be911f18851746683807d0ba22fc47f185f91766011c275901d13a51746683807d1fc617442fc87a5008e1efa2e8c2410bf204946ec83f387e61cea2e7c11b18b1138e075908c899717a4407407d8aea3d3403e445789161224640407d97be15d4683807d1a5615d402681311a0e01f467c8f471a5a34c47ff877d1c8e115c78886d108c61c9c77744579a62179c665882b099501f6684841f1e8e03ac22b84e31a1617fc35f84410efa1c3403e91551cfa1736436894d08f611d44b890d9128101f665f807d0da242c467d44d188821df438684d12162277c6a44457a1de3c4422b40f789ba03dc8a940c980c60322251c463094515d62ba8cee8b73122426e854a805b30dc3db8dab005913a627485b88a2b3e7c28a452584e214922dcc82921850a1621382848b67340c4818c848aeb15d4686436386c6041a142c01f0509169e92a8cbe8b4332fc1148c2a8aeb341c8d18ef31a0e15d48d141bb83fa147c0dd45759a12341c2ba8bdf0bf2107c2d084e30d7e32fa2d0c4e30486107c81f877d0e1a01bc07590b102361676630915119f515d66838d0917be2dec20f869c87833e241e040c982563c8406445698cba143a2a5c12520fa169a2a3c14322fd14de0708704809338440f380488947122426d867d094511be2448a0c88af11bc16e84568a5308f41218bd48a4f2fec81b8cda870f04f48c542d78a3a08f47154075848601d485b402d8486178c2c48271085215b42418dc50b9e3e9485a85cd03ba151c016838705ad14961468acc8a33214c6fd81d28a1f1a4c534854107c9134e07589ee89a3338460086bf1a61) (q (ReplayFast.packedGroup 6 0x4c65ef8ef304f9011e0238d0a823b08f422a40a3a15232a2023c131023a2f7c7798007193a00242fc85a7193a106402380090a760f942318d0f014642a467d4047823a2f7c13e80470306168400340478012001c2fc85970a7604d48a3804708c610fc3be8e4702fe002400385f9128a33ea13ec27d000e327400485f90b4d09f60038419193a00242fc85972152011c127cecd19f508a611b82a100e6044474c41838452060c20c876d000e327400485f9209e07ec65f853b0a5a23b2114cef3030704745ef4131800e0a5400485970305047600380091d621c343be85f9088900265bd8d0d049e379c0038439009a0a3c1278ce1023a002413e81fb087201344de8783186e0abc12f8d48823b07ec21c804d0a6a451c114846307aa3bcc64e811d01c204c48808044823b13ac21c804d193a0384022870904be1dbc619811d190d0a3e1478de7049d0a3e1278007197e17b40fd904f04fb3bcc64e4275804a41ea127c24f04ea001c5ef85ed08420a5492989df0d9d09d6127800717be32fc2f684210476494a139c29503c209947028a0a84af0a54702822f1189093e21c804d1a1d08262c28522835709540d5868905ee415a051c4f301450816334827683f309fc808411d822e047465541f7827a3d6c7c941e7a42a19420d8cdf70d6906ae29987510d120dba003c00719dd067e31c83e4823b048c08e8c4a832b17246b84183887215d2003c00716f50526249843111e904a681e90b6822b1c34391919d1fcd03b678888cb096501760928dd904960fca00dd10300ba11fc05d4007800e006a071c66b0a09037e20b853d0291030618f866b033d028e83b8e430421003e7908ed8800f003c00380a317be214412987c30bc2108465f8f8b068233ea051c377000e2f7a049ceaf0355001e051843900d2024c0038c9d234a1df438691c309d6165c21c90770efa1c3471d921d13aa3182051c093003e474c67d84eb0b2e41dc3be870d1c76086c90e409388420ec403484390146024c1f791a50efa1c3475c8111024a1e94681814f1d76105c7cc83e0814701a421080931a1a105c1db82451059024e21090fd18c204a41dc91f1029e47f462780ed08060c641d5400f8126028c2f084210182327484f877d02fe391c4a8800f1756186c8cd8c3a801f178421080c1193a427c3be817f1c8e25440078bdf0c3633ec47f8c60818330ac0608cbf0f862f7a060c4d11de62fc43d6911e8147024c2f08421003e25bc0498439193a028c1f791a50efa1c340bf8e3b046e007c8e985e10b12165c90e8cfb07720dc483386710cc6168c28e90db07c606c47fa40a3803e474c0518c3b0fb6086c61340a38aaa028c013801f0bc21084275908120aa424c80380df01c6081413982751085028e2e7849c8127108421c80a3018232740ca83ef022a4694794877f0daa024c6208ffb184d024e64e91a5084234940c18ad30125065664e8195082e07dc0f38baa83ef14d412b8f4b228e16dc08884630ce210320f3cc9d076e17fa0cacc4317fe41cc0108fef19bd030606081879e2a2f7a0c1cbfd0c7a2f4a08acc431ac22ffc2f3863d08321e7c66f824f1909028e2928c9d022a028c8d2877d0e1a3ae4092843907de3ca48e18093082e3a9c37f852f08c611940c18fe313ca33fa0c1c53d082e170421c84ad086e3cf421e89fb0236024a0a4cf3d13f5028e00f84211886358405181f90bce13ac4f989eb22a5045668685cf1c7608dc29a84171f72440a051cd61190a060c7ff40939906315c31e8c1e8037006c687404184960d1a00dc01b050610d421c804d008232744a880a3022a2f7c20c87c3011e024c1f78ea720a6384477485910bad024e73d8283029205ac04982bf1fee37ac2844149850610d473d8eb5006a05c4104839b0a9a0afc16285930b22079c476411581b22f7a051c01b008232744a880a281ef013468640a38506007c7f481210e1e1c4436a8e6301c239dc823818a8083343c7e4804101ee028c3e18be3022a17c473d814f09ba2f443be8e47029209344ee4149811e0ae208ac7a317c9028e21c804101ee1e8c73d8fc9086a0134032814917be21440518ee3046e04440cb8195010204540c38cff0cfa15ac2788d1a830f137467d867d0ad5052602087a31de62ff208ac08f1da2337437d40f788720134060cef317fd020620c865f14d229b48a340418f4639ec0a78eb5006a00947e48ec70506010404080c104163b42060c01f018217c407b8d5f0ca6320207bc01f00d2107c84980f703ea37d2060cd591906359420f8968810301a421c804d243a38ec386877d0f2e2a6c29340419cf6053c7e48439009a356c64291b32385006e147860104fa108c01381150292165c060804117b213ac88f877d0ef6391c6d580810276061c6068fe3177a274c5fb83b90266006c27f81a8830f2c2c5de89f31db22fdc2518f6c8083009c2118021008103060a480c103ed052660080270846061c0a48f110a7e094488f877d0ef61dfc3868dab0daa470c75c80811c3e0444092813b03ea3da48788f2b0c8606c416883a118f9052688f877d0e1a470c75c8c93024a05220c3c01f004e108c69081f705e213ac88f818720aa1df43bd823701b61c346d591c31d72020462e81250276482c66b85231db20d447cc85bc83ef007c013842309d6447c0c390550ef6) (ReplayFast.packedGroup 6 0x5760038d5682af001c666414d800e339a0a5c007198105160038bd4827f001c5f641358bca3ab2098d12f07d24264498412f89ca0662028c00716f9002e0b982ab001601443a241299bee47ba08ec00717c103de012878e81bb04ec90940c598ea04ac486405d99da19e467c40518e6606ea004c3a51805001e0048007087203da003c007018a10e402e800300a23272062c0dd17be10e4003805d000632742fc80c5083213e400380090f2a26f2062c0c51855037621c800700ba0314004804d01ba20fc61a40dd80ba2faa062c439018a03dc00440c581ba0314028c0510251037606e811d233e2f7a08ec05d087200240268bdf0aea106406284f90846002400381290bf240fc3cf877d02fe32fc11e811d18c2418c42b8eec823b31846858eed0b0e0472094c05d19dd0376062842300ba093c67740c5800e10e402e8003193902861dc9241026603ac0ae80a102ad01760048439009a3434003808900ba30aa041c3b906660cf406e8687137d017602e8083018a086c6854083825e327404184390012013490e8128825f020c00480c5000e10040a6411f827a469a062c007011230ac2f8805d010610e4004804d0846031464e813f0f3e27cc63040c580ba001c062808308720024026921d0be209e465f405d8106001c044800900ba047c61d8c4123b6100464e895110460fc42a5411f80ba001c08f812f10e23512097c0070106108c02e8009104632742008d0a823f020c02e8069087200240268e9f04d2047c2fa8cfb0106108c0048007104616e464e84011aca01cc6ac405d8be233ec02e8082823f01a421c804d1d3e09a446c40ed8432426a06ec07307720ccc27f81448107020c8cd8bde8143004c4e5408381422f7c00384390012013464e8803010623ec003808908720f4c0044083993a254467d867d000e214411b84191bda044404480830be230bc2cc80d9190502867798bde80eb100427f80dd1db501ce1e286a509fe1bda004c0091a1d01462fc8074801301cc2108439000e00240448003193a03b402881c517bd014600380510012022407680a10872001c001918e80a3001c004808901da01cc21084390006327402886cf224e047a028c007001202240768073084210e40018951193a21447718263022210ec3c287310872001c044802f0aea3e9c0b4907b1eea014208fc439000e000c64e8beb17e23b345ff40738012001c039808901da047c2108439000632744b780230295047e2108439000e02240018c9d224e48f468640ed8bda178408f8d2e80e701cc5ef8419215232fa039c07304be2f7a039c007001202240398131084210e40038089000625445ef8851046e10ec3be817f025e3432039c0070c922f7a004cd0f01da00240398135000e3d1c7ff8d0a826b001c21c80031d6e3c543be870d048a2f7c037812519f501ce615800700123d1c03980ed001204d40c3906f0872001c00183b908421df43bd870d1b56060c0008f612481061e21c800700063c544ef8bd2826b03b42108009026a008c38a818380d643940888439000e000c1dc8c6109c63f8c0d58502826b10e40038187000503b600480ed185604d464e8421023e060c03481c58d9e449a0c1cc9d0842047c84f8783186e1e7c09a818317be07140ee8271073e0ab411b8de709ea315a0eecde7199507166f38cd2830733bc67d8271216504d64a88421026a30d408f81c50d7e060a0e2c25f175504d664e8421023e427c3bd8dab04be2f7c4b78001004637144ef8cca823f001c2f685e70a1903b60048135193a10840c38121023e03b48938417046e3c5422e8244823f10840038f47023d060e4ef8c26826b002464e80071e2a3d1c5ef8135029503b621080071e8e179c0768cc48297277c65f41358842047e011896f00e7179c68540099a1e34340048c9d1de601ca062c219049a0312039c4eb001232740038439000641dc3be8073026a08dc08f814b19f614a45ef414b800e08648a04135a0ee1df40bf8c9d000e354c71591cf0cfa047c67d851d043206d414a83b9049a27c47c281c511a222bc14988d70ab607741b982ee823f1c3409a8cbe80e708ac00340099a1e052c2798421001234bc62190c309d234943be877b1ab632143868dab1f4a371409d80011fce3fcc5ff4009829613cc83b85890bc21df43bd8e4702fe060c20c861b00e630d461d811f1882047461382591e7204440048c1e823f10640038e5720c60b5c61340738bc213cc83b877d02fe391c30d8419084234940398cfb1e723182039c4f30bc241dc3be817f1c8e186c2108d25023e32fc0978237047201ca097c58908aa342a08fc4190bc2001c72b90630a3a38ac11b8073023e04bc2ac8cd2823f047c11e8c56847308e40978c608307052c2f0842117be48f4893414b9a1e052c2f08d0c8297052c21084f308821df40bf885104a608dc3e181831a1a108427984410efa05fc723861b1c56334c28f8d448307001c42882370832418c28e91cd1a19052e0c18c2b08421e7c5ef8d0d18c2208c0a54183884213cc220877d0e1a04fc09a8bd2827f487489341359a1a40045ef41318bce200207dd2271a31018605783de808f046c22f4007800e2dea004c4210b12018407d813f1d81001e00380090262011c8578c2a8013001c00485f9008e0804098824324a630e4792841d1ef9))) (q (q (ReplayFast.packedGroup 6 0x141c7b38e850d4637a40c082f50cdd0c6618c81c48637045c09e9231230d0c6605f8bde8623374c10842f7825a477c7cf42f587220afa178c56111710bbe2f48ba2801b05dc03d8ef300190206031808084af00ec12b42d78046491a14ec2951345069e14a81a685371024258423b9f7e0132112c2ef0c11088e16d829c84270bc4802409f892a027a106c769009907f6205804c836b422c026415185e211aa09acb1d009903a66d8804c80bf048c1884047882e27ea006c00d17be071488380e9008e017c8b08cef00db2dec00f87811a15017e8838cef01da017c00f8ee10f021c643868eb11ac1017e5c982710852017c2f48b91172a01b4244856d090600142ad877081db0fa4897878f01d6004c02c84d3039208fc4694047a20e11347f180470a7e33bc5bd801f1dc2142c3c0871903ea1c34490890100d5011e2269107036a33bc0238b931ac20bd4758404781da011c5ca8243005a01ba076c01f0f0103a60e2841117be00342e08341026a079c0789107082249142e0834101da05448048c4d0a3a426423190ef03fa170449a80e9126224cc36c91ab219a171c56441fd8f8a35920a8c341220e104492285c102a213b410984470446177c2f28d1c8363197c346415181da0d048838411248a06c40a88d650bba35a20f3c6110c1a187a0d8d10717322e4c32385e5162617045cc85e5082206c4223822283632e642f2864709da2cc20a8c01f036205441dc83711c12419a0d8c01f049a05466828c551a4503a60d880e8826b441c2088501078a05441f281351bf618d41a84151a20e15040a841b1885206c2063c0c7007105462808150836324c449a892b127211ec2e587b882a30f140f391eb03920afa09ac4110a020f1409a86f90df609441268568826b14041e2834723d504be121828e825333ec07bc9f3047103c6128845c81db0fa40764053892e0c6a007c3e70822113a006cc9d00a60714214805f026a2f7c09481b104e2003c07b823b025e122426d8f49041a1c2c3888dab24360dd46e98dc51f4a003409d8f870b0e03c40fe84631e6e3e3a078cb6701e23b62097c23b04e210a41068b7e81ef3d14138842905ae0a6a078cad703c9003e13883e7225e1fa48e8851d0c7e14ac2b680f71e8e00ec1128ceb025e03c462d8151001d04a60e28bdf085206c413882f7063204a45b543198476376c1068b9285ef0fa465f80f79e921c2c6d580f71b8906c60298cee826b07140d8813485af46fc106429b96da2dcc16b856c836313f42158e2e826b0714029813503620a6c3028cee8537113414d8ddb17010a6e2268b768363113418c8b6a826b2f4c09a860517d504d62268b508253007c17b405383620714208805323b20f9c7a281e51d1a47241ef84530a3a118c26c80e9004e007c0948135248e356c14d80d30b6504d6214805f19be336c2c486750bbe122440583f8825335a46af8ce30912034c124854b1912240c68240e9972a2e641978b9080a710442e08053068203a40a38129248a342c09a8d10825314041e2812906a30afc0f3c1e7068d051e29e8467220503a61a0841106a249140748cc51aca35842ef814681d304d407441478046051a074c0e919c50d46214805f0b8214041e2836f02520afc11b826d041a2e4c5ca8b6f1722162428f85dd21d6136c3d5884f1f0d0d1e37c882f0df5088e404836b0ace388435d4213899238941eb41479aca0d446b040e9893635a2029c0eb089a0fa43f4805323d201648e4910d002200cc11180e9028e0ddc688829b068e35141dc821306b649021bbcd59068e357a0a3ccc5068e338a074c3e9089a1fa487780eb2392443423b84d9225e10a42e080e905ce0ebc3578aaf1d460bac6b28d6908ae338c6af8c890b1209242ee811b028e3b043c4436f8a020f140948fda86a316241248e0a842b25c486889728363071410a8f4517fa08547a28351082644f45e785c116a207fc1b7924517f6300c2f286470d322a4c0d88b4a86df07fc89e85c10a020f1409482bf238a48545f184db150229fc2ab855d14fa2a0c29e865086a33d141f491c921762ff460183478bca48fa10ac21508222f3c1a3834117fa0f9c0f291c907be14742318bfb17fe300c197c32f09190d1e1a08b5103fe0d1c60185e50c8e2ffc28f8de509190d1e2aa8bfb16a207fc26d85c10a020f145ff85dd02522a021a0c4111d1908562e091d9089a0fa489787e901d2472485d82e70c7e0ebc34686af042a0bac608421598060bac10a8bfa865f31ac26f431f8cfa12a401f406d971201b45ca4319803e0bdc65d43178006014217bce050a1503a61f480e880e3092c03842f188260132177c42d009907ee010802703f63cc20edc3451b460fa43f4912f0392076a176c3e920e10b5e28e81e4847b0bac0ef8d0482e7050c0b941fd87ce14d41ee4173827a2eda005c1fd0bd208f4005800102e5002e0fe82710bd208f400542d39dc203849214007800e1882162c00713ed0b0e00382c2830b001c0c242b9800e35e2157c007180d0ab60038b528557001c6b942a1800e2e72149c00719c90a3e0038d1484fb001c6b74279800e2e6a12cc0071915093e0038c8c848b001c62c4239800e31fa115c00718dd086e0038d3283bb001c6bb41c5800e341a0ddc007185906ae0038d548333001c6a74187800e35420c1c0071a51) (ReplayFast.packedGroup 6 0x374c38786d5000a13bc090816702aa060605180e1172d05560028b6918ba0554648416787ce18b46268463230e3e8c64a4137800a2e84647812981c213bc051400d801a04a4018d0e90389003609481c5006244bc28e8531026e27a42778121001904de89785310822079c1f4821900b2018411340318252019c0e28005082244bc3f4851d08c600c427781210f82489c6768d3b120648dc010403187d244bc208809900ce01a400781750a2600c466488f305ee4422094c1290e962dda094c1c5025204dc4f9842d0822079c88384ef02421d2c8fb90b70e22374c0a2816711c214743e08b7882cf42dc3888dd309de118c2328a0d04223d8c5c6414582421044626844b08c6489c7d1821105e904de20889f3000a13bc090874b171e092c3e090b70a3a1c441f28dd311f1031e2088067018e3bb437e85911fe904a60948109038a1d2c09b874b08220484277842d00ce01ec3888dd3028a031c0acc1f31721031e20883e501323bb42c885430c8202e493282e1018d0516231846708ca129424381319aba103a094c1c502120484277841107ce079462690430a3a118c3e09227025204c43c98d4b026f40045b5413187ce313423181e51f46240c17a4129824213bc0708fe90e22398c6e9818b094a3e8c09d848723fa0bd2084c0050e962e5a062d0011fd22dd2051c13d022a1cac08f409d825a09a2036c49d1d1e0552016c1ab000b001419c40238a3a44ba005c42b081d0016094800b038a00b40118413085643b40028b7a8047097c13880230b8201ec03683e921c101b6002806d09c22e2a036c005172100b60e2800b025209c400280230b8201ec7a2802d22c20a3447785e900da2d52016c02d17be376c65f402d9e8a342a005c02d013a10540948271000a002c85481db0146340c277839f09c2048c07c8b9f16ce10ac0b340a383b613dc20a90a9000a2e2a005c09d005a04a420a8271000a13bc00580a31b460d141f48237026e01840ac8d0300b200941cf81f505523712051c00509de2e0c005c5e30016368c1a2912f0fd20fa411b81110a3a118c0ac910b004a1c646e2400b89ee162421480a31702002c5b540a387ce0794829846306362de44818b5e813b04a401684ef013a028c89787e90a3a14c423180c51a1a10a42c4856d063627a45d640c584e2008c2e0807b051a099c0d388cc814702748838271000a008c2e0807b051a23bc2f182ee805b00b409484ef083209c406c912d19f60e7c27b907f049d00b60948023000a00b403d82710b820274438831d0b82132a04ec02300f609c42e08057851a07840e5402d85420ab4121802d216d00862158dc0801b1f04676400580ae001404e80210c0a379c0068c98800b04c40629107013a3b8438c817f0e3e015c2088021001a028c3c080d9000a32841718c4a8147028c8eb8cb6818b0274010800d0c0a325a04ec00d0046008464d40578042015c0c0402181c204c401081451e8a027416981fb1bce331204ec021028a0384214909109de008c12f8ced02463d7c48a8346804304c420881450042441c04e8ee10e3a398c16990a5122502760708429212213bc88384110076008c00690a919da048c7af83470276073c062841121521774436904b18be04ac04c8109013a46020e7cc731fe634da010c14501c204c401082d31dc207ec38c871b0e3a33140bf86d51cc60794022851d045236e4663402181c2008c2149091197610a40108607122a3bda0a2c13100ae073c883814505a62f920e7c03b004601ec00680e1026217040a2827105a607ec66283e710c6239c82592650521051602b802317b504c60068c9d00ae04c40a28ee10e3a398c08e8ee3233e04448538cfa828b03840118429027e424420c90ad045504c60708429025207ec0a280d921220912094c02319dd015e006874b1939008e098802300ae04a40e7841101e22e0a0e7c1cf0262008c02b8319067216242ee8dd91dea2de44f98b5e839f008c09880570252441c5c04129825204c619c874b063100f607084ef0af9008e18c83390046038400f802708521ef413684ef1fd215f4387839d0daa3bc401e40578076015c01141298046014402bc12900ae08642e09107225e0fa48b0854100b226fc0988d1c8253015c18c83390b8204842778219220e44bc3f483e90a3a150402c922d0f8226fc0988d010162073a02bc319067213bc0948f47051e0fac29d83e308c6015c11b824d216e33ec18887108253061c09483190672048410c85c1051e09447b4853f1e223e1442980b3078504a618c83390b123bd40c385dd1bb204a2011c1c506320ce41ad837517022dac0118f451705008e0118fe70e16162416b85d1170e18b45bf4375801a17040078d0a86df05bc44f435b838a0d6c0068b7b0aaa170489782ed07d2426421584530a0e1f1449986e51f9d0d6e18c836f06b60fa41ba8d0c814b0fa43f48555014a42fc09887ff1f990dd62ee893286df0a3c18c849b029504c61f48555117226cc098435b972a126c5b74339801a3272123c67d024613bc0108f4f0e06391c12383390955031e03380c714010d462498d8f21f10d1e7ad8eb2865f288403089b683ef045c0fb42f5a4b23412113cf671e423e7a0c0c00d1781003e1f3841107be11940f2852b0a72003c1138dbd23be114c2158059247200cc018876b08c2)) (q (ReplayFast.packedGroup 6 0xbe43d080f9113622544558373071e196419a80c51159028e452889d09f60e9460b80a31929031e01080450062002c00280c701de13bc06440ef827a045c43a40c999262ef40908ee7110e13ec64a40c780420c9c02280310016001403d816d06e60e6c1c6839309de12b406483a5018e089a064c9071252196c76740c58fd61a7a02bc021064e00c40058295000a01ec0b780ad09de015c8259265114a0a4428388970d7209bc06488ad0baa226c062822880af011402b80d5815e1fa202bc00500620084056807b02de002c02b887481931ba444e829f114d0316299834f06aa0d24456889911562274174874d2015015e14a807b051a031444b4021808a04b41a2802122a204b4018800b052a01ec13281e100ae21e4062c12104b5008609680990062002c14a807b0042412c9328291018a167c0b08deb09aa042a062c07b0062002c14a802120964994148812d000a44fc062915708c6032407d825a8193001444b887b028605ec606803d1741031614a826503c2031444a40219b2e019c0228031082244bc06480ef00410326022807b07d2094a063c4fb1ad503160a18d18815b04f40a18c8e808b00140d5803180160a5403d81c50062011405680c7052a0f3427d86a502f20e246a083c705b60bec18386f3018a29a420886fc818b0a5472e89f9053a09ac10e40ad8016071401880c5008a035406484150292018c37e8691082a238c070803b1bda2184056904b0642016c68182151a09035606a87d6818b011401881c500160a5403d8119082a052406280c7885a0f3440e862f0d4a13ec73440c58232031c0228031038a12b4005811f11c61a4449384ef123a248c06285f713b503160628ba6823f105403184fb0545031e0228031038a105400582950fae238c1e680c7038a0114018800b052a10543eb83cd11c61a440a48da3082a1f5c1f680630dfa12b4491832304c60884492863305ea347c02d8563039a247a08cc0450062071400582950822047a064c00b006207140228119019203561fe86a509f63bf42578e6501aa3b5a08fc7d711c6086208cc04500620714005829502321f5c1e64119808a00c40e2800b0fae03264718295034d031e277891c812b04e45d88880808b002c0188095008a031c06c807b02de33fc1cf8c63027a0462063c045038a02540708031001601ec2738143084e445438d871d0daa398c0c7839f1d22351406481f718f101160058031018e33fc1cf8095007600f4022411980760a5444e8e7f039d031e04a800b01c200c42738143222a1c6438e870d1cc6063c1cf8d031d622fc204acd0d00620714005809502ce031a04ac031038a002c063912f0a3a13bc04a81190242273208cc54719f5031e5bf854716f1029685b81f319fd02565f1854717b900c658481c5001601ec27780310822046409080a50fae0564063811f027a025408a818d174d0566773874b17310296090800b0e960294121815900dd04660e2800b052a00c42218411008a1f5c08c8b57181e305407082010bfa09c208cc00b0062071420880450fae110c13e828505320e944238e990e561cbc72387870b86046436e429981c213bc3908bbe850b2d3c5ad813d049d09f603d80c78886031a022c1c500160a542218bfd16a2038410080450e0236ac13891150be6302a138c86d24ca37cc462418d8e560632129c12d23be14548fe424f822e170c3c5818c818f1044776859113d2031a125c2430239091e4e9878b070d08a644a8299114d089e4ae85d5121108661e681a784ce069c46842158bee248a0fdc1f3216d06461cf819083b7090c29b41cf81c221720e5c6750bde191c10a400b801633ba0b3c3e921e503260f2852b0a72032203cc0e10e41003632f850e801700340058079038905561ff85930b223fd41f24079817e01e20a5c42d0d4a13ec3eb84af07fa0ffc0f78efd0ba6035491d4079800a43a4600400d801a002c03c82af054203840138419000a0ae42778721049e180c67d81231eba052413e4079817e00340058bfe801b003405f8078826f10441f381e524be0f7a062c67d0cea0bd203cc00b17bd003e0028c00801b00b402880e1001a002c00783ef023a018c20c86fd20a6466c67d8149058629a433e832e801f002c08e8fef233633ec123814a801b002c0cc80511ebe044408e841900f2048c1298cfa8017002c697800b038a003c09b800c801f0714007800d801a002c27780951729003600581c5001a031409bd0e9000a360c3f483e909de118c9138d81125a13ec85e8d88818b002c3a58b82801b0714006800fa1d2003a006c1c50016003405280c5023f1d2c5b340c580ce10441f386fd03ca497c62640a5972a0a146ad400d800a1d2c5d2400b838a002c874800d09de2dec04ac11301c2007c70b811e801b00343a58b5e80c31d2c5b2400b801a071404a8005001602940898cf707d2104410c805900c2220a052d10707d231dc6488db5043200540528058801702540e287e908c600140058c7708923344277848b0625002e3f4846307d2104403d800f0a22002c09e804f06dd002e0028c5d0492489c5068c8f0ffe121c0054095838a031400280951fd22e1204ac4ef00d21c2c38787111b4e1b546e981370146481c8c380db012a118c19b4137800a43dc5b440c5800a03140aa81f3026d055600280c50e22) (ReplayFast.packedGroup 6 0x13b43ac402da1ca046c38787111eee1b546e981f5007e188c06d802d029901067f18000800f003c001800100820ccc1e2833d0c62054c00f8cfb000e1a4c038859309221c2c1fa87d31b5611e2020c00301060002007c001062e0474028818700060004007804919f634442f784ed008101260508000802300047f18002801f01cc041807504d1000e686800f17be00440248003004e06648838d2b1d621c3c36a90611985000e0008443000501260088bdf001e000402480591d621c2c6d58b0b210a04ec0e2842d08220f9c22584d90912189c630805319f50166221818280930044221804880a7014c09b4049801e00ce18b80008007000c13c401197be019c00880211a1500460078bdf00ce01bc2168001006601240088b80809300040768b808067003c5ef806700de10b4000803300222dea019c00116f6104412187e304420122008c41107d214440ba80eb0f1e01640088033045a103c17e920b0591012689783e90092234c49a893103920bc2037c00100060144010818680cf33bc007c00117be0714216841121d2113c3f1844308a213640078b7f003e49140338c631a36046c24586751e0d019e000807b00de019c0428d7f0c660ee40ce81f0810b01b4661400f89b200042448b7b004e007c0698627248a02146418c7900da003c62b4085804e01ec033921d1c761c14387871101b61b546e98d991c3e118c1ec84df06623592033c067024e0264037837111e2102424b829b0bf6145c37381eb189e3be401c407d80021004028407984b201b407b824480df019c093809900fa197c5578e3080af37dc750400f87720934072800e806304cc80f402d8266182a010c01f1d6208041d1400b8cea17bc2d14001993a00140058001004200c402b825f005a3d1478a806f09de01e40028b8480df2da46488c7d0f6a31da02bc001004200c402b806f000a04a45cb406f800a1d2c5b44057800a2ef402b8b58805b0084016403180160004010802d07d2001403d82ed085605bc018405781c213bc3904031815a227a010c00b026a0084005858b009a10b420984fb028e00c4031825f0dfa1a3c1099267093d00c60058021009a13ec7a283b300ae10b4209858b000200c425e81ef0ba60c542a781b50b6a1f2c4f0825506c208bc19d80618ace3592018c04d09f63d141d9842d0826162c914806f036a16d402f8061176200c2037c52f2452005c0268f45028e162c3ab86ab09821182030c25506c2011c711405f808a04e2010c00b000201ec0108135009a10b4209858b00c6103c1648f45017e48845028a031fea23b4829805f03d615ba02fc5d30bae27f450281ed03d2280c00e4021801604d4005804d1e8a051c03d800102de015c2c5842d0826008428387f3081e0b2491086a10dca3fd430c88a91142116c23988a280af08ec0054047809a10b4209858b097e131c20783570419011602684130b1606d41b385b480631f2c91084c70982131471188150655008e445840e804304f40a1806102e5003e15e82c10502082a004c6ed13ea400a000c00902560d14000802c801300040048109001d00260058001001200b421582ec80130004002802d0fd2118c07d800e8003002c03d8009064e000412e858b009a104c033842d081e125c25b8099025617ec01040018012002c2c5804d0826019c216840f090e048c11d8001004612dc3a58b908047002c25b858b009a104c033842d081e121c004812304762fec000c00b1ebe2d440a184ef244e07cc0118fe70e5200047c190968047109c6d58775010a12e4136869704190026005858b009a104c033842d081e125c25b807b0132002412f812b0bf60974010d1810a9a1eea004c00b0b1601342098067085a103c24a8497096e08ec02391030b6a118c0048cff0d120082004d22717e22d44011868900be00245f540238b160134209833f04aa1a2c14d82130c723eca010c5070269002e00580310042008c02280051ace13bc12380c4808b00146a440238046011409583448047015c00580310042008c11f80050a6e2e1202fc0e109ce050c88a8f59031d008e01080450062002c002805f00de08fc0518023192613bc09e81150e560e1a011c00b000a00c4022802100be01bc11f80a3176213bc01187c0814731f424580a3141901be0028c13177a2fdc277824680bf0084022803100160014052842b09260264063823f080e01bc68184ef216e1c4c38887631cc6017c6538d89027613ec1a8406f800a031c11f806f0e22374c21584ef07d20512063cc1317ee13bc33e82410246031c05184aa818f048c1cf87910f261d8c398834301ba4222052c021008a00c40058005018e08fc20380a5019207ec6c040c989de01bc3888dd301460842063cc1317ee151c6064021808a076401040c5800a31a2051c4630fd1015e002803117d1008602b80310042001405180450016031c27780c5030213bc0028c9316d23b9c0708f5f192a21a427d8c8e818b13bc0028c13177a2d6409e80e11ebe093c0628868818f00140058031004201140078c87000a122c6b387e90486283a062cc0d09f6305a051c11702422ef202bc05700420114018800b00f6031482590d309de001406380a319262ef40ed8b68818f03bc06440c580ae011407380d5018d028e09e8111095a036c14a88a5014613ec1ce834b06be)))) (q (q (ReplayFast.packedGroup 6 0x3f2420880551e7e0ff43e883ff1fba00d401b8015002601dc02682c5045e015a026c41705ca3abc16780310172099c1ed80ac807f3a3408e8f3f1fba1db4746804d007e3f24219805500ca103c2c880b70fa2014401281550a3a14ec0ae8cef1c763c9c3899189052502de1f78ff507bd00fe247876d1fba00547e48f3f009a02ec697813f016e3a9c7648157058a08bc124803f00af099402b815c817702ec08e40b7891e102405b40bb81763f8c11c40bb9e7e014400f8fdd004a439438786d520b6013424784090eda3f7400a8f3f017602dc15540bb9e7e014400f90e50e26215424784090eda3f7400a8243017602de75483e507c23fd405b851a81773cfc753851d0b5600fc0ee40b78a920fba037ca69033e1a4a02ac06f00a902b60ea81d080af1ae402b8a5c814b102420287f7029e004c048810f0722487a013c42f00ca1024144802709ad028e03e9013036902860b59168810b105489680bf0e5901fe358816b00fd01f6822815080c7005430e83c904661e6c1ac8f64805f071406c807d228e000421780a3064e106c0318465005e162c24f865f1e06130c011402f80020d1403e9147016611940a38f4d01460c9c20d8063085e001c7a28f15005e021400a80370aa201ec8a482f30c32197c02d402f80fa451c0008345015202bc05981471e9a3d14428802f1bce10bc78a80a3064e106c031845102d21f7c217893f045e13ec1e6864b0a8a0c3c2da80a11b42024401b8f7e81430a240b58087203101f600088511e8a3c540178de7045e10bc05183270836018c29e85ad0b623cd4019844f07b23d34856800719de01f426184bb079a192c052407d815a000420d90ad1e9a10bc227803307b214f40178de71e2a028c1938507010a02840098037012201ec82082d900f902b605183270836018c000842f215a001c428844f0b5a3cd401983d90b623d1478a802f1bce08bc047875713ea0b8425e835d1d02035c3728cef014b029402982a70c9902961e888b5065a2322051c25f19f5028600084c3085e1ebc0178851068a3d146f38f150836018c050827b011a0a2c8d6801305b2412c1cc80d9028e0b5432880b90dea11942d78022814319a4043827713ce03f40f4801c805f00042178e4f1cd608ec1f4802e81170e644134085885e08146d040839ffa1adc03fc399012101f616a80b880f7279c01a8171040d01e62e48e1480eb18ec0d84073882603c2038c6a922c501be0978cee80db0a0c21a8eb501223fdc01a81630afd019e26a885a800300046154055827e092c157402f805e02241cb8d7100a9016602c899d15761204558405980b2266c23d8ab480b311d423989a480af071c0268057055617dc10d40578bfa17bc697405392322494239891a809301244a1847b10c9012623a847310dd011600081ba80173fa43888e630015010600980b4807f023c219815b09fe3b1c0494039885e088c3fb8e9502be141c10b8dfc806710bc73a402d8c2a1244013846d0999009e24892628043185c2ca852080371a849104019880a10244784017842231ac8eb4011829e022c2a98127077208240d2400b89de392a004cf3d1e69001673883f70015000600080051a1d000e4ec892a80030004001802d000600840018135000603a4001804d000200447a2850109fa10b42c58009220618ec00b80450031005e370801680330004001858b009a10b400884fd0a0201ec00d8f4507d200640138009036a432c403817713c20d94117873703361fec404880d0ffa1fcc3fa837f052d006e074804d0a0213f42c5842d1e6a0a6c1f38009003601143e592210a9e0b7c801401b8b16013421684fd0a023cd41f38009036a0a6c28b83e90826197c00d8f031d2e280c1b28a0103d602d406580388037013428084fd085a162c1f38009220500660268501085a13f42c583e7001206d41f48f1b00ae095480180178f964882008c003026a000c074801b0066000c02680010a0213f42c58f8f082616d4109842d07d20f6437689f51d161acc30a8469002e06840084017802e000415d8779017602dc00c87f4803700cc00b8003009a000428084130b1616d429f8213046e3e3c216859702ee0bb46d7805704aa0f64060801b03421f8401f8c0317321c14240880c807f212c41e884d07522102019c0030b160134216800109fa140420985b51f1e1bb44fa8826805b32cc0264021800204d402684130b1613f428085a9004203a2013c83707150086026842d0826162c2b98579044a21141c285b480231f840de400fa21a37748a34007a35220e4207400380063bcc0004003800e000c1a08000800f0a3c0018007023a00cc02081831d621c446e98011001e08e2008ceb10e22374c38786d5003e009c000823902360c7c67d83bd026647cc1d6400f8c463442003c007000601f408e8041004e000400f823921ca1c3c38886d51ba600fc31184a907f60572003c003001e001c08e8011030e00840e58cf88023007c013800109fe054c008821b04b23ac408d870b0e1e1c446d586d51ba60c7c67d83bd026606b40d4888101b604ec03f4011803e009c00080210456439438787110daa374c01f831f01b6423c67d4007801e047400f800700220124007803b07de0474008800700da00b467d86910cfa24da016c027003e000401680788093077412c811b0cea) (q (ReplayFast.packedGroup 6 0xac01f8d5a8057000401a807101122dec18c801f00561c3c36a8cb10226356c0058e77027609d2015c00100e202245bd8319003e00ac6584035895a015c14780010022166c01a40579ace0a3c0008065095a10bc208859b1ac20204658806700da209c6b4869900ad0206000808900e20c645bd81130282002a038c009190901b63af800080cf000421781f8802310440008ec70f4600fc0c987e3002100d6000842f044600241418eb5012200d423e4057a48a1ce2021c2c900fd00e616e8f72803b007c038400980120712008c001085e088c1418091220a153c3098591226d0026000801d085e027c008841108a2140414180a500da088c6f482bd01c6035c41880011d6a002405f809c803b0004008842f082211442808c9d003a0444771812117bd00760008011085e027c1118de90072000421780bf003a027c071822305ca010c06d8013025a407a021c001003a004c2178411013e0024071805700ce021c021810f0582125424b82691d920622033c2bf057a082c1344039810204b40008011007210bc20884510a02022404f822300ce37f2040c001002210bc208809f044600e46fe801d00ae010c6f482bc80870004008842f082211442808089013e1354009859b0142002404382b5021e125c041806f0e7a1bd201cc001046e0074012859b085e088c00884110142027c00480e3011200e40488de9057e07d4172820b0616010c2128ee30102040437a807f0cca020a021cb7b17be007c5088042814b0004044830509aa0afa01cc001003a004c2cd842f04461544008841101420f0414a86b9013e0024071808705620acc01c80a5021e125424b8083015a02bc05f812d1ed609a2056c85f018a26bc4d589ad131a02b44d440c5852a03144c98991131e262c32d837b0abe0612062c86d10ce21ac43980ad8abe12d42e28d7c814b00041a9805680731ae408385330bb61bd4172830d12fa26044c2898312fe26244c383790abe195c0c2401d8002166c21782230aa2004420884510a02136404f80e301122dec6f080a500ae0074834803905660b9403282370822026450081e7238e362c0e081c307ca04342318111015e0c3c32280c5015a038464e40c5818a428c5f240c58e1e1ddc90c848480730004217808d082211440508038803b0004052842f044600442088dc30142027c004801d04d228040d9860f0c261ec46f48083058216fc37a401d80ca0004217808d08223b8c08080fd003a3e7403f40a5825a0292056c0dd01aa265c2b289c4814b000400883bb014a0b040568365085e37842ed841108a21bac05080e313fe22c4193859b0446154435c80f5052a280417080c3198a358c06280df15b6298c56f8ad515ba403c3ae90dc81bf033c59e81b91525031606285c5120a033c57a8b3f02fa2c02062c8fd019e2bec576817d166d02b60008011077610bc046841108a21404050809f0012038c11182e5018a01fc0568724818b000404f8497018a020c1b683010de903764e489990ab6271a06ac5570abe2652052c00100220eec2178de1011a104422885010142027c00482b1014a0da4062807f015b44e450040a5800210bc04f82fd01a9027e000803502be0232008c00101420064008850680330004217841108a1002600080e3085e104c2c18f45014202940af814f001202b42834009800202940a780a10b06141c0008065014a053c217802f013e051c23280191ee2002200cc001085e104c04f8f4503fa088c2a8907107b20264017858309b202244788019090e3fe42da823704a219c437580dd01860c2441980b481bb00040448b7b1a8a03745fe409f800202940508f89085e440c04f80de814b00040508f45085e41c420981fd044602342a88013002a029402b810f028e039c1ec80e481cf043c204851b239503967cc83e4814b0004217808d006a038c11180a5076a0b92052c001085e038c2098f45011a00d405682550b0603942dd858f014a141a072c001085e038c2098f45011a00d4056858301120954009822301ce0b0418480e481cf0d341b140ad800207f404480ad0416488a072d1f10a0d038e000842f04fe058c04840dd824a007c3e340d780020a0c15f40d59d560002013c001092601fc0b284331b52135c01384fb072a31c2069c9b507022f9a068c00101a60a1c0e2849302ca10cc208807f004e034408791fd0181034e000816508660242050c1c5000210cc0b280d30926004c0508955021e104409680c081a7456c000402180ca1854010406580ca0002066c1230321032e034803b04e5032617587e1104d00a601483a6812710bc049814f024e1f9492d401b8592006c74b40c7846e0b2c0f040c5872604140b840bb8822493204ec09d008102de071832480e701cc0e240ad84461a2412a833f0776488c8bc858f04620c2c76e4093885e053c04880cd231a285203fc065085e103a02bc0c102c60e44048405583fe08046654045a2223fa201fc341008a07140b484fd00aa00fc0ad84331d1a0ff425784cf1dae01fa02ac1c502b613fc2198169229e01541e583991ccd015627f815b04f610cc049404d9c0a251a01fcef31fba00d40268ec7007e14ec10f8188807f3b1c01f84111f920ff43e88fdd02ba105c1328055006a00dc00982e51d5e00c467d86910cf22372028c3031062077a026c03f082e) (ReplayFast.packedGroup 6 0x240188d2d0002002400c804309f61404018912f045e001c01a8411085e030c42986f10dd60f946fc82dd05b60b6401181d901b233b40b88091231a016a011c001001210bc00c80430a0213ec897822f000e00d40618853006210441f290bf1bf20b6402082db0dd61bc4103800901fe00e4096885904c2008c31b40418002010405a80970119010e004912f045e001c01a8411008649140614043806200de0048d2c806300040048031225e2dec702822f000e00d4208842f018600dc8958da105160b6c6fc83e4806f00040048007006a030c00c8411006e0f946fc837d05b20a2c8324035800247142a880371b4100c60048001225e2dec702822f082210bc6628031195e038442f915d01e60f946f780af05fe2ff409085708063000403280071ac60064208842f007e14041b58d590c9e3592012c0010fbe05a48774023801226c200dc0010012074c7b281af13cd0056000803703c63682003c0070175004e03280010c56022c048400780263bcc00080650012004c771914708861044428802f000e44bc217850703b2098c00680b301b2010c00d80151eca14642e482b70dea2814476401b8002002406c9147011a09dc01c881d1bf2208447640138002001c011850708220f9423180310166044426c912f085e004c0da815100be01f40268237020219c404680251eca07d400d8b7b178e39443c684aa80371b6c5bd40138002001c011850708220794018842f00361bbc3748035002604b402181552441004e0008009085e0bcc047841107ca001c23181e5225e01e413380d31fea2354009401b8002002400380230a0e10441f0808f07ca118c0f28031016644bc217804b21b21bac3728df902aa0b6403f92210036040c00980a7041e0994023863680970004032841107ca119c0188007085e012c32f8693025a010c7fa404b8002002489781e50822023c00380230a0e00c41f280b3015e10bc37a8a050d4e3fd40aa804300fe04b404f810104ce0b9404690152269008e0008065001210440f2803107ca02cc2338007085e04cc0d08ec70fc603044139245004606c4133823c808f09cc5bd403188220f940aa8001082201fc22c80310fb210bc2318501000e44bc221808f0036027c24b84670132186402580a7009a011c009404d80020024051404b801237cc41880b4802700040048b7b014e09940f08013009a22ba023c00100121f6404782e508ce1ae42cb8047009642fc6f980b1014e09940f080510d260c9c19d88db019e233a028c0090b2e078413288d4809700242cb80b5059a01bc13380d31341011e004859701b602d4166806f04ce034c46a4031882200c41f240438002164402140358c26164c91040318002001c208842f0062184c2c9807f0536199c0f781e50a9d00c60008065000e1044217846508ce141c0188499026100c60048093000100ae0328074804701940048001000e104421781510b1611642da85070126008a003c1e50002034400c8e5309f610443b6910d005600bc7718aaf0166001c2c888ec800f000403280091dc610bc20881d9000e00fc27d8851217212b426282eb00b60bd2015c00100ca002400c84fb01a2394c88684110eda00fc8978b7b085e1194233808f006a044409c80af016602a402f8aaf005607d411785c904660c0c05b80c71aba186426291c705d60094018402b80ca0004004803f01a2017c09c8169011e13ec023835f0056075c67c8d5d098a0784025404780020c3c6ae807705c900ae0328009007e034402f813909f60d7c0eb8d5d098a0784065804b005500d6000800909f64434068803f085e00d4023805700a20bcc1e7405780120cec69640478002019401a816909f644343b680d1007e2dec02383051aba13142b3800919f201461d6833b037d011e000800909f6443401f842f00821b5c0468047098e2abc0f08265009600ac0658cf8806b00240008169011e10bc2e48df310623574020807f097e0232018c6db005730545e68c11001233e42f980e110d9004e65b8c0f08de35ea008d0c1000100260098009007e3272004c013193a00040e2859b00020714033842f044600241df8bae801300040e2842f00ce088c5d78001005607142178223011200c418482fd002200242c6858f1fea0142004c001038a0044209800900fe0b2401a8051800207142178011223202f405c819722b100d60008065038a0044209842f00a241c2018c00100ca00440e2842f20e2104c0368009006201fc2d482c9006a01461ec83291fe900d60008011038a0b04217841300da019c88185b101923442018c011058216342c785ad137100ae0398010802700040448b7b063205dc0e2842f003e00249048fe900161c3c09d86d522260232008c1c5000200d4033842f044610442cd806d248a2ebc75782dd077e004410591b480230004032842f001200d40338411007e088c75780b7175e0efc036859b248a00441b5802b0026026c6d0803107ca119c05580a903620c3c1b682b1047900c600082e7246e126403f402b80ca00042178035007e1044111800900ce3abc05b8baf077e0b74036859b248a00441b5802b063201a401886911d3e09a43128d0500a20b0201acc9d00123184000808916f6038418c8411085e007c089806b0e1e1c4436a8e631cee0094046813b031613640c9402b806a))) (q (q (ReplayFast.packedGroup 5 0x4c004c01116f600241008003002e05dc070800b10da499401a88c48017002c001801116f603840048e910e0e398c85280070a7e001400b85e90be617f468181b71776304c60a8e4d0296302a005c00300222dec00480d901c23a443838e63214a1c0c0bf80070a7e14c42a0851d082200744f48f211a0600ac2f985870fda1692004c017000e14fc68e800b082242a400b8007000600445bd851d00123402005c017000a2f92004c4ef0482048c33e90a5058e1caa002c017008a00445bd80050402342a002c045000600445bd801f002e001c28e80370406002429f803100660484277803d00161f04389870f0e220de442a86d51ba600140148e76808b000c008804516f500ce7f48b7a8013002402a402d80ca00b2000c0330001012e1e08000801b0194006404980120172023c0091221010e0048cec808300246a0403f801233e201dd15d000100e600490b8806b00246f94031801234ba015c065081d009e0048262804b0024117402380122faa00ec42f0001006e0008009002210bc932904b01b201ea00ac75708123cb46ae40038022000c5bd4013805e0212008c3e90021000e0008411003632742c0803b000e004c29f8e050005004e00084110326000403280070076000c1008e05002a0f642a0803f085e0f0420885011bba004c0d88d6505d6068c0d080490d8e24ec250894e802b000401f842f000e10448188c4d0a0200ac6ee80130bb23592001c001001200fc21783c1000e007401188b9002a15ec6f9800310c5008e0008009007e10bc1e0800707b2009400a857b1be608cc181804900a60a944a6401d800200fc21783c1000e00741ec8023004b22f445d847108ea11cc45f885f118e14046f1402380120054745857b1be6016200ec00911723a2c469401b801233ba00cc0091a61005e2cd8000800f00042178411000e0f9c22740078002002400b80232012001c01a842f08220f9400c912f018600546f980c307ca009411a85cd0aae45da00cc8531bf6006a00bc02308220f94231801909b244bc5bd8037002e00bc8548ef3195e03846b080cd1a89005e00b841107ca118c8978b7b004e32bc5fe801d1ab1009e0008065002e008c0038411003244bc2178501248a0dac030800100121404217819d05e6023413d8062802f000401b8023000e10441f2802500321364897842f007e009c27d8017037e3274004800116f6038401882d1003607d40ca8e5b1f3500c600483cd11c6025200bc0090002008c208801909f64914897803f095a00dc1f2846309b2001c217802f10a23b8c854802b217202cc00d819501222aac1758cb91b0e361400b82f48047) (ReplayFast.packedGroup 3 0x38401880190bba006c4364005800a0024011801f0012005c00180070822007401788511dc6013c1ec802503b20084013800d001e13ec0168f6a801f05dc007803f0072011c00940258012005c01b401f8012005c01b80090822002c3eb803f002e003c001817710a23b8c01c802f003a07640428047001a004e02486cc8017001401180098016005c0088b7b001238140128003000a004c5bd817717e203841cf885f116e412c0204013864e005c0088b7b00123814012800302ee001c00e801324ca00ec75e80f31c2222dc18682ff11860e9446388b3019e157412b4013800600445bd80170012009470287728017)) (q (ReplayFast.packedGroup 1 0x734021800d0002003c28386e90e82016a007c005000e10440078daf07b200742a0801700960052007c005001600bc0048017000605dc0088b7b006e) (ReplayFast.packedGroup 0 0x714005802f010a000c003800b0822001400e88511dc600bc00481772152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25218 : (runProg 6 (evenMask 217) (s25218,get4 s25218 0) p25218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h46 h72 h74 h85 h98 h99 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6413 u21 21) u35 35) u85 85) u99 99)
  have u89 := (R (R (R (R Z6414 u21 21) u35 35) u85 85) u99 99)
  have u59 := (R (R (R (R Z6415 u21 21) u35 35) u85 85) u99 99)
  have u123 := (R (R (R (R Z6416 u21 21) u35 35) u85 85) u99 99)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s25218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4014 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,Z5109,Z1008,Z1008⟩,⟨(R u101 Z1893 101),(R (R Z7007 u35 35) u99 99),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2879⟩,⟨⟨(R Z322 u8 8),(R (R Z4757 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1183,(R Z5399 u120 120),Z1183,Z1183⟩,⟨(R u44 Z2239 44),(R (R Z7365 u35 35) u99 99),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3186⟩,⟨⟨Z648,(R (R Z4835 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1424 91),Z5751,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2481,(R (R Z7584 u21 21) u85 85),Z2481,Z2481⟩,Z3351⟩,⟨⟨Z787,Z4910,Z787,Z787⟩,⟨(R u27 Z1566 27),(R (R Z6814 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2696 u120 120),Z7846,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4162,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,(R Z5155 u36 36),Z1031,Z1031⟩,⟨(R u37 Z1961 37),Z7065,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u74 Z486 74),(R (R Z4775 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1212,Z5445,Z1212,Z1212⟩,⟨(R u46 Z2348 46),(R (R Z7420 u21 21) u85 85),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3239⟩,⟨⟨(R u46 Z686 46),(R (R Z4854 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R Z1496 u89 89),Z5808,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2562 u34 34),(R (R Z7630 u21 21) u85 85),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3441⟩,⟨⟨Z819,Z4960,Z819,Z819⟩,⟨Z1621,Z6876,Z1621,Z1621⟩,Z2771,Z3778⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4518,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1110,Z5185,Z1110,Z1110⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7141 u35 35) u99 99),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4793 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5506,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2414,(R (R Z7493 u21 21) u85 85),Z2414,Z2414⟩,Z3269⟩,⟨⟨Z728,(R (R (R Z4872 u8 8) u72 72) u120 120),Z728,Z728⟩,⟨Z1520,(R Z5863 u120 120),Z1520,Z1520⟩,⟨(R u98 Z2587 98),(R (R Z7697 u35 35) u99 99),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3542⟩,⟨⟨Z914,Z5033,Z914,Z914⟩,⟨Z1650,(R (R Z6933 u21 21) u85 85),Z1650,Z1650⟩,Z2806,Z3841⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4740 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1142 u85 85),Z5338,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2112 u97 97),(R (R (R (R Z7323 u21 21) u35 35) u85 85) u99 99),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4813 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1388 91),Z5661,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 Z2439 46),(R (R Z7537 u35 35) u99 99),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3293⟩,⟨⟨Z763,(R (R (R Z4890 u8 8) u72 72) u120 120),Z763,Z763⟩,⟨Z1541,Z6768,Z1541,Z1541⟩,⟨Z2656,(R (R Z7791 u35 35) u99 99),Z2656,Z2656⟩,Z3602⟩,⟨⟨(R u91 Z964 91),Z5085,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z6963 u21 21) u85 85),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,Z2862,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1015,(R Z5128 u36 36),Z1015,Z1015⟩,⟨(R u101 Z1901 101),Z7015,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2916 57)⟩,⟨⟨Z346,(R (R Z4762 u8 8) u72 72),Z346,Z346⟩,⟨(R Z1195 u85 85),Z5405,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z7369 u35 35) u99 99),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3199⟩,⟨⟨Z666,(R (R Z4842 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1428 91),(R Z5769 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2487 u108 108) u110 110),(R (R (R (R Z7600 u21 21) u35 35) u85 85) u99 99),(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,Z3359⟩,⟨⟨(R Z798 u8 8),Z4920,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1580 91),(R (R Z6820 u35 35) u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2703 37),Z7852,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4186,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1035,Z5165,Z1035,Z1035⟩,⟨(R u37 Z1974 37),(R (R Z7096 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z492 74),(R (R Z4781 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1222 u8 8),Z5463,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z7440,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3247⟩,⟨⟨Z700,(R (R Z4858 u8 8) u72 72),Z700,Z700⟩,⟨Z1501,Z5814,Z1501,Z1501⟩,⟨Z2568,(R (R Z7652 u35 35) u99 99),Z2568,Z2568⟩,Z3469⟩,⟨⟨(R Z827 u72 72),Z5004,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1629,(R (R Z6888 u21 21) u85 85),Z1629,Z1629⟩,(R Z2778 u38 38),Z3794⟩⟩,⟨⟨⟨Z175,Z4594,Z175,Z175⟩,⟨Z1114,Z5190,Z1114,Z1114⟩,⟨Z2048,Z7165,Z2048,Z2048⟩,(R Z3074 u59 59)⟩,⟨⟨(R u91 Z544 91),(R (R Z4797 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1331 u10 10) u25 25),(R Z5532 u36 36),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2424,(R (R Z7499 u21 21) u85 85),Z2424,Z2424⟩,Z3273⟩,⟨⟨Z742,(R (R Z4876 u8 8) u72 72),Z742,Z742⟩,⟨Z1528,(R Z5869 u120 120),Z1528,Z1528⟩,⟨Z2621,(R (R Z7703 u35 35) u99 99),Z2621,Z2621⟩,Z3551⟩,⟨⟨Z922,(R Z5047 u120 120),Z922,Z922⟩,⟨Z1654,Z6942,Z1654,Z1654⟩,Z2815,Z3860⟩⟩,⟨⟨⟨Z247,(R (R Z4744 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1146 u85 85),Z5364,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u123 123),(R (R Z7330 u21 21) u85 85),(R (R (R Z2217 u99 99) u108 108) u123 123),(R (R (R Z2217 u99 99) u108 108) u123 123)⟩,(R u121 Z3144 121)⟩,⟨⟨Z596,(R (R Z4819 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1395 27),Z5678,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2444,Z7558,Z2444,Z2444⟩,Z3300⟩,⟨⟨Z768,(R (R (R Z4894 u8 8) u72 72) u120 120),Z768,Z768⟩,⟨Z1547,Z6777,Z1547,Z1547⟩,⟨Z2665,(R (R Z7795 u35 35) u99 99),Z2665,Z2665⟩,Z3615⟩,⟨⟨(R u91 Z973 91),Z5090,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1857 98),(R (R Z6969 u21 21) u85 85),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2866,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4046 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1021,(R Z5134 u120 120),Z1021,Z1021⟩,⟨(R u101 (R u98 Z1932 98) 101),Z7033,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z350 u72 72),(R (R Z4766 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1199,Z5411,Z1199,Z1199⟩,⟨(R u101 Z2316 101),Z7393,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3208 u110 110)⟩,⟨⟨Z671,(R (R Z4846 u8 8) u72 72),Z671,Z671⟩,⟨Z1447,(R Z5776 u36 36),Z1447,Z1447⟩,⟨(R u121 Z2519 121),(R (R (R (R Z7604 u21 21) u35 35) u85 85) u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3376⟩,⟨⟨(R Z803 u8 8),(R Z4933 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z6851 u35 35) u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2738 101),Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4298 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1039,Z5177,Z1039,Z1039⟩,⟨(R u101 Z1998 101),(R (R Z7105 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 Z501 74),(R (R Z4785 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1228,Z5473,Z1228,Z1228⟩,⟨Z2389,(R (R Z7458 u35 35) u99 99),Z2389,Z2389⟩,(R Z3259 u123 123)⟩,⟨⟨(R u74 Z708 74),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1507,(R Z5847 u120 120),Z1507,Z1507⟩,⟨(R u98 Z2577 98),(R (R Z7658 u35 35) u99 99),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3475⟩,⟨⟨(R u65 Z866 65),(R Z5013 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1641,Z6921,Z1641,Z1641⟩,Z2797,Z3816⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4662,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1134,(R Z5281 u120 120),Z1134,Z1134⟩,⟨(R (R Z2061 u72 72) u120 120),Z7303,(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u91 Z554 91),(R (R Z4802 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u74 Z1350 74),Z5586,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2431,Z7510,Z2431,Z2431⟩,Z3278⟩,⟨⟨Z753,(R (R Z4882 u8 8) u72 72),Z753,Z753⟩,⟨Z1533,(R (R Z6722 u35 35) u99 99),Z1533,Z1533⟩,⟨(R (R Z2645 u99 99) u123 123),(R (R Z7772 u35 35) u99 99),(R (R Z2645 u99 99) u123 123),(R (R Z2645 u99 99) u123 123)⟩,Z3572⟩,⟨⟨(R Z932 u66 66),(R Z5069 u120 120),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1658,Z6948,Z1658,Z1658⟩,Z2847,Z3866⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4749 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1158,(R (R Z5378 u36 36) u120 120),Z1158,Z1158⟩,⟨(R u44 Z2224 44),Z7338,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3158⟩,⟨⟨Z608,(R (R Z4823 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1400 27),(R Z5703 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 Z2449 46),(R (R Z7570 u21 21) u85 85),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3309⟩,⟨⟨Z773,(R (R (R Z4898 u8 8) u72 72) u120 120),Z773,Z773⟩,⟨Z1552,Z6801,Z1552,Z1552⟩,⟨Z2677,Z7811,Z2677,Z2677⟩,Z3661⟩,⟨⟨(R u91 Z982 91),Z5096,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),(R (R Z6983 u35 35) u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2871,(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,Z5141,Z1027,Z1027⟩,⟨(R u101 (R u98 Z1938 98) 101),(R (R Z7055 u21 21) u85 85),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4771 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1205,Z5431,Z1205,Z1205⟩,⟨(R Z2325 u110 110),(R (R Z7402 u35 35) u99 99),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3219⟩,⟨⟨Z679,(R (R Z4850 u8 8) u72 72),Z679,Z679⟩,⟨Z1476,Z5789,Z1476,Z1476⟩,⟨(R u121 Z2532 121),(R (R Z7625 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3384⟩,⟨⟨Z809,(R Z4948 u120 120),Z809,Z809⟩,⟨(R u91 Z1597 91),(R (R Z6855 u35 35) u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2755,Z3757⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4362,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1106,Z5181,Z1106,Z1106⟩,⟨Z2011,Z7115,Z2011,Z2011⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1248 u72 72),Z5480,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2406,Z7485,Z2406,Z2406⟩,Z3264⟩,⟨⟨(R Z721 u110 110),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1511,Z5855,Z1511,Z1511⟩,⟨(R u98 Z2581 98),Z7679,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3510⟩,⟨⟨Z898,Z5021,Z898,Z898⟩,⟨Z1646,Z6928,Z1646,Z1646⟩,(R Z2802 u120 120),Z3826⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4730,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1138,Z5312,Z1138,Z1138⟩,⟨(R u121 Z2096 121),Z7312,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3112 57)⟩,⟨⟨Z560,(R (R (R Z4809 u8 8) u72 72) u120 120),Z560,Z560⟩,⟨(R u91 Z1379 91),Z5606,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2435,(R (R Z7531 u35 35) u99 99),Z2435,Z2435⟩,Z3282⟩,⟨⟨Z758,(R (R Z4886 u8 8) u72 72),Z758,Z758⟩,⟨Z1537,Z6729,Z1537,Z1537⟩,⟨Z2649,(R (R Z7787 u35 35) u99 99),Z2649,Z2649⟩,Z3589⟩,⟨⟨Z936,(R Z5078 u36 36),Z936,Z936⟩,⟨(R u98 Z1752 98),Z6957,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2856 u120 120),Z3875⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4753 u8 8) u72 72),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1173,Z5388,Z1173,Z1173⟩,⟨(R u44 Z2230 44),(R (R Z7344 u35 35) u99 99),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u46 Z3174 46)⟩,⟨⟨Z640,(R (R Z4827 u8 8) u72 72),Z640,Z640⟩,⟨(R u27 Z1404 27),(R (R Z5713 u36 36) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2453 44),(R (R Z7577 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R Z3315 u120 120)⟩,⟨⟨Z778,(R (R Z4902 u8 8) u72 72),Z778,Z778⟩,⟨(R u27 Z1559 27),(R (R Z6807 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2687,Z7815,Z2687,Z2687⟩,Z3670⟩,⟨⟨Z999,Z5100,Z999,Z999⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7001 u35 35) u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2875,(R (R Z3998 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4018 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1009,(R Z5111 u120 120),Z1009,Z1009⟩,⟨(R u101 Z1895 101),(R (R Z7008 u35 35) u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2881⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1184,Z5400,Z1184,Z1184⟩,⟨(R u44 Z2242 44),(R (R Z7366 u35 35) u99 99),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3193⟩,⟨⟨Z654,(R (R Z4836 u8 8) u72 72),Z654,Z654⟩,⟨(R u91 Z1425 91),(R (R Z5757 u36 36) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2482 u108 108) u110 110),(R (R Z7585 u21 21) u85 85),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,Z3352⟩,⟨⟨Z789,Z4916,Z789,Z789⟩,⟨(R u27 Z1570 27),(R (R Z6815 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2698 u120 120),Z7849,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4174 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z5159,Z1032,Z1032⟩,⟨(R u37 Z1962 37),Z7066,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z488 74),(R (R Z4776 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1214,Z5452,Z1214,Z1214⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z7422 u21 21) u85 85),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3241⟩,⟨⟨(R u46 Z687 46),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5811 u120 120),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2563,(R (R Z7631 u21 21) u85 85),Z2563,Z2563⟩,Z3443⟩,⟨⟨Z822,(R Z4962 u120 120),Z822,Z822⟩,⟨Z1622,Z6878,Z1622,Z1622⟩,(R Z2774 u38 38),Z3786⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4526,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1111,(R Z5187 u120 120),Z1111,Z1111⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z7142 u35 35) u99 99),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4794 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,Z5507,Z1307,Z1307⟩,⟨Z2415,(R (R Z7496 u21 21) u85 85),Z2415,Z2415⟩,Z3270⟩,⟨⟨Z733,(R (R Z4873 u8 8) u72 72),Z733,Z733⟩,⟨Z1524,(R Z5864 u120 120),Z1524,Z1524⟩,⟨Z2589,(R (R Z7700 u35 35) u99 99),Z2589,Z2589⟩,Z3545⟩,⟨⟨Z916,Z5039,Z916,Z916⟩,⟨Z1651,Z6934,Z1651,Z1651⟩,Z2808,Z3854⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1143 u85 85),(R Z5348 u120 120),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2117,(R (R Z7327 u21 21) u85 85),Z2117,Z2117⟩,(R u121 Z3138 121)⟩,⟨⟨(R u44 Z585 44),(R (R Z4814 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1390 91),(R Z5670 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2440 44),(R (R Z7538 u35 35) u99 99),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3294⟩,⟨⟨Z764,(R (R Z4891 u8 8) u72 72),Z764,Z764⟩,⟨Z1542,(R (R Z6770 u35 35) u99 99),Z1542,Z1542⟩,⟨Z2658,(R (R Z7792 u35 35) u99 99),Z2658,Z2658⟩,Z3603⟩,⟨⟨(R u91 Z967 91),Z5086,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R (R Z6966 u21 21) u85 85),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,Z2863,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4035 u8 8) u72 72) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1016,Z5129,Z1016,Z1016⟩,⟨(R u101 Z1902 101),Z7028,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R Z347 u72 72),(R (R Z4763 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1196 u85 85),(R Z5408 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7373,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3202⟩,⟨⟨Z668,(R (R Z4843 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1429 91),(R Z5771 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2488,(R (R (R (R Z7601 u21 21) u35 35) u85 85) u99 99),Z2488,Z2488⟩,Z3372⟩,⟨⟨(R Z799 u8 8),Z4925,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1584 91),(R (R Z6830 u35 35) u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2729 101),Z3743⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4246,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1036,Z5171,Z1036,Z1036⟩,⟨(R u101 Z1986 101),(R (R (R (R Z7098 u21 21) u35 35) u85 85) u99 99),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z495 74),(R (R Z4782 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1224 u8 8),(R Z5467 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7442,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3251⟩,⟨⟨(R u74 Z702 74),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1502,Z5815,Z1502,Z1502⟩,⟨(R u98 Z2570 98),(R (R Z7655 u35 35) u99 99),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3470⟩,⟨⟨(R Z828 u72 72),Z5007,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1631,(R (R Z6892 u35 35) u99 99),Z1631,Z1631⟩,(R Z2779 u38 38),Z3810⟩⟩,⟨⟨⟨Z176,Z4610,Z176,Z176⟩,⟨Z1115,Z5191,Z1115,Z1115⟩,⟨(R Z2058 u120 120),(R (R Z7294 u21 21) u85 85),(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u91 Z546 91),(R (R Z4798 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1344,Z5556,Z1344,Z1344⟩,⟨Z2427,(R (R Z7503 u35 35) u99 99),Z2427,Z2427⟩,Z3274⟩,⟨⟨Z744,(R (R Z4878 u8 8) u72 72),Z744,Z744⟩,⟨Z1529,(R Z5870 u120 120),Z1529,Z1529⟩,⟨(R (R Z2641 u99 99) u123 123),(R (R Z7704 u35 35) u99 99),(R (R Z2641 u99 99) u123 123),(R (R Z2641 u99 99) u123 123)⟩,Z3564⟩,⟨⟨Z924,Z5065,Z924,Z924⟩,⟨Z1655,Z6944,Z1655,Z1655⟩,Z2824,Z3861⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4746 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1147,Z5365,Z1147,Z1147⟩,⟨(R (R Z2219 u108 108) u123 123),Z7332,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z602 74),(R (R Z4820 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1396 27),Z5693,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 (R u44 Z2446 44) 46),Z7565,(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,Z3302⟩,⟨⟨Z770,(R (R Z4895 u8 8) u72 72),Z770,Z770⟩,⟨Z1548,(R (R Z6793 u21 21) u85 85),Z1548,Z1548⟩,⟨(R Z2673 u36 36),(R (R Z7796 u35 35) u99 99),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3616⟩,⟨⟨(R u91 Z977 91),(R Z5092 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1860 98),(R (R Z6973 u35 35) u99 99),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2867,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,Z5135,Z1022,Z1022⟩,⟨(R u101 Z1934 101),Z7034,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z352,(R (R Z4767 u8 8) u72 72),Z352,Z352⟩,⟨(R Z1200 u85 85),(R Z5412 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2317 101),Z7395,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3209 u110 110)⟩,⟨⟨Z673,(R (R Z4847 u8 8) u72 72),Z673,Z673⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z5783 u36 36) u120 120),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u121 Z2523 121),(R (R Z7608 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3378⟩,⟨⟨Z804,Z4936,Z804,Z804⟩,⟨(R u91 Z1591 91),(R (R Z6852 u35 35) u99 99),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2740 101),Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4314,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1040,Z5178,Z1040,Z1040⟩,⟨(R u101 Z1999 101),Z7107,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z504 74),(R (R Z4786 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1229,Z5474,Z1229,Z1229⟩,⟨Z2392,(R (R Z7460 u35 35) u99 99),Z2392,Z2392⟩,(R Z3260 u123 123)⟩,⟨⟨(R u74 Z709 74),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1508,(R Z5848 u120 120),Z1508,Z1508⟩,⟨Z2578,Z7663,Z2578,Z2578⟩,Z3489⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z5014 u36 36),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1642,(R (R Z6923 u35 35) u99 99),Z1642,Z1642⟩,Z2799,Z3817⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4666,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1135,Z5283,Z1135,Z1135⟩,⟨(R (R Z2062 u72 72) u120 120),Z7304,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1351,Z5587,Z1351,Z1351⟩,⟨Z2432,(R (R Z7513 u35 35) u99 99),Z2432,Z2432⟩,Z3279⟩,⟨⟨Z754,(R (R Z4883 u8 8) u72 72),Z754,Z754⟩,⟨Z1534,Z6723,Z1534,Z1534⟩,⟨(R (R Z2646 u99 99) u123 123),(R (R Z7773 u35 35) u99 99),(R (R Z2646 u99 99) u123 123),(R (R Z2646 u99 99) u123 123)⟩,Z3575⟩,⟨⟨(R Z933 u66 66),Z5072,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6950 u35 35) u99 99),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2853 u120 120),Z3868⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R (R Z4750 u8 8) u72 72),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1167,(R Z5379 u36 36),Z1167,Z1167⟩,⟨(R u44 Z2226 44),Z7339,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u46 Z3166 46)⟩,⟨⟨(R Z616 u108 108),(R (R Z4824 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1401 27),Z5705,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2450 46),(R (R Z7573 u21 21) u85 85),(R u46 Z2450 46),(R u46 Z2450 46)⟩,(R Z3311 u120 120)⟩,⟨⟨Z774,(R (R (R Z4899 u8 8) u72 72) u120 120),Z774,Z774⟩,⟨Z1553,Z6803,Z1553,Z1553⟩,⟨Z2681,Z7812,Z2681,Z2681⟩,Z3663⟩,⟨⟨Z985,Z5097,Z985,Z985⟩,⟨(R u37 Z1880 37),Z6988,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2872,(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4150 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R Z5151 u36 36),Z1028,Z1028⟩,⟨(R u101 Z1941 101),Z7056,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2946⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4772 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1206,Z5432,Z1206,Z1206⟩,⟨(R u46 Z2341 46),(R (R Z7411 u21 21) u85 85),(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R Z3233 u59 59)⟩,⟨⟨(R u46 Z680 46),(R (R Z4851 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1483,Z5793,Z1483,Z1483⟩,⟨(R Z2537 u97 97),(R (R Z7626 u21 21) u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3385⟩,⟨⟨Z810,Z4957,Z810,Z810⟩,⟨(R u91 Z1598 91),Z6858,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2764,Z3763⟩⟩,⟨⟨⟨Z141,(R Z4406 u120 120),Z141,Z141⟩,⟨Z1107,Z5182,Z1107,Z1107⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7119 u35 35) u99 99),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z4790 u8 8) u72 72),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5485,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2409,(R (R Z7489 u21 21) u85 85),Z2409,Z2409⟩,Z3265⟩,⟨⟨Z724,(R (R Z4868 u8 8) u72 72),Z724,Z724⟩,⟨Z1513,Z5856,Z1513,Z1513⟩,⟨(R u98 Z2583 98),Z7680,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3512⟩,⟨⟨Z906,Z5022,Z906,Z906⟩,⟨Z1647,Z6929,Z1647,Z1647⟩,(R Z2803 u120 120),Z3828⟩⟩,⟨⟨⟨Z194,(R (R Z4733 u8 8) u72 72),Z194,Z194⟩,⟨Z1139,Z5318,Z1139,Z1139⟩,⟨(R u121 Z2102 121),Z7317,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3118 57)⟩,⟨⟨Z565,(R (R Z4810 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1380 91),(R Z5639 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R u44 Z2436 44) 46),(R (R Z7534 u35 35) u99 99),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3283⟩,⟨⟨Z759,(R (R Z4887 u8 8) u72 72),Z759,Z759⟩,⟨Z1538,Z6730,Z1538,Z1538⟩,⟨Z2651,(R (R Z7788 u35 35) u99 99),Z2651,Z2651⟩,Z3591⟩,⟨⟨(R u27 Z941 27),Z5082,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1755 98),(R (R Z6959 u21 21) u85 85),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R Z2857 u120 120),Z3876⟩⟩,⟨⟨⟨Z300,(R (R Z4754 u8 8) u72 72),Z300,Z300⟩,⟨Z1180,Z5389,Z1180,Z1180⟩,⟨(R u44 Z2233 44),Z7349,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u46 Z3175 46)⟩,⟨⟨Z643,(R (R Z4832 u8 8) u72 72),Z643,Z643⟩,⟨(R u91 Z1421 91),Z5744,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2469,(R (R (R (R Z7579 u21 21) u35 35) u85 85) u99 99),Z2469,Z2469⟩,(R Z3316 u120 120)⟩,⟨⟨Z780,(R (R Z4903 u8 8) u72 72),Z780,Z780⟩,⟨(R u27 Z1560 27),(R (R (R (R Z6809 u21 21) u35 35) u85 85) u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2688,Z7843,Z2688,Z2688⟩,Z3689⟩,⟨⟨Z1001,Z5101,Z1001,Z1001⟩,⟨(R u101 Z1889 101),(R (R Z7004 u35 35) u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2876,(R (R Z4002 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4022 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1011,Z5112,Z1011,Z1011⟩,⟨(R u101 Z1896 101),Z7012,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2884⟩,⟨⟨(R Z324 u8 8),(R (R Z4759 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1193,Z5403,Z1193,Z1193⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7367 u35 35) u99 99),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3195⟩,⟨⟨Z660,(R (R Z4837 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1426 91),(R Z5761 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2483 u108 108) u110 110),(R (R Z7587 u21 21) u85 85),(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,Z3353⟩,⟨⟨Z793,(R Z4917 u120 120),Z793,Z793⟩,⟨(R u27 Z1571 27),(R (R Z6816 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2699 u120 120),Z7850,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3696⟩⟩,⟨⟨⟨Z88,Z4178,Z88,Z88⟩,⟨Z1033,Z5162,Z1033,Z1033⟩,⟨(R u37 Z1972 37),(R (R Z7073 u35 35) u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z489 74),(R (R Z4777 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1216,Z5461,Z1216,Z1216⟩,⟨(R u46 (R Z2351 u38 38) 46),Z7431,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3245⟩,⟨⟨(R u46 Z691 46),(R (R Z4856 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5812 u120 120),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2564 u34 34),Z7638,(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3446⟩,⟨⟨(R Z824 u72 72),Z4963,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1626,Z6881,Z1626,Z1626⟩,(R Z2776 u38 38),Z3787⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4542,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1112,(R Z5188 u120 120),Z1112,Z1112⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7143 u35 35) u99 99),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z3052⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1329 u25 25),Z5508,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2416,(R (R Z7497 u21 21) u85 85),Z2416,Z2416⟩,Z3271⟩,⟨⟨Z737,(R (R Z4874 u8 8) u72 72),Z737,Z737⟩,⟨Z1526,Z5866,Z1526,Z1526⟩,⟨(R Z2616 u59 59),(R (R Z7701 u35 35) u99 99),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3546⟩,⟨⟨Z918,Z5042,Z918,Z918⟩,⟨Z1652,Z6935,Z1652,Z1652⟩,Z2811,Z3858⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4742 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1144 u85 85),Z5354,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u98 (R u74 Z2152 74) 98),(R (R Z7328 u21 21) u85 85),(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z592 74),(R (R Z4815 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5676 u120 120),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u44 Z2441 44),Z7543,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3296⟩,⟨⟨Z765,(R (R Z4892 u8 8) u72 72),Z765,Z765⟩,⟨Z1544,Z6774,Z1544,Z1544⟩,⟨Z2660,(R (R Z7793 u35 35) u99 99),Z2660,Z2660⟩,Z3613⟩,⟨⟨(R u91 Z970 91),Z5087,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R (R Z6967 u21 21) u85 85),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,Z2864,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4038 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1018,Z5131,Z1018,Z1018⟩,⟨(R u101 Z1903 101),Z7029,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4764 u8 8) u72 72) u120 120),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1197 u85 85),Z5409,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2291 37),Z7374,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3205 u110 110)⟩,⟨⟨Z669,(R (R Z4844 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1430 91),(R Z5774 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),(R (R (R (R Z7602 u21 21) u35 35) u85 85) u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3373⟩,⟨⟨(R Z801 u8 8),Z4926,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1585 91),Z6834,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2732 101),Z3745⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4254,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1037,(R Z5174 u120 120),Z1037,Z1037⟩,⟨(R u101 Z1987 101),(R (R Z7099 u21 21) u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z497 74),(R (R Z4783 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1225 u8 8),(R (R Z5469 u36 36) u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2382,(R (R Z7453 u35 35) u99 99),Z2382,Z2382⟩,Z3257⟩,⟨⟨(R u74 Z703 74),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1504,Z5816,Z1504,Z1504⟩,⟨Z2571,(R (R Z7656 u35 35) u99 99),Z2571,Z2571⟩,Z3472⟩,⟨⟨(R Z829 u72 72),(R Z5008 u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1636,(R (R Z6919 u21 21) u85 85),Z1636,Z1636⟩,Z2786,Z3811⟩⟩,⟨⟨⟨Z177,Z4614,Z177,Z177⟩,⟨Z1132,Z5192,Z1132,Z1132⟩,⟨(R Z2059 u72 72),Z7296,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R Z3100 u123 123)⟩,⟨⟨(R u91 Z548 91),(R (R Z4799 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u74 Z1345 74),(R Z5568 u120 120),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2429,Z7504,Z2429,Z2429⟩,Z3275⟩,⟨⟨Z747,(R (R (R Z4879 u8 8) u72 72) u120 120),Z747,Z747⟩,⟨Z1530,(R Z5871 u120 120),Z1530,Z1530⟩,⟨(R Z2642 u123 123),Z7728,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3566⟩,⟨⟨Z927,Z5066,Z927,Z927⟩,⟨Z1656,Z6945,Z1656,Z1656⟩,Z2829,Z3862⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4747 u8 8) u72 72) u120 120),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1148,Z5370,Z1148,Z1148⟩,⟨(R (R (R Z2220 u99 99) u108 108) u123 123),(R (R Z7334 u35 35) u99 99),(R (R (R Z2220 u99 99) u108 108) u123 123),(R (R (R Z2220 u99 99) u108 108) u123 123)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z603 74),(R (R Z4821 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1398 27),Z5699,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R u44 Z2447 44) 46),(R (R Z7567 u21 21) u85 85),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3303⟩,⟨⟨Z771,(R (R Z4896 u8 8) u72 72),Z771,Z771⟩,⟨Z1549,Z6794,Z1549,Z1549⟩,⟨Z2675,Z7808,Z2675,Z2675⟩,Z3619⟩,⟨⟨(R u91 Z979 91),Z5093,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1863,Z6974,Z1863,Z1863⟩,Z2869,Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,Z5136,Z1025,Z1025⟩,⟨(R u101 Z1935 101),Z7035,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z406,(R (R Z4769 u8 8) u72 72),Z406,Z406⟩,⟨Z1201,(R Z5413 u120 120),Z1201,Z1201⟩,⟨(R u101 Z2320 101),Z7397,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3210 u110 110)⟩,⟨⟨Z674,(R (R Z4848 u8 8) u72 72),Z674,Z674⟩,⟨(R Z1470 u25 25),(R (R Z5784 u36 36) u120 120),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u121 Z2525 121),(R (R Z7609 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3380⟩,⟨⟨Z806,Z4946,Z806,Z806⟩,⟨(R u91 Z1592 91),(R (R Z6853 u35 35) u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2748 u85 85),Z3750⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4322,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1041,(R Z5179 u120 120),Z1041,Z1041⟩,⟨(R u101 Z2000 101),(R (R Z7109 u35 35) u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z4787 u8 8) u72 72),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1232,Z5478,Z1232,Z1232⟩,⟨Z2401,Z7481,Z2401,Z2401⟩,(R Z3262 u123 123)⟩,⟨⟨Z711,(R (R (R Z4865 u8 8) u36 36) u72 72),Z711,Z711⟩,⟨Z1509,(R Z5853 u120 120),Z1509,Z1509⟩,⟨(R u98 Z2579 98),Z7665,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3491⟩,⟨⟨Z883,(R Z5018 u36 36),Z883,Z883⟩,⟨Z1643,Z6924,Z1643,Z1643⟩,(R Z2800 u120 120),Z3823⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4670,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1136,Z5305,Z1136,Z1136⟩,⟨(R (R Z2063 u72 72) u120 120),Z7308,(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,Z3105⟩,⟨⟨(R u91 Z557 91),(R (R Z4807 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1355 u89 89),(R Z5594 u120 120),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2433,Z7519,Z2433,Z2433⟩,Z3280⟩,⟨⟨Z755,(R (R Z4884 u8 8) u72 72),Z755,Z755⟩,⟨Z1535,Z6727,Z1535,Z1535⟩,⟨Z2647,(R (R Z7774 u35 35) u99 99),Z2647,Z2647⟩,Z3577⟩,⟨⟨(R Z934 u66 66),Z5073,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6951,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2854 u120 120),Z3873⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R (R Z4751 u8 8) u72 72),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1168,Z5385,Z1168,Z1168⟩,⟨(R u44 Z2227 44),Z7340,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u46 Z3172 46)⟩,⟨⟨Z618,(R (R Z4825 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1402 27),Z5706,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2451 46),(R (R Z7575 u21 21) u85 85),(R u46 Z2451 46),(R u46 Z2451 46)⟩,(R Z3312 u120 120)⟩,⟨⟨Z775,(R (R (R Z4900 u8 8) u72 72) u120 120),Z775,Z775⟩,⟨(R u27 Z1554 27),Z6804,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2682,Z7813,Z2682,Z2682⟩,Z3666⟩,⟨⟨Z989,(R Z5098 u120 120),Z989,Z989⟩,⟨(R u37 Z1881 37),Z6989,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2873,(R (R Z3986 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4154,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1029,(R (R Z5153 u36 36) u120 120),Z1029,Z1029⟩,⟨Z1958,Z7057,Z1958,Z1958⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z447 65),(R (R Z4773 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1208,Z5441,Z1208,Z1208⟩,⟨(R u46 Z2342 46),(R (R (R (R Z7414 u21 21) u35 35) u85 85) u99 99),(R u46 Z2342 46),(R u46 Z2342 46)⟩,(R Z3234 u59 59)⟩,⟨⟨(R u46 Z681 46),(R (R Z4852 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5799,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2541,(R (R Z7627 u21 21) u85 85),Z2541,Z2541⟩,Z3386⟩,⟨⟨Z813,Z4958,Z813,Z813⟩,⟨Z1606,Z6860,Z1606,Z1606⟩,Z2766,Z3775⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4478,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1108,(R Z5183 u120 120),Z1108,Z1108⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7137 u35 35) u99 99),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z4791 u8 8) u72 72),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5491,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2411,(R (R Z7490 u21 21) u85 85),Z2411,Z2411⟩,Z3266⟩,⟨⟨Z726,(R (R Z4869 u8 8) u72 72),Z726,Z726⟩,⟨Z1515,(R Z5857 u120 120),Z1515,Z1515⟩,⟨(R u98 Z2584 98),Z7682,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3536⟩,⟨⟨Z910,Z5026,Z910,Z910⟩,⟨Z1648,Z6930,Z1648,Z1648⟩,Z2804,Z3829⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4734 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1140,(R Z5323 u120 120),Z1140,Z1140⟩,⟨(R u121 Z2106 121),Z7318,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3132 121)⟩,⟨⟨Z570,(R (R Z4811 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1381 91),(R Z5647 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2437 46),(R (R Z7535 u35 35) u99 99),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3290⟩,⟨⟨Z760,(R (R Z4888 u8 8) u72 72),Z760,Z760⟩,⟨Z1539,(R (R Z6739 u35 35) u99 99),Z1539,Z1539⟩,⟨Z2652,(R (R Z7789 u35 35) u99 99),Z2652,Z2652⟩,Z3593⟩,⟨⟨(R u27 Z945 27),Z5083,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z6960 u21 21) u85 85),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,Z2860,Z3877⟩⟩,⟨⟨⟨Z320,(R (R Z4755 u8 8) u72 72),Z320,Z320⟩,⟨Z1181,Z5397,Z1181,Z1181⟩,⟨(R u44 Z2235 44),Z7351,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u46 Z3178 46)⟩,⟨⟨Z645,(R (R Z4833 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1422 91),(R Z5747 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2470,(R (R Z7580 u21 21) u85 85),Z2470,Z2470⟩,Z3339⟩,⟨⟨Z783,Z4904,Z783,Z783⟩,⟨(R u27 Z1564 27),(R (R Z6810 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2693,Z7844,Z2693,Z2693⟩,Z3690⟩,⟨⟨Z1002,Z5103,Z1002,Z1002⟩,⟨(R u101 Z1891 101),(R (R Z7005 u35 35) u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2877,(R (R Z4006 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4026 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1014,Z5113,Z1014,Z1014⟩,⟨(R u101 Z1897 101),Z7013,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2915 57)⟩,⟨⟨Z343,(R (R Z4761 u8 8) u72 72),Z343,Z343⟩,⟨Z1194,(R Z5404 u120 120),Z1194,Z1194⟩,⟨Z2276,(R (R Z7368 u35 35) u99 99),Z2276,Z2276⟩,Z3197⟩,⟨⟨Z665,(R (R Z4838 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1427 91),(R Z5765 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R (R (R Z7597 u21 21) u35 35) u85 85) u99 99),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3355⟩,⟨⟨Z796,Z4919,Z796,Z796⟩,⟨(R u27 Z1572 27),(R (R Z6817 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2700,Z7851,Z2700,Z2700⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4182,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,Z5163,Z1034,Z1034⟩,⟨(R u37 Z1973 37),(R (R Z7086 u35 35) u99 99),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z491 74),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1219,Z5462,Z1219,Z1219⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z7435 u35 35) u99 99),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3246⟩,⟨⟨(R u74 Z698 74),(R (R Z4857 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1500,(R Z5813 u120 120),Z1500,Z1500⟩,⟨(R Z2567 u34 34),Z7640,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3465⟩,⟨⟨Z826,Z4964,Z826,Z826⟩,⟨Z1628,Z6882,Z1628,Z1628⟩,(R Z2777 u38 38),Z3789⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4550,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1113,(R Z5189 u120 120),Z1113,Z1113⟩,⟨Z2042,(R (R Z7144 u35 35) u99 99),Z2042,Z2042⟩,(R u44 Z3069 44)⟩,⟨⟨(R u91 Z541 91),(R (R Z4796 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5530,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2418,(R (R Z7498 u21 21) u85 85),Z2418,Z2418⟩,Z3272⟩,⟨⟨Z739,(R (R Z4875 u8 8) u72 72),Z739,Z739⟩,⟨Z1527,Z5868,Z1527,Z1527⟩,⟨(R (R Z2618 u35 35) u59 59),(R (R Z7702 u35 35) u99 99),(R (R Z2618 u35 35) u59 59),(R (R Z2618 u35 35) u59 59)⟩,Z3550⟩,⟨⟨Z920,(R Z5043 u120 120),Z920,Z920⟩,⟨Z1653,(R (R Z6937 u35 35) u99 99),Z1653,Z1653⟩,Z2813,Z3859⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4743 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1145 u85 85),Z5361,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u98 (R u74 Z2163 74) 98),(R (R Z7329 u21 21) u85 85),(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z593 74),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1394,Z5677,Z1394,Z1394⟩,⟨(R u44 Z2442 44),Z7545,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3297⟩,⟨⟨Z766,(R (R Z4893 u8 8) u72 72),Z766,Z766⟩,⟨Z1546,Z6776,Z1546,Z1546⟩,⟨Z2662,(R (R Z7794 u35 35) u99 99),Z2662,Z2662⟩,Z3614⟩,⟨⟨(R u91 Z971 91),Z5088,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1856 98),(R (R Z6968 u21 21) u85 85),(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2865,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4042 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1019,Z5132,Z1019,Z1019⟩,⟨(R u101 (R Z1904 u97 97) 101),Z7031,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z349 u72 72),(R (R Z4765 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1198 u85 85),Z5410,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2313 101),Z7390,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3207 u110 110)⟩,⟨⟨Z670,(R (R (R Z4845 u8 8) u72 72) u120 120),Z670,Z670⟩,⟨Z1446,(R (R Z5775 u36 36) u120 120),Z1446,Z1446⟩,⟨(R u121 Z2516 121),(R (R (R (R Z7603 u21 21) u35 35) u85 85) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3375⟩,⟨⟨(R Z802 u8 8),Z4932,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1586 91),Z6837,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2734 101),Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4258,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,Z5176,Z1038,Z1038⟩,⟨(R u101 Z1988 101),(R (R Z7103 u21 21) u85 85),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u74 Z498 74),(R (R Z4784 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1227 u8 8),(R Z5470 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2388,(R (R Z7457 u35 35) u99 99),Z2388,Z2388⟩,(R Z3258 u123 123)⟩,⟨⟨Z705,(R (R (R Z4862 u8 8) u36 36) u72 72),Z705,Z705⟩,⟨Z1505,Z5820,Z1505,Z1505⟩,⟨(R u98 Z2573 98),(R (R Z7657 u35 35) u99 99),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3473⟩,⟨⟨(R u65 Z859 65),Z5011,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1640,Z6920,Z1640,Z1640⟩,Z2788,Z3814⟩⟩,⟨⟨⟨Z187,(R Z4659 u120 120),Z187,Z187⟩,⟨Z1133,Z5233,Z1133,Z1133⟩,⟨(R (R Z2060 u72 72) u120 120),(R (R Z7298 u35 35) u99 99),(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u91 Z550 91),(R (R Z4800 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1347 74),Z5584,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2430,Z7509,Z2430,Z2430⟩,Z3277⟩,⟨⟨Z752,(R (R Z4881 u8 8) u72 72),Z752,Z752⟩,⟨Z1531,Z6715,Z1531,Z1531⟩,⟨(R (R Z2644 u99 99) u123 123),(R (R Z7771 u35 35) u99 99),(R (R Z2644 u99 99) u123 123),(R (R Z2644 u99 99) u123 123)⟩,Z3568⟩,⟨⟨(R Z930 u66 66),Z5067,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1657,(R (R Z6946 u21 21) u85 85),Z1657,Z1657⟩,Z2830,Z3864⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4748 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1156,(R Z5376 u36 36),Z1156,Z1156⟩,⟨(R (R (R Z2221 u99 99) u108 108) u123 123),Z7335,(R (R (R Z2221 u99 99) u108 108) u123 123),(R (R (R Z2221 u99 99) u108 108) u123 123)⟩,Z3155⟩,⟨⟨(R u74 Z605 74),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1399 27),Z5700,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R u44 Z2448 44) 46),(R (R (R (R Z7569 u21 21) u35 35) u85 85) u99 99),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3306⟩,⟨⟨Z772,(R (R Z4897 u8 8) u72 72),Z772,Z772⟩,⟨Z1550,(R (R Z6797 u35 35) u99 99),Z1550,Z1550⟩,⟨Z2676,Z7809,Z2676,Z2676⟩,Z3620⟩,⟨⟨(R u91 Z980 91),Z5095,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6979,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,Z2870,(R (R Z3974 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1026,Z5137,Z1026,Z1026⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7036,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4770 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1202,Z5417,Z1202,Z1202⟩,⟨(R u101 Z2322 101),(R (R Z7398 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3211⟩,⟨⟨(R u46 Z675 46),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R Z5785 u36 36) u120 120),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R u121 Z2529 121),(R (R Z7623 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩,⟨⟨Z807,Z4947,Z807,Z807⟩,⟨(R u91 Z1596 91),(R (R Z6854 u35 35) u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2753,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4354 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5180,Z1095,Z1095⟩,⟨(R Z2009 u99 99),Z7113,(R Z2009 u99 99),(R Z2009 u99 99)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z4788 u8 8) u72 72),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1238,Z5479,Z1238,Z1238⟩,⟨Z2404,Z7483,Z2404,Z2404⟩,(R Z3263 u123 123)⟩,⟨⟨(R u74 Z714 74),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1510,Z5854,Z1510,Z1510⟩,⟨Z2580,Z7678,Z2580,Z2580⟩,Z3508⟩,⟨⟨Z896,(R Z5019 u36 36),Z896,Z896⟩,⟨Z1644,Z6927,Z1644,Z1644⟩,(R Z2801 u120 120),Z3824⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4726,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1137,(R Z5308 u120 120),Z1137,Z1137⟩,⟨(R u121 Z2093 121),(R (R Z7311 u35 35) u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z558 91),(R (R Z4808 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5596,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2434,Z7520,Z2434,Z2434⟩,Z3281⟩,⟨⟨Z757,(R (R (R Z4885 u8 8) u72 72) u120 120),Z757,Z757⟩,⟨Z1536,Z6728,Z1536,Z1536⟩,⟨Z2648,(R (R Z7775 u35 35) u99 99),Z2648,Z2648⟩,Z3579⟩,⟨⟨(R Z935 u66 66),Z5076,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u98 Z1750 98),Z6956,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R Z2855 u120 120),Z3874⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z4752 u8 8) u72 72),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R Z1170 u21 21),(R Z5386 u120 120),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2229 44),Z7341,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3173⟩,⟨⟨Z621,(R (R Z4826 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1403 27),Z5707,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2452 44),(R (R Z7576 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R Z3314 u120 120)⟩,⟨⟨Z777,(R (R Z4901 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1558 27),(R (R Z6806 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2683,Z7814,Z2683,Z2683⟩,Z3668⟩,⟨⟨Z992,Z5099,Z992,Z992⟩,⟨(R u37 Z1885 37),Z6990,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2874,(R (R Z3990 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4158,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1030,(R Z5154 u36 36),Z1030,Z1030⟩,⟨(R u37 Z1960 37),(R (R Z7059 u35 35) u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1210,Z5443,Z1210,Z1210⟩,⟨(R u46 Z2345 46),(R (R Z7419 u21 21) u85 85),(R u46 Z2345 46),(R u46 Z2345 46)⟩,(R Z3237 u59 59)⟩,⟨⟨Z685,(R (R Z4853 u8 8) u72 72),Z685,Z685⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5807 u120 120),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2554,(R (R Z7629 u21 21) u85 85),Z2554,Z2554⟩,Z3390⟩,⟨⟨Z815,Z4959,Z815,Z815⟩,⟨Z1620,Z6875,Z1620,Z1620⟩,Z2768,Z3776⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4506,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1109,Z5184,Z1109,Z1109⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7140 u35 35) u99 99),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨Z512,(R (R Z4792 u8 8) u72 72),Z512,Z512⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5504 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2412,(R (R (R (R Z7492 u21 21) u35 35) u85 85) u99 99),Z2412,Z2412⟩,Z3268⟩,⟨⟨Z727,(R (R Z4871 u8 8) u72 72),Z727,Z727⟩,⟨Z1518,Z5861,Z1518,Z1518⟩,⟨(R u98 Z2586 98),Z7683,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3539⟩,⟨⟨Z911,Z5029,Z911,Z911⟩,⟨Z1649,Z6931,Z1649,Z1649⟩,(R Z2805 u120 120),Z3830⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4735 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1141,Z5331,Z1141,Z1141⟩,⟨(R u121 Z2109 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u44 Z574 44),(R (R Z4812 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1387 91),(R Z5649 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2438 46),(R (R Z7536 u35 35) u99 99),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3291⟩,⟨⟨Z761,(R (R Z4889 u8 8) u72 72),Z761,Z761⟩,⟨Z1540,(R (R Z6766 u21 21) u85 85),Z1540,Z1540⟩,⟨Z2654,(R (R Z7790 u35 35) u99 99),Z2654,Z2654⟩,Z3596⟩,⟨⟨(R u27 Z954 27),(R Z5084 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R (R (R Z6962 u21 21) u35 35) u85 85) u99 99),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,Z2861,Z3879⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4756 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1182,Z5398,Z1182,Z1182⟩,⟨(R u44 Z2236 44),(R (R Z7362 u35 35) u99 99),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3180⟩,⟨⟨Z647,(R (R (R Z4834 u8 8) u72 72) u120 120),Z647,Z647⟩,⟨(R u91 Z1423 91),Z5750,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2471,(R (R Z7583 u21 21) u85 85),Z2471,Z2471⟩,Z3341⟩,⟨⟨Z784,Z4905,Z784,Z784⟩,⟨(R u27 Z1565 27),(R (R Z6813 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2695 u120 120),Z7845,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3691⟩,⟨⟨Z1005,(R Z5105 u36 36),Z1005,Z1005⟩,⟨(R u101 Z1892 101),(R (R Z7006 u35 35) u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2878,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25218 ok25218)
