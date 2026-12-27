import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s32148 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 6641602578041397330052) (lf 1035945568885194780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393151171) (lf 15234924564) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835899593) (lf 104463671476246) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1384593) (lf 3375481) (lf 1384593) (lf 1384593)) (node (lf 103915460059277) (lf 7600896323561772761134) (lf 103915460059277) (lf 103915460059277)) (node (lf 936862535504150670) (lf 124808529936464) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9372026984762097385646) (lf 127554087092256) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1204243) (lf 1116991671687872519) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 8265069188806141919290) (lf 3557187603) (lf 3557187603)) (node (lf 135254427492502) (lf 8117396131735627300876) (lf 135254427492502) (lf 135254427492502)) (node (lf 66527500640313) (lf 855785090578890808) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237069845) (lf 1117018059967332359) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107381) (lf 1135043459901489238) (lf 12685107381) (lf 12685107381)) (node (lf 123709622460577) (lf 120955809267726) (lf 123709622460577) (lf 123709622460577)) (lf 3211543))) (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 138553900974108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 1022407286104293408) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 7010555466210603302938) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 16912539653) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 9371873826633658515502) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 1022438076188426328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367650955440) (lf 12617809956) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10182836931263069331460) (lf 126452763508812) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103915996995733) (lf 1144052856300486714) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711885015) (lf 9396011020) (lf 16711885015) (lf 16711885015)) (node (lf 1121530463204868280) (lf 13960183888) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10403111055) (lf 139654889193477) (lf 10403111055) (lf 10403111055)) (node (lf 17114325179) (lf 1144052858850623584) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 7969714097152671875092) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326241))) (node (node (node (lf 1351813) (lf 3375457) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 1135009372221947948) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 1022418281489170468) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 91270202834976) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 139646903238684) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 1135009372758818868) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839151171) (lf 6051198665889813790732) (lf 5839151171) (lf 5839151171)) (node (lf 8121131109) (lf 8560118003799113007142) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410069) (lf 1080977169327194190) (lf 3825410069) (lf 3825410069)) (node (lf 11437512784544570687526) (lf 1080990361923141708) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1654938) (lf 6789122473134578204686) (lf 1654938) (lf 1654938)) (node (lf 17114775742) (lf 114362363281476) (lf 17114775742) (lf 17114775742))) (node (node (lf 1297089471455658000) (lf 1008901980485435420) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12416589985) (lf 1144052860461236344) (lf 12416589985) (lf 12416589985)) (node (lf 135805324288167) (lf 7674701299961603538964) (lf 135805324288167) (lf 135805324288167)) (lf 3440943))) (node (node (node (lf 204817) (lf 3228009) (lf 204817) (lf 204817)) (node (lf 11611234443) (lf 8486529189186280128556) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784583) (lf 124807187660848) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 103364831199264) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 1144008872278605868) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 8855473082258443518004) (lf 11879702701) (lf 11879702701)) (node (lf 134155184144532) (lf 7674566187574735667212) (lf 134155184144532) (lf 134155184144532)) (node (lf 8121147479) (lf 855780692532379696) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 138552827101191) (lf 1269787) (lf 1269787)) (node (lf 1116994424494424216) (lf 8855464089352839921742) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690051153) (lf 96766553096206) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244301) (lf 990906273539784784) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 1080966172666970140) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 15234859020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642341) (lf 6789122477532624715798) (lf 66528037642341) (lf 66528037642341)) (lf 3277113)))) (node (node (node (node (lf 155655) (lf 3342667) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 1026943867054456860) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486430125394151096454) (lf 1022418280549646358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 118757322850326) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1646761) (lf 3473785) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 1135009372356165678) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071970524325265550) (lf 1044959920871243838) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992464) (lf 91270471270436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 927843786880041018) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1135024766324490298) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 990895281510514700) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775456473) (lf 118759604551736) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129505521677) (lf 1117019159478976519) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685058221) (lf 9150612004428334268512) (lf 12685058221) (lf 12685058221)) (node (lf 123709823778976) (lf 6789077440436839301140) (lf 123709823778976) (lf 123709823778976)) (lf 3326231))) (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 138555109081116) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 124807187529760) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 12617728026) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 9060319260) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770743823) (lf 1135030263077404718) (lf 34637770743823) (lf 34637770743823)) (node (lf 132505178595529) (lf 127558583386206) (lf 132505178595529) (lf 132505178595529)) (node (lf 974947) (lf 114360215797796) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 16912523340) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 138552290164812) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950553) (lf 7010429358823966933006) (lf 16711950553) (lf 16711950553)) (node (lf 139104597410012) (lf 15570796648) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 855771900466610318) (lf 837764092583575580) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12819325103) (lf 9372026978707803340900) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229124) (lf 91269397528596) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260709))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 1026915279751970860) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 936838889090973732) (lf 1663115) (lf 1663115)) (node (lf 7315497005) (lf 8117360113933724549152) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961593105863934074886) (lf 837764097616855084) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781505959783715651726) (lf 138550545317940) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443482329) (lf 7231790286609372577804) (lf 16443482329) (lf 16443482329)) (node (lf 16712114405) (lf 12617826342) (lf 16712114405) (lf 16712114405))) (node (node (lf 5973155865) (lf 138552290164741) (lf 5973155865) (lf 5973155865)) (node (lf 3825639449) (lf 138554572144716) (lf 3825639449) (lf 3825639449)) (node (lf 1843421) (lf 7674584203072756809742) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 13154107460) (lf 3416479) (lf 3416479))) (node (node (lf 1319057) (lf 1116988373152940060) (lf 1319057) (lf 1319057)) (node (lf 104466222547104) (lf 1022401787203895308) (lf 104466222547104) (lf 104466222547104)) (node (lf 9076870068535266394278) (lf 108861583835156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260721))) (node (node (node (lf 598057) (lf 3457387) (lf 598057) (lf 598057)) (node (lf 12550758539) (lf 9371972904725949218860) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1022438073504071728) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 7305793446681575456800) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 1035923580733145134) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 9150666023434607001652) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 7010501415318493364236) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040503) (lf 107763951239216) (lf 1040503) (lf 1040503))) (node (node (lf 1270046982567772170) (lf 1035951068658057312) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11585104751532957843482) (lf 9150666037728258162766) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332689952801) (lf 1044938477173276686) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211535) (lf 120960775323736) (lf 3211535) (lf 3211535))) (node (node (lf 55528894341157) (lf 123151745384476) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1022425976594284558) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 7674593214670058078230) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3490125) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 138553498271772) (lf 96218610196643) (lf 96218610196643)) (node (lf 1646665) (lf 1022435872735952918) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 6493974574551758274586) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884133) (lf 1116988373153185838) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 1022438074980466758) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507191877809) (lf 96768029491236) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 1080966174076698682) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 9371954898024021098554) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987498056) (lf 104463000387596) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905641238713) (lf 882809993186279486) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164982626875817996) (lf 1144040758250029158) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1135011022429913260) (lf 9150621011627589025888) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 843875) (lf 846761402273316884) (lf 843875) (lf 843875)) (lf 3277083))) (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 9150368781461153497132) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1022431475360464928) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 936833391197290522) (lf 1958091) (lf 1958091))) (node (node (lf 80999653353768227677749252) (lf 123154362794012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510375) (lf 1135033561612337198) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353737) (lf 6124958620587021942796) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023669) (lf 127554355527716) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 963883578881130574) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 138552827101260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930377) (lf 6124994650483552600078) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089087) (lf 114361960628286) (lf 2089087) (lf 2089087))) (node (node (lf 104464343285902) (lf 1116987273641295900) (lf 104464343285902) (lf 104464343285902)) (node (lf 12819341489) (lf 1135039062928654438) (lf 12819341489) (lf 12819341489)) (node (lf 9003074083391570215076) (lf 96766955749396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227943))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 1135020367338389548) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140365) (lf 15235055652) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 7231952427191074488352) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892968591) (lf 1026915281966759980) (lf 13892968591) (lf 13892968591)) (node (lf 26941189365801) (lf 8855446060660679245876) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443449493) (lf 6493947545257412608012) (lf 16443449493) (lf 16443449493)) (node (lf 2072821) (lf 114360350015526) (lf 2072821) (lf 2072821))) (node (node (lf 14563877015) (lf 1144027564110495822) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 8265105228598277226574) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690001999) (lf 7305658328797149446158) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178761) (lf 972886377472131142) (lf 3178761) (lf 3178761))) (node (node (lf 15100813457) (lf 98961147199516) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 1022418279878557708) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 120956211920916) (lf 1908841) (lf 1908841)) (lf 3424565))) (node (node (node (lf 1253511) (lf 3408241) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 9371981911925203976236) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300615) (lf 11812167728) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 8560181050895361425440) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940559) (lf 138550143131694) (lf 14026940559) (lf 14026940559)) (node (lf 16174686381) (lf 1144052855897833524) (lf 16174686381) (lf 16174686381)) (node (lf 52232641372183) (lf 7010510422517748121612) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 118759067680816) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269899) (lf 1117015861950873696) (lf 1269899) (lf 1269899)) (node (lf 103916399648923) (lf 1144052857642664014) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287299617) (lf 104463134605326) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326223) (lf 14764720220) (lf 3326223) (lf 3326223))) (node (node (lf 95119098552483) (lf 16912056348) (lf 95119098552483) (lf 95119098552483)) (node (lf 98530627489893313900199942) (lf 15234875406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 7674674279463350894614) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 783718705347707014) (lf 1117018059967332380) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 124807187480602) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 6494001596149522546714) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 8265069182209072152622) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 124808529166416) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587536) (lf 8117396144929766834212) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 29139004465171) (lf 113258623778892) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363716796102272647188) (lf 1135039059975864378) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103972048137830297584074776) (lf 936825694615896076) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521933496) (lf 12752224318) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12819112091) (lf 138555109187704) (lf 12819112091) (lf 12819112091)) (node (lf 69823216705583) (lf 1135039062526001248) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 6493974571253223391252) (lf 1859747) (lf 1859747)) (lf 3178785))) (node (node (node (lf 303109) (lf 3244383) (lf 303109) (lf 303109)) (node (lf 11342766245) (lf 1135006073687015468) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 1044959918857977888) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 127553684439066) (lf 1663147) (lf 1663147))) (node (node (lf 774698310208405636) (lf 16911663109) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221927) (lf 1135043457217134638) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080978823360086160) (lf 78074720927756) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023603) (lf 8560081975002093977638) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 1026933973664432206) (lf 2214797335) (lf 2214797335)) (node (lf 4228325415) (lf 1144037459110920268) (lf 4228325415) (lf 4228325415)) (node (lf 1802442) (lf 7010456380421731205134) (lf 1802442) (lf 1802442)) (node (lf 14093884496544365527102) (lf 127556100358206) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53328528777233) (lf 837765192095219740) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819243169) (lf 1144052859253276774) (lf 12819243169) (lf 12819243169)) (node (lf 108203214782563847118798886) (lf 101165002326036) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440941))) (node (node (node (lf 204807) (lf 3408231) (lf 204807) (lf 204807)) (node (lf 3959775243) (lf 8855446056262632734764) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947084) (lf 1022425978204897318) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 828750298675085344) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731791) (lf 1116987274514333740) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672361) (lf 8486529193584326639668) (lf 62125695672361) (lf 62125695672361)) (node (lf 134155184308420) (lf 84671790792716) (lf 134155184308420) (lf 134155184308420)) (node (lf 2007221) (lf 8117396151526836600880) (lf 2007221) (lf 2007221))) (node (node (lf 12416458905) (lf 1035945571099918422) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280873) (lf 8486511193479468286030) (lf 136901614280873) (lf 136901614280873)) (node (lf 1576312652513853518) (lf 846773496498749454) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 1144013269854748700) (lf 11476967587) (lf 11476967587)) (node (lf 1017924579749298371) (lf 1022431474018287628) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 57731273498665) (lf 6125012669280108625942) (lf 57731273498665) (lf 57731273498665)) (lf 3424567))) (node (node (node (lf 1253509) (lf 3539313) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 1144052855360962604) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 124807321976894) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 118757993938976) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 1026919680013271092) (lf 11879587985) (lf 11879587985)) (node (lf 8855234388183685070992) (lf 1116994970222952506) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415255) (lf 7674638245168773726220) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 855787295641944120) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236565) (lf 1144037459715145824) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221082) (lf 1135032464785047638) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12986944727638820388896) (lf 8560181040999756775438) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3277077)) (node (node (lf 125906229436579) (lf 1117005965339246620) (lf 125906229436579) (lf 125906229436579)) (node (lf 113812943986883) (lf 124807187431444) (lf 113812943986883) (lf 113812943986883)) (node (lf 136904835915945) (lf 936852086653059094) (lf 136904835915945) (lf 136904835915945)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 1117010363385823260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 1022405086409916438) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899561) (lf 107762206408726) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1646737) (lf 3408249) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 8264979110216524578862) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781587041621250719886) (lf 124809066807384) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 846768000416923684) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 138550545784884) (lf 1543675923) (lf 1543675923)) (node (lf 483379) (lf 8855364999165921312826) (lf 483379) (lf 483379)) (node (lf 1108004270018969750) (lf 828739303558807564) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496543863466164312) (lf 104465953177656) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 51129237069837) (lf 138553767010404) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107373) (lf 1144052858179534934) (lf 12685107373) (lf 12685107373)) (node (lf 123709823844560) (lf 9530228750) (lf 123709823844560) (lf 123709823844560)) (lf 3227927))) (node (node (node (lf 1335431) (lf 3260753) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 1117024657037197340) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1022408385615937568) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 96767358402586) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 95666571690012) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 1135024765519183918) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461298454544) (lf 124809066037336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085497268139327664) (lf 7674701308757696561188) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12147925139) (lf 131950321729612) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 963883575726948428) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 127552744914956) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 14497054808) (lf 1040507) (lf 1040507))) (node (node (lf 12819062935) (lf 139654889250942) (lf 12819062935) (lf 12819062935)) (node (lf 1564847) (lf 1135033565236215908) (lf 1564847) (lf 1564847)) (node (lf 107598678076771388835266596) (lf 87970862596116) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178789))) (node (node (node (lf 1613957) (lf 3408225) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 9371783753541599313964) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 124807187562532) (lf 1695947) (lf 1695947)) (node (lf 7584194605) (lf 6789194540624220913696) (lf 7584194605) (lf 7584194605))) (node (node (lf 9961448974183116652550) (lf 139647037456412) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010555477762724118670) (lf 9371783757939645825076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839151123) (lf 6493920523659648335884) (lf 5839151123) (lf 5839151123)) (node (lf 8121131061) (lf 101166210285606) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893717) (lf 1117005966212005966) (lf 5972893717) (lf 5972893717)) (node (lf 11437512784544570687510) (lf 1117019159478976588) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1810525) (lf 7674566188674247294990) (lf 1810525) (lf 1810525)) (node (lf 17114710206) (lf 8560262135479863541828) (lf 17114710206) (lf 17114710206))) (node (node (lf 1297089471455625232) (lf 1026916379263352860) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 855787295642878112) (lf 1022395190134030348) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 128108608413863) (lf 104463537258516) (lf 128108608413863) (lf 128108608413863)) (lf 3457327))) (node (node (node (lf 598033) (lf 3260777) (lf 598033) (lf 598033)) (node (lf 11745452195) (lf 8855464070661142249516) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 1022425978875985968) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 12617777184) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 95666437718062) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 9150620987438333214772) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 87970325725196) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 104465416306736) (lf 991351) (lf 991351))) (node (node (lf 32437539397651) (lf 138552827502678) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 1135032464248176718) (lf 1531963) (lf 1531963)) (node (lf 53332690051105) (lf 8560117990604973473806) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260685) (lf 120960238452816) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 138550947823644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 1022405085873045518) (lf 15369543875) (lf 15369543875)) (node (lf 66527500738633) (lf 7231844335302459260950) (lf 66527500738633) (lf 66527500738633)) (lf 3309881)))) (node (node (node (node (lf 286727) (lf 3375437) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 1035951066443415580) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 124807187447830) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 120956346138646) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 9371783754641110941742) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 15235268670) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 6789194542823244169252) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403094675) (lf 1008908580172857402) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 8855446063959214129210) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 103363489021964) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 120958627840056) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237020685) (lf 138553901228134) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091061) (lf 1135032465456136288) (lf 16980091061) (lf 16980091061)) (node (lf 123709555343520) (lf 82473304375316) (lf 123709555343520) (lf 123709555343520)) (lf 3162395))) (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 139654889193500) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1022421579755667488) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 104463939911706) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 113258757996572) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 9371954891426951331886) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353743) (lf 1859678) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 118758262374436) (lf 974899) (lf 974899))) (node (node (lf 5838675991) (lf 16912539724) (lf 5838675991) (lf 5838675991)) (node (lf 6936804533563976614036) (lf 1144027563506122828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272217) (lf 8559955861018387841038) (lf 15101272217) (lf 15101272217)) (node (lf 139104597409980) (lf 891817186132803646) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 87971266216078) (lf 94563100622876) (lf 87971266216078) (lf 87971266216078)) (node (lf 17114325179) (lf 1135043460841013348) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 7010555462912068419604) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309861))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 138550008447020) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 1022431475628900388) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 792721501656055840) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745239183) (lf 927836090164428844) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715618958) (lf 8265069185507607035956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832836757) (lf 7674512144379207122956) (lf 14832836757) (lf 14832836757)) (node (lf 2040053) (lf 7674701309857208188966) (lf 2040053) (lf 2040053))) (node (node (lf 10268893333) (lf 138552290615374) (lf 10268893333) (lf 10268893333)) (node (lf 8120639541) (lf 1144046255204073548) (lf 8120639541) (lf 8120639541)) (node (lf 16980386013) (lf 8560027918612425900046) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 127556503011396) (lf 3482023) (lf 3482023))) (node (node (lf 15100813457) (lf 138550142418972) (lf 15100813457) (lf 15100813457)) (node (lf 104465954111648) (lf 1022405085738827788) (lf 104465954111648) (lf 104465954111648)) (node (lf 8781695141208057757862) (lf 936830092662407188) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309873))) (node (node (node (lf 79791760605869320014184452) (lf 3506539) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 8855473077860397006892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 124806381682736) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 882793494203629600) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 1080959577006932014) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 1135039059573211188) (lf 11879686313) (lf 11879686313)) (node (lf 52232775720983) (lf 7231862344203410636812) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 8560181059691454447664) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 1080987064797626464) (lf 12550627475) (lf 12550627475)) (node (lf 11585104749883086422042) (lf 1135039061318041678) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555800657) (lf 12617629710) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244303) (lf 1044953867785846872) (lf 3244303) (lf 3244303))) (node (node (lf 88253503491431971867082756) (lf 125351037075484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630151012419) (lf 1022431474152505358) (lf 56630151012419) (lf 56630151012419)) (node (lf 108807751488355205353373736) (lf 91269531746326) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473723)))) (node (node (node (node (lf 548899) (lf 3359055) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 1144037459110920220) (lf 127004935774371) (lf 127004935774371)) (node (lf 4899528773) (lf 124804636852246) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052578913616040) (lf 846764701210902554) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1812062219) (lf 3383707) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884109) (lf 138550142664750) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434569) (lf 124807858077766) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856721) (lf 846777896021721124) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 1116994970222804999) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 1135032462905999418) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210438467608) (lf 882782499087351820) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905641107641) (lf 891817192441036862) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478164980977407000588) (lf 138554572316784) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 1135033564967780448) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 7674539170375017906196) (lf 1876195) (lf 1876195)) (lf 3375389))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 1135002775152082988) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 1022435873407041568) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 114359544709146) (lf 1958059) (lf 1958059))) (node (node (lf 81000833945388945089052676) (lf 126452897726492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 9371981913024715604014) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353681) (lf 6493893502061884063756) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007267) (lf 6789194543922755797030) (lf 2007267) (lf 2007267))) (node (node (lf 963853893275631750) (lf 963883579015348302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 1026943867054456908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930329) (lf 7305586271203111387150) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529118) (lf 118760007204926) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 104463940632718) (lf 138550008184860) (lf 104463940632718) (lf 104463940632718)) (node (lf 12819341473) (lf 9372026979807314968678) (lf 12819341473) (lf 12819341473)) (node (lf 1892455) (lf 7969822183543728963604) (lf 1892455) (lf 1892455)) (lf 3309863))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 9150548925446248644652) (lf 3959791659) (lf 3959791659)) (node (lf 51132458639373) (lf 1022418281623388198) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 7305739403486046912544) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842263877932630150) (lf 1026915282100977708) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189365777) (lf 9150593965840568942644) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832672917) (lf 6789095450437302304780) (lf 14832672917) (lf 14832672917)) (node (lf 16980549813) (lf 118758396592166) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780629) (lf 1008923973201428566) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 8855401038958056620110) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 747675609777618958) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211529) (lf 118760544075846) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 1008905279020367900) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 124807187365900) (lf 5570601027) (lf 5570601027)) (node (lf 62129454243941) (lf 9932881940) (lf 62129454243941) (lf 62129454243941)) (lf 3473717))) (node (node (node (lf 1384583) (lf 3441009) (lf 1384583) (lf 1384583)) (node (lf 11068532859376786292772) (lf 1135039059036340268) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912858300559) (lf 124807187726392) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 108862389141536) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 138550143148078) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 927843783054819386) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 747674510265991180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 120958090969136) (lf 16712130791) (lf 16712130791))) (node (node (lf 1532059) (lf 138553498271749) (lf 1532059) (lf 1532059)) (node (lf 103916399583387) (lf 8855446079352376918102) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517712) (lf 7305793436785970806798) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178773) (lf 127558113624156) (lf 3178773) (lf 3178773))) (node (node (lf 99517145063587) (lf 139646433067036) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 1022401787740766228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 8560117995003019984918) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 138553766739996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 1022431474957811738) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 6789149501329412243482) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 8855364992568851546158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395921) (lf 1044959922079203408) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367919587504) (lf 8560118002699601379364) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 83417800140907063963435012) (lf 113258757996620) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447603) (lf 9372026955618059157562) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691900407449987383320) (lf 114358605185036) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1121531563521802424) (lf 13154877508) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805764239) (lf 138555109204088) (lf 10805764239) (lf 10805764239)) (node (lf 8523341871) (lf 9372026976508780085344) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 6789122476433113088020) (lf 1876069) (lf 1876069)) (lf 3211553))) (node (node (node (lf 565253) (lf 3277151) (lf 565253) (lf 565253)) (node (lf 11879653543) (lf 7896044227642150830124) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 15235022880) (lf 1663051) (lf 1663051)) (node (lf 1071986468854513834) (lf 6493992592248802672672) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 79174300680324) (lf 16912523292) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015240155279) (lf 9372062977818008420398) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080987069898670224) (lf 5534689831825006821388) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859763) (lf 96768163708966) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 1035941172919189582) (lf 3825410071) (lf 3825410071)) (node (lf 4228325399) (lf 1035953265466703948) (lf 4228325399) (lf 4228325399)) (node (lf 1802394) (lf 84671925010446) (lf 1802394) (lf 1802394)) (node (lf 115457101795695841518534718) (lf 108864805060676) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1297054836503805968) (lf 95662612267036) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12685090993) (lf 1135043461646319728) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563297027211302) (lf 990895282047385620) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457325))) (node (node (node (lf 335879) (lf 3424615) (lf 335879) (lf 335879)) (node (lf 11745468587) (lf 9150593961442522431532) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 1022435873809694758) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 8560118000500578123808) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 138550008184837) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 8855464075059188760628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960776175764) (lf 6493974566855176880140) (lf 120960776175764) (lf 120960776175764)) (node (lf 2023543) (lf 8560118009296671146032) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 1117010364392734806) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 8855446074954330406990) (lf 136901614280857) (lf 136901614280857)) (node (lf 12913288357932668993614) (lf 7674638246268285353998) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3326217) (lf 972891875030270032) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 102259682131996) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1022438071088152588) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 84672461881366) (lf 66528037642343) (lf 66528037642343)) (lf 3522871))) (node (node (node (lf 1384581) (lf 3424627) (lf 1384581) (lf 1384581)) (node (lf 103915728511147) (lf 9150395804158429397038) (lf 103915728511147) (lf 103915728511147)) (node (lf 113813078204559) (lf 124807724630084) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 120957017227296) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027071633) (lf 1026919677798285319) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 138550947971130) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 8117360102938608271372) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 936852088934760504) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 1035953267547095140) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844155546) (lf 9371972927815693402198) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709890961617) (lf 108861181181966) (lf 123709890961617) (lf 123709890961617)) (lf 3293461)) (node (node (lf 125905692598437) (lf 138552290164764) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 1022438071625023508) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803301) (lf 12617695254) (lf 136905372803301) (lf 136905372803301)) (lf 3260741))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 138552827101212) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023109831) (lf 1022408384944848918) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803273) (lf 108861718052886) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1384601) (lf 3424633) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 8855274920576303972398) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656526) (lf 127558584074344) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129722499121) (lf 7010510435711887654948) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812111379) (lf 1144013269854748677) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 1135020368277913658) (lf 12550840499) (lf 12550840499)) (node (lf 135254360244374) (lf 101164465455116) (lf 135254360244374) (lf 135254360244374)) (node (lf 13872496543863466164280) (lf 107764488110136) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143888187405) (lf 1144039658604183652) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091067) (lf 8486529217773582450784) (lf 16980091067) (lf 16980091067)) (node (lf 1013430876934635680) (lf 127552879132686) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277079))) (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 138554572144668) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1022413883174158368) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 101165404979226) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 98965106622492) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 8855446057362144362542) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 1044959922616074328) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 104464611000356) (lf 958547) (lf 958547))) (node (node (lf 12147957909) (lf 136348368306252) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447573) (lf 1026933971449659468) (lf 103916265447573) (lf 103916265447573)) (node (lf 136904298930391) (lf 6124985643284297842702) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007675) (lf 14765490268) (lf 1007675) (lf 1007675))) (node (node (lf 12819062927) (lf 139654889267326) (lf 12819062927) (lf 12819062927)) (node (lf 17114325167) (lf 9371981942711529554020) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132933) (lf 7010501419716539875348) (lf 130307766132933) (lf 130307766132933)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 15637749925) (lf 927836086473424940) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 1022421580024102948) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 7674638256163890004000) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593089371192508422) (lf 783720902088310828) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715651750) (lf 927840484519936052) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1522263958621798418) (lf 6789068428839538032652) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 7852564533) (lf 855787294433984550) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825475609) (lf 1117005965339246599) (lf 3825475609) (lf 3825475609)) (node (lf 11437512784544167936022) (lf 138553900974156) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 53332555702301) (lf 87970459942926) (lf 53332555702301) (lf 53332555702301)) (node (lf 140204243271870) (lf 118760409858116) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10625756950164750401552) (lf 1035923578652311580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 104466222612656) (lf 1022398488668962828) (lf 104466222612656) (lf 104466222612656)) (node (lf 135805189808295) (lf 882786897133862932) (lf 135805189808295) (lf 135805189808295)) (lf 3178801))) (node (node (node (lf 335897) (lf 3359083) (lf 335897) (lf 335897)) (node (lf 12550791339) (lf 9150611975841031946284) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784527) (lf 1022431476434206768) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927727) (lf 7674701306558673305632) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 927837189810274350) (lf 3288604689) (lf 3288604689)) (node (lf 11879702697) (lf 1135033562014990388) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587207) (lf 6789140486433576091660) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800679) (lf 7305793455477668479024) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404224881745549475850) (lf 1144031962157006934) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11585104751532957909034) (lf 8855473096552094679118) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018385) (lf 101164599672846) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326221) (lf 13959413840) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 1144016568389681180) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 1022413881966198798) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738601) (lf 87970996813846) (lf 66527500738601) (lf 66527500738601)) (lf 3359035)))) (node (node (node (node (lf 155659) (lf 3391821) (lf 155659) (lf 155659)) (node (lf 6912598055) (lf 1080987063388209180) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489772093574) (lf 1022425977131155478) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8855486620552901755048) (lf 10067099670) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 927837185985052718) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 15235317828) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 8117360116132747804708) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013707411) (lf 1026922978548154426) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 9150593969139103825978) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 12617613324) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775325369) (lf 12348801080) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127537679366701088780) (lf 138553901244518) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091053) (lf 9371972933313251541088) (lf 16980091053) (lf 16980091053)) (node (lf 1013430876934635680) (lf 6493947549655459119124) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195163))) (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 6862972516317008347180) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1022424878290599968) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 107762474844186) (lf 1941675) (lf 1941675))) (node (node (lf 42333143965709) (lf 117656804573212) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 1135032462100693038) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573265) (lf 15571116136) (lf 123709085573265) (lf 123709085573265)) (node (lf 811059) (lf 120957285662756) (lf 811059) (lf 811059))) (node (node (lf 10256777027746147745798) (lf 139646903238732) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424759972) (lf 1035945568885194828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885001) (lf 81373390077966) (lf 16711885001) (lf 16711885001)) (node (lf 139104597278908) (lf 108864402407486) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 104464343318678) (lf 1008900880973791260) (lf 104464343318678) (lf 104464343318678)) (node (lf 17114325167) (lf 9372063007504822370404) (lf 17114325167) (lf 17114325167)) (node (lf 8707908163813707907236) (lf 8117360107336654782484) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326245))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 8265069181109560524844) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132727140421) (lf 936838890701586468) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980517101) (lf 8560081971703559094304) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892722831) (lf 927836090298646572) (lf 13892722831) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 1135020367875260468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449541) (lf 81373255860236) (lf 16443449541) (lf 16443449541)) (node (lf 16712114357) (lf 855775194974240806) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780631) (lf 138552290164743) (lf 10805780631) (lf 10805780631)) (node (lf 8120639529) (lf 138555109081164) (lf 8120639529) (lf 8120639529)) (node (lf 2072797) (lf 90169483231246) (lf 2072797) (lf 2072797)) (node (lf 3514795) (lf 936857580453101638) (lf 3514795) (lf 3514795))) (node (node (lf 1843361) (lf 1144009971319816220) (lf 1843361) (lf 1843361)) (node (lf 103366442483872) (lf 1022407284762116108) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076843046387410583718) (lf 114359142055956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375413))) (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 9150620983040286703660) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 11811971120) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 8560172043696106668064) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715087) (lf 1116988374025961518) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833321) (lf 1135043457619787828) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 90169349013516) (lf 48934106488855) (lf 48934106488855)) (node (lf 974951) (lf 108863462883376) (lf 974951) (lf 974951))) (node (node (lf 1269907) (lf 1117015861816655968) (lf 1269907) (lf 1269907)) (node (lf 94905178124557991190806554) (lf 9372026966613175435342) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555800609) (lf 855762000834707470) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260687) (lf 14496284760) (lf 3260687) (lf 3260687))) (node (node (lf 88255274378863047984037892) (lf 131948912148508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883331) (lf 1022435872199081998) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789404901) (lf 6789194535126662774806) (lf 132506789404901) (lf 132506789404901)) (lf 3506491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 1035953265466703900) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 15234940950) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 7674566195271317061658) (lf 909421) (lf 909421))) (node (node (lf 5033287691) (lf 3408255) (lf 5033287691) (lf 5033287691)) (node (lf 6936768500368374268044) (lf 1144009971320061998) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192783) (lf 15235334214) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 7010591500505180471332) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 801725406134829203) (lf 138550948438074) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11363716797751741530148) (lf 1135033562417643578) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691900407449987498008) (lf 107761535320076) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 136904835801273) (lf 936853188714823742) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805797015) (lf 1144046255673950320) (lf 10805797015) (lf 10805797015)) (node (lf 4228341807) (lf 9371981940512506298464) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 84672327663636) (lf 1892579) (lf 1892579)) (lf 3391773))) (node (node (node (lf 106501) (lf 3342685) (lf 106501) (lf 106501)) (node (lf 7046832169) (lf 9371729710346070769708) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 1022438072430329888) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 120956614574106) (lf 1859787) (lf 1859787))) (node (node (lf 81000834017446539126980612) (lf 131950321729564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 1135039059170557998) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080987069898670280) (lf 6789041407241773760524) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007219) (lf 846773498109362214) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 1008919575154917454) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 1117015860944044108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9150593986187843141784) (lf 82472901722126) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884496544902529086) (lf 120959030493246) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1318945) (lf 1144008871808172060) (lf 1318945) (lf 1318945)) (node (lf 12819308721) (lf 1135043460975231078) (lf 12819308721) (lf 12819308721)) (node (lf 57731273252903) (lf 8117396136133673811988) (lf 57731273252903) (lf 57731273252903)) (lf 3326247))) (node (node (node (lf 1630343) (lf 3539301) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 1135024765384966188) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947140) (lf 124807187578918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484269) (lf 7969822190140798730272) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187857) (lf 1035922481221517356) (lf 1187857) (lf 1187857)) (node (lf 62125695688749) (lf 1135030263480057908) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443482261) (lf 846761401736445964) (lf 16443482261) (lf 16443482261)) (node (lf 2007269) (lf 11140841510) (lf 2007269) (lf 2007269))) (node (node (lf 12416393365) (lf 1008923973335646294) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 1135024767666667598) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701903) (lf 8560036925811680657422) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227913) (lf 120959567364166) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 1035926877187244060) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1022421578413490188) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 127553281785876) (lf 66527500755045) (lf 66527500755045)) (lf 3522869))) (node (node (node (lf 1646727) (lf 3457393) (lf 1646727) (lf 1646727)) (node (lf 11068532859376786292748) (lf 1135043457082916908) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405666967751) (lf 1022421581366280248) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 8117504229121800667168) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 1144009971790233646) (lf 11879456909) (lf 11879456909)) (node (lf 16174686377) (lf 1008908577555447866) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 91268860657676) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 11811930160) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 138553498574944) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 1135030265761759318) (lf 105015911211163) (lf 105015911211163)) (node (lf 106389051217826615441096736) (lf 8560172033800502018062) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195157) (lf 15570108510) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499043) (lf 1008919572671741980) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 1022405086275698708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 101165136543766) (lf 132506789404841) (lf 132506789404841)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 1035920284480454790) (lf 1080990361923141660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 1022438072027676698) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 7010510430214329516058) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 9150512897748741242926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 13959454800) (lf 62128917192777) (lf 62128917192777)) (node (lf 8892402629997261095088) (lf 101166076067876) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10182728842672787832836) (lf 117656670355532) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101716973740181) (lf 1135043458022441018) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272279) (lf 118756651761676) (lf 15101272279) (lf 15101272279)) (node (lf 9187586568371679461560) (lf 13289095238) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12819112087) (lf 1144050653720461432) (lf 12819112087) (lf 12819112087)) (node (lf 12819325103) (lf 1135043460572577888) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 846764700808249364) (lf 57731139018789) (lf 57731139018789)) (lf 3244321))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 8412553061706957799468) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 1022408385884373028) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 6789140497428692369440) (lf 1941613) (lf 1941613))) (node (node (lf 94567463469188) (lf 16911663111) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015105904807) (lf 1144052855495180334) (lf 105015105904807) (lf 105015105904807)) (node (lf 8855446076609906933904) (lf 5682263784414951669772) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 135256306630834) (lf 846777896155938854) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 5972893719) (lf 1035941173053407310) (lf 5972893719) (lf 5972893719)) (node (lf 3825524759) (lf 1117018059967332428) (lf 3825524759) (lf 3825524759)) (node (lf 14765605018) (lf 6125039686479826386958) (lf 14765605018) (lf 14765605018)) (node (lf 17114775790) (lf 7969930296323065118788) (lf 17114775790) (lf 17114775790))) (node (node (lf 10625756950164750401552) (lf 927837185984806940) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685090977) (lf 9372063014101892137072) (lf 12685090977) (lf 12685090977)) (node (lf 131407277777095) (lf 103364025892884) (lf 131407277777095) (lf 131407277777095)) (lf 3522861))) (node (node (node (lf 598023) (lf 3457383) (lf 598023) (lf 598023)) (node (lf 11611234467) (lf 1135030262943186988) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114897932) (lf 15235072038) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211023) (lf 101165807632416) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 138550008913964) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 9150611980239078457396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134155184308372) (lf 6789122472035066576908) (lf 134155184308372) (lf 134155184308372)) (node (lf 8523817079) (lf 101166881374256) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139161) (lf 138552827101189) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 1135030265224888398) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 792711606051405838) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 8560262142076933308496) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 927843783054671900) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 124803965763596) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243881) (lf 6125039690877872898070) (lf 62129454243881) (lf 62129454243881)) (lf 3211577))) (node (node (node (lf 1646725) (lf 3539315) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 1135006073821233198) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532684431) (lf 124807858847814) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718383) (lf 1044923081460269088) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 1080962875541815348) (lf 14027202705) (lf 14027202705)) (node (lf 434227) (lf 1144016568389828666) (lf 434227) (lf 434227)) (node (lf 135254427492550) (lf 792710506539778060) (lf 135254427492550) (lf 135254427492550)) (node (lf 1144050661371723990) (lf 12617973816) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 51129505521691) (lf 1080989263820882020) (lf 51129505521691) (lf 51129505521691)) (node (lf 846779546229620890) (lf 1135033564296691798) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890961569) (lf 114358739402766) (lf 123709890961569) (lf 123709890961569)) (lf 3326229)) (node (node (lf 125906229469349) (lf 1144027563506122780) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486189767) (lf 124804502634516) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789388489) (lf 7674701301061115166742) (lf 132506789388489) (lf 132506789388489)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 1144031961552699420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 1022413882503069718) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803241) (lf 114359276273686) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1646745) (lf 3449251) (lf 1646745) (lf 1646745)) (node (lf 130304007577765) (lf 9150422825756193669166) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416623758) (lf 1859772) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129454063665) (lf 7305658340891777351716) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 1144013270325116980) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 8855401027962940342330) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 855787292689154060) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 114361557975096) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 51129505521685) (lf 1144039658738401380) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100906021045) (lf 8855464099248444571744) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709823844512) (lf 5903633724897170210836) (lf 123709823844512) (lf 123709823844512)) (lf 3293463))) (node (node (node (lf 1204363) (lf 3162451) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 1144046255204073500) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1022418281220735008) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 990895282450038810) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 102263641554972) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994319) (lf 9150593962542034059310) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573321) (lf 15235481688) (lf 123709085573321) (lf 123709085573321)) (node (lf 958515) (lf 107763145932836) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 16912056325) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 1117005965339246668) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272265) (lf 6789068429939049660430) (lf 15101272265) (lf 15101272265)) (node (lf 139104127525053) (lf 1540190) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12819030159) (lf 783720896249823260) (lf 12819030159) (lf 12819030159)) (node (lf 2089151) (lf 1135039062794436708) (lf 2089151) (lf 2089151)) (node (lf 128108474179749) (lf 7010510426915794632724) (lf 128108474179749) (lf 128108474179749)) (lf 3227941))) (node (node (node (lf 122887) (lf 3473761) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 1008900880974053420) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 1022424878559035428) (lf 1663171) (lf 1663171)) (node (lf 7315693613) (lf 7969786161343779700768) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723237347941498886) (lf 810742499852582956) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 1008905279020564532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836805) (lf 846758103201513484) (lf 14832836805) (lf 14832836805)) (node (lf 16980582645) (lf 936852087726800934) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972959257) (lf 1117005966346223694) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 1117024657037197388) (lf 1515577) (lf 1515577)) (node (lf 1567305453124812828) (lf 6125057700878335901710) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 3195139) (lf 120959433146436) (lf 3195139) (lf 3195139))) (node (node (lf 1319065) (lf 1080959575597105180) (lf 1319065) (lf 1319065)) (node (lf 104466222612640) (lf 1022399588180606988) (lf 104466222612640) (lf 104466222612640)) (node (lf 9076870068535266394310) (lf 107762072190996) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244337))) (node (node (node (lf 598041) (lf 3391851) (lf 598041) (lf 598041)) (node (lf 12550758563) (lf 1135032461966475308) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 1022435874480783408) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735119) (lf 104464342564896) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436088337) (lf 1008901983103090734) (lf 5436088337) (lf 5436088337)) (node (lf 11879702673) (lf 9371981916323250487348) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587159) (lf 846766899294666764) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800663) (lf 8560172052492199690288) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270030489893355530) (lf 1026943869269082208) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 11585104751532957909018) (lf 1135033563759820878) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690018337) (lf 855787292823371790) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 127557308317776) (lf 3162383) (lf 3162383))) (node (node (lf 55528894308389) (lf 113254932774940) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 124807187382286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642281) (lf 846766899965755414) (lf 66528037642281) (lf 66528037642281)) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3457357) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1117015860944044060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 1022431474689376278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 127553416003606) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 1008901980485681198) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 1022435875957178438) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 8560081973902582349860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403111059) (lf 1035930177802911802) (lf 10403111059) (lf 10403111059)) (node (lf 837768498751226002) (lf 1135030263882711098) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769417) (lf 7674701295563557027852) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641238745) (lf 127555697705016) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164982626875818004) (lf 1144040758115811430) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 139100905971885) (lf 8855473106447699329120) (lf 139100905971885) (lf 139100905971885)) (node (lf 827491) (lf 6789095454835348815892) (lf 827491) (lf 827491)) (lf 3244315))) (node (node (node (lf 1597587) (lf 3227993) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 8412499018511429255212) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1022425977802244128) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 108861986488346) (lf 1958115) (lf 1958115))) (node (node (lf 42334217805837) (lf 123151744991239) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943849737030778894) (lf 9371972905825460846638) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178595473) (lf 5903597691702104670220) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395718072385586) (lf 11006623780) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429659287) (lf 139646433067015) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759956) (lf 1080981565829988428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711884953) (lf 5903633721598635327502) (lf 16711884953) (lf 16711884953)) (node (lf 1139544861982818492) (lf 936853182406590526) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 104464343318670) (lf 1026915279751708700) (lf 104464343318670) (lf 104464343318670)) (node (lf 12819341497) (lf 1144052859119059044) (lf 12819341497) (lf 12819341497)) (node (lf 9003056068993060733092) (lf 792714904586289172) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162407))) (node (node (node (lf 1171591) (lf 3391845) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 8855364991469339918380) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1022435873675477028) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 96767761055776) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892706443) (lf 963864887183458348) (lf 13892706443) (lf 13892706443)) (node (lf 1450033) (lf 1135024765921837108) (lf 1450033) (lf 1450033)) (node (lf 14564237461) (lf 82472767504396) (lf 14564237461) (lf 14564237461)) (node (lf 16980549861) (lf 104464745218086) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393367) (lf 138552290631758) (lf 12416393367) (lf 12416393367)) (node (lf 8120639513) (lf 139654889193548) (lf 8120639513) (lf 8120639513)) (node (lf 16980386013) (lf 846767998940528654) (lf 16980386013) (lf 16980386013)) (node (lf 3383707) (lf 114362497499206) (lf 3383707) (lf 3383707))) (node (node (lf 15100813465) (lf 837768490630152220) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 1022408384273760268) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 118757188632596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391797))) (node (node (node (lf 1187975) (lf 3375473) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 1135033561478119468) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 15235153968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114734831) (lf 107762877497376) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 1116988373152940039) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 9372062981116543303732) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 846767998806310924) (lf 52232641470487) (lf 52232641470487)) (node (lf 974935) (lf 114361021104176) (lf 974935) (lf 974935))) (node (node (lf 12550627467) (lf 1117015860944044039) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 1135043459364618318) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555735073) (lf 8560145012202737745934) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293455) (lf 127557845188696) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414891845003001860) (lf 136347495530524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 1044959917650018318) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 96767089967126) (lf 136904835916005) (lf 136904835916005)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 127005338427555) (lf 1080989262411497500) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 1022405086678351898) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 87971265249306) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 7896134300734210031662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 1022435876628267088) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506789224625) (lf 7674674287159932289060) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 138550948454458) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530132) (lf 9150666026733141884986) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691900403601495359512) (lf 108861046964236) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1121531563521933528) (lf 104466221875262) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805797007) (lf 1144046255808168048) (lf 10805797007) (lf 10805797007)) (node (lf 8523341883) (lf 9150666047623862812768) (lf 8523341883) (lf 8523341883)) (node (lf 1859779) (lf 6125039689778361270292) (lf 1859779) (lf 1859779)) (lf 3490077))) (node (node (node (lf 172037) (lf 3162463) (lf 172037) (lf 172037)) (node (lf 7046897705) (lf 8412526040109193527340) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 124805307940896) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 10335535130) (lf 1859755) (lf 1859755))) (node (node (lf 95117487743115) (lf 136348502523932) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524477583) (lf 9372026949020989390894) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008921229322158224) (lf 7010402336126691033100) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023651) (lf 792724800190939174) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 1008919575289135182) (lf 1677910037) (lf 1677910037)) (node (lf 3825623063) (lf 138553498271820) (lf 3825623063) (lf 3825623063)) (node (lf 14832722075) (lf 6125012664882062114830) (lf 14832722075) (lf 14832722075)) (node (lf 14093884496544902398014) (lf 12751454270) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 53328528777241) (lf 810743593928343580) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819308705) (lf 9372063008604333998182) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563847118798918) (lf 828743701605318676) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375405))) (node (node (node (lf 139271) (lf 3359079) (lf 139271) (lf 139271)) (node (lf 3959775267) (lf 8412724198492798189612) (lf 3959775267) (lf 3959775267)) (node (lf 100344237589254090412032012) (lf 1022421580158320678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 8117396142730743578656) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 1080958477495304236) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688745) (lf 9371954894725486215220) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443285653) (lf 7674539165976971395084) (lf 16443285653) (lf 16443285653)) (node (lf 16443547829) (lf 127554489745446) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877013) (lf 1026938371845161046) (lf 14563877013) (lf 14563877013)) (node (lf 16711622837) (lf 8412724217184495861838) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418639) (lf 91268994875406) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260681) (lf 13288325190) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 138550545121308) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1022425976460066828) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 6051225692985136201750) (lf 57731273498697) (lf 57731273498697)) (lf 3408183))) (node (node (node (lf 1187973) (lf 3482023) (lf 1187973) (lf 1187973)) (node (lf 11068532857727317475340) (lf 9372062976718496792620) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858267791) (lf 15235219512) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 114359947362336) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 1144009971924451374) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 1080966172667117626) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 7010555458514021908492) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 127555160834096) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 138553498271751) (lf 12550627467) (lf 12550627467)) (node (lf 855787295844221098) (lf 8486529212276024311894) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12986944728738600452128) (lf 107761669537806) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227925)) (node (node (lf 125905692565667) (lf 1080977167783411740) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 1022413882368851988) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915977) (lf 855787293360242710) (lf 136904835915977) (lf 136904835915977)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1138823) (lf 1138823)) (node (lf 1035923583082487942) (lf 1117019159478976540) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 15234973722) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 7305658335394219212826) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 136348368306183) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 1135020367472607278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 15235416144) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919390896) (lf 855787294299766820) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182836929063844724740) (lf 125353251864652) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 9372062984415078187066) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 120955675049996) (lf 14564384969) (lf 14564384969)) (node (lf 1121531562716496056) (lf 114361826525264) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12819112079) (lf 1144050653250650119) (lf 12819112079) (lf 12819112079)) (node (lf 1564859) (lf 9372063005305799114848) (lf 1564859) (lf 1564859)) (node (lf 107598678076773038304280644) (lf 7674566191972782178324) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089))) (node (node (node (lf 1220741) (lf 3342687) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 9150422824656682041388) (lf 15637749927) (lf 15637749927)) (node (lf 12175202411205714526218) (lf 1022413883442593828) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7584194661) (lf 6789149504627947126816) (lf 7584194661) (lf 7584194661))) (node (node (lf 94567664820356) (lf 16912539676) (lf 94567664820356) (lf 94567664820356)) (node (lf 105015105872015) (lf 9150422829054728552500) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080987069898621072) (lf 5903624713299868942348) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007157) (lf 7674674288259443916838) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 1080977169192976462) (lf 2214797333) (lf 2214797333)) (node (lf 4228177943) (lf 138553766740044) (lf 4228177943) (lf 4228177943)) (node (lf 14765605018) (lf 6493974567954688507918) (lf 14765605018) (lf 14765605018)) (node (lf 140204243271870) (lf 8560226106682844512324) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1297089471455658008) (lf 963865983540641820) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12685025441) (lf 1144052859924365424) (lf 12685025441) (lf 12685025441)) (node (lf 131407277777063) (lf 12617678868) (lf 131407277777063) (lf 131407277777063)) (lf 3408175))) (node (node (node (lf 139269) (lf 3539303) (lf 139269) (lf 139269)) (node (lf 12550774955) (lf 9371954890327439704108) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 1022418282294476848) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 990895282852692000) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 138550008930348) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 9371972909123995729972) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134154915709076) (lf 846764700271378444) (lf 134154915709076) (lf 134154915709076)) (node (lf 8121147495) (lf 12617908272) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161576596) (lf 138552827486294) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 9371954909019137376334) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051161) (lf 8560081961807954444302) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195149) (lf 118761215164496) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 1008908577555300380) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 1044959917515800588) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500754985) (lf 6493974572352735019030) (lf 66527500754985) (lf 66527500754985)) (lf 3227961))) (node (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 103915460059301) (lf 9371756733043346669614) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071971074416656582) (lf 114361826566224) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040714415) (lf 10738188320) (lf 16040714415) (lf 16040714415))) (node (node (lf 7674638256168252850316) (lf 1116991672560844852) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 7896134307331279798330) (lf 3959857203) (lf 3959857203)) (node (lf 118761685827734) (lf 96766418878476) (lf 118761685827734) (lf 118761685827734)) (node (lf 2039929) (lf 7674701319752812838968) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 1117018060839911524) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 1135039061854912598) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890896033) (lf 118756785979406) (lf 123709890896033) (lf 123709890896033)) (lf 3162391)) (node (node (lf 125906229502117) (lf 1008923970718318620) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 9932922900) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 855766398881218582) (lf 132506789388457) (lf 132506789388457)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p32148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117c03685b308121b9412886670e4600f4020839b041a119c7f9827119dd1d2603d806d003616cc10d807d003a117c20486e50c8e23c4128801700ee034c333872300820e6c10684670e9607a439a890307022452233c6e50cce1c8c1cd820d1a8e3a1c2338748a183164c86050c3807a010414f838912060a64391824f04be24541cc873b05fe22547c8836490b7216c4438816a1831b242fd85a8a17f0d5c19850bd8a4213f285dc87710a542e629484dea16f1e7c0e150b58cc216da3aac87f0eaa01aa83fc4a320fe01aa859c14f011542c627b81b0a15f4234845871aa15b20ac3bfc88b0efd42ae299808aa117056484550a9837a42468488782a14f20b43bac88d0ee9429620e851aa147423c3a950a18f3a07123b7c7cb107a1dba7f2c10302591d7e7f2875ea13f12cc045509d87362a2284dc8970fb3221c3ec50998d8a21ee443887b0d5d1f3e44787cea12f1dac417c87f105d42563cc876791161d9a849c82f212321fc3ce482990ba1faa279c6eb09e620a42db481f903e423e446875ea11b056c845c0f90115422621a8716a10f03ec04550858ebe22343c047d79f221f5a841c51b0eaf01ac3ab8830a0ff41fc3aa5081905e41fe43f8820930f0eec34d47a790fe1e9a4c2c985130e022a83ec0f1011541ee0ae808aa0f30bdc17a808aa0ef0b8c83ac673059141ce37b90718cea1cfa837c725072e2122836c25304ae07aa823d0470e7d41ae3158f7690cf1974247862510ce11aa834c84b1035419e0ae824720cb03f40454ffd8fe61fba42ec87710b93fee3128ffd0fd51cd639283971ff51aae39187350d560d92831c3ef1929204e44988129fff16447ff50618dca1984399505f8c6a14fa82ec3ef0b6d416e326872aa0b3151432480af1f6d415e368872ca0ab10cc04550538f321e2e445878aa0a31e7c827c75700d51f7e43f87dea09b0914308486790ce223c40a47e3907a1f8a825c51d0a0141262e1860e8e9f1d3c3db50478d720dda822c65b0e65410e339869e90d321a431250418cde1cf281fc64f0886409a81ec6f90e794076185830d203a150281dc48f0d1940e6132839d06f540de132863aa06b034424247398e461ce2819c6670e7140c6337874290931ba439b474d8e9a21227f6c06b1fda0d42817c65b0dd21cca816c6f907421d02815c1730a8140a633487230dd20e6c39a50278ce218ea222c445088200ca812c7230dca198439a45bb8b2216ea811c23f047216aa810c5950b32086a432c74f10ca189280fc449203b111c019501b82e640662a4853aa02f400444b50158b2e16640195013873e0dfa808c6e70aae1cca407c877101d403e321848f087a40360578458a0173df443750098cb6401e3918734a00b399c6e181851a21400e0ef82208fcf034413283a905911d262c8862510ce1d243df8859112a0abc2dd84690e751d2e2c887e70fd61d243a587bf10b221a415785bb08ce18923e0c7c12003221c42d4f819f0218927ffc3ef0b7520a642e887710513fce39d8ff305593ff643b88689ff70c0c1b24ff984aa0c0c1b64ff78da2153439447338e461cca7fac54f0da21ca23e1c8770f853fce3e1887711313fc610c867904393fbe02982190cf23f1a7f6c7e10eaf21b43ab4feb87aa10222dfc0530b7e0ae410d4fe9808208e40eb820486570cac35a8334817300f414480b89fcf1dd47f2c88d0f353f8e06f81ba821b043435e4fe1860a0dda7efc42908ea12e272dc6b909f9393672d8e43046e393272dc233046a396a7eec03f02aa022a7edc5c3085a3f4a736c1d7040539a67348e71082639b2734c419083e39a215ec2bd06ea07741354fd380a63f4a7ecc053047a022a7ebc10b024d3f560858155024d3f4e10e803108153f4602a842d01153f3e74086871ced3f361478fc89f97042c19381269f9300f405c47a5911a1e927e2c0531f893f1e11c805303ae087215ac2b5000d3f1610e801b0115001e029823b043d00060078007000201ac1f887510fff222c3ff4fc38de23f0633e83a50e7d3efe32886cf0e553ef61ae835f01153eee21b808a9f7305cc7d5c39f1f553ed62a485290b0d3ece2a48f949f633e3c311845a9f5b2044312874d10d53e9e33f84889ec305b40b8803296cb111c2044b4191261f9225dc4bb176528761cc866904aa202e39183030dd20db47c987348977287440584bb0a7215345d84a6b9f2e15ca25dc55d088614dc5a08b650a8a15542468f61096b12d404184ba90171c8c535880b0e9e22447d6854108862d943338fa694d715145a0480b97623ecc7d88a6b10163ed45d8854d0a7d3ede246843d08b13ed621d844316822d9432480af091a11627d9c6d117613ec632a8fa29e2b18e42a04f119e22341c2278f149f5f12342bb4fad8aaa3e0c5b24fab84be0e0c1bd4f8f8c923e3a7d4c723073219a412a87391f260da27d3c6e90e653e9632a86d11f470e343954fa1860a0cca15dc1ad057606aa7cfc5930b513e763c1887f0ed53e6e1ab832e9f3310c438b4f979efa21027cac4430a713e4e44a8f91911e1f9a7c7c0af04ed3e3617f83649f1712342b94f89886618427c3c767111620727c2c1731f07110c2a04f81911e219a7bfc3a70e853df644988908e5f1b443974f7b8e9a226a7bcc3d7081d3dde2a685388c17154421e83ef08d5182630480890c15) (ReplayFast.packedGroup 6 0x1ebe44687f68f1b22343c644c5911613123adc88b106d1d6644587ae8d5f21f4357462590d61892262c827098910fe404843e80d71d6c03547538eb201aa3a8c75300d51d1e3a8806a802b1d1c00a47ef8fde1fcc44e873aa0671c8c81943658e4a0d921b6c72506d90d9e392836686d71c941b5473b8e461cea2d0c58f0b41168e2c785a296cb01545b250fd80aa43f2876c64f21d9437e2cb90de8cdf1654337507784b641da801c053200516fe11d85be9fdf08e47f74ff180a63fc205cc0f50171408e2c990229fd701547f547e78cfe1f9a808c667202139b611c8e6c857b029415e4fd5807e3f527edc23f1fb53f5e01f8fd68433014c10c421b80a6086a10ec05304390886029822088170154205440f80aa103a204c0550811101e02a8406881b01542064f7980aa3de210fc053043d080e0208202817b00f405e40bb807a02ea0f1c59903c50f662cb83d8824f00fc09340d3809e034a2e7c5950b9d04ce0288132817f00f405f45ab8b2616aa2d7c5930b5d17362ca85cc8b9716542e545c98b2a17222e3c5950b8d0806020820084130104104420580820812103c041040d0f9e02183e68b5b164c2d645b18b2616c286dc04121b5430632590c0a18b193c862502180a64082884c4430c75441e3658718a20b028c31d51039dee3bc43808edca20318dc35e50ff9cc63c842b88f229ef719842dc481b8e46199c236873b1ef6206a87ec47116c943ee35986b70e2d43e60278053058d43de36490f58bf61c5a139c64703d209ca879c05509fd43c62cc8637040a0a62877c43d091a11b2876c2f321a943ae37286e716f943a66b882a51d9d3e667cc85550aa62d527cccb5d0aae2dd22d4c6c91f3216a2873ce2302f633fa872c6f50d96438e290871aa1c319a43308ab0a1731bd428047218d9642e238fc71f0d621c8286fc42b08620f62855c5312155437636586bca1b701cc01182049e5f14c42c54f2b9ada3cbc2318f2aa1b31b2c2968716a1ab19c4257869ea1a319c430284a90d31433e3f787f3219d43360cb8540a187164433286ed218543260e683caa18708342dc50bf85e20a7a3f2c03f008642fa3a7c74f0fc91f063e082ac8f9b163c42687cd0b420c542e883470e313a162ca8e849d070bc412f82989bcf3a4c6f3833d1d051eee43b87baa17f14a426d50a382fe305a7e1c3ef192538467088d9902fe336a7c6c2551f193a566d1817f19c53a162f886f30cdd375e13d863a9b4b1f4c10582cf055933a66d1885399c605fc70b481983d23a82255c67109561a7a3e9c5f10f7319b434d446790ee206219ac33519be05fc709433582f2061466a406d808643044c1858f08ce17442f8898b00da1acc35d86370c5e0cd448186c5218643141748fc311ba268c32381e90dca19842d0884d11261f9442b90cd0b72082c1624335807e010485f406d88ce17c44c585d1008643044c1807900ee00fc01e804100f601f4864806d0ce6431446e82e91f861a7c4d190a30f72240c3668357066a3f141c083b30596245445d83971d0a36946748e9502fe0cf40cb819b1bad1ee633086e50e46191c2c786c50b42213442888531126221c43b87e510ae1ee43e990cd0b72082c162824f04ca245417f90d4a147262c7e189a30cc21b94391807900ee00fc020807b00fa43440f489030d9a0d5c19583311f8a0e0435c82c50596245438d824f0e6a0e5c2c087ef12ea1fcc068889d1296155439d406da192119c2f8898b0ba2010c86089830b1e00fc036801b008201ec478821b0cca428c376820d0b72215c449884d21b21b341ab832b06620c141d98915072a3a1286cc5d1008643044c1858f007e00f400c801b0082240c36285a10c8e237417882990d96137c12f870921af0c3c35e50d586d609dc18c817f1175428e23385f12146262a869c72504aa0e541b250d1876e00fc01e804107720ecc14f832b11ba07a448150cf913a4092864c4670be2262c2e880432182260c2c790c30ce6431446e864705d23f0c4d186e50cc2432448186c503d216844268853112621dc3f288570fa616e410590cd07960b141a38265062a0c0c48a50cd873a2454865c2530e6943261ab83a30795431e18a885310ee1f4a862c03d00820b8c12d8298a187430c03d806d08ce17c400d821b11e2262c020820d1d11430e23385f1131623c4851c6650ba2010c86089830b1e00fc02090c312061b341ab832b06620e241c082fb0dda083446e89150b72094439283952145430e23385f1131619942e880432182260c2c7803d008207a446e82f10532093c12f89150e4a0bfc376820d072a16e4851c82906c93fce3e187ea88cf119c0208c5108ce010c8608983191a16746564e87a14601aa6a3c67109561a62448c03d00821a6c319829888cf1b2c233474b83d23a0a337c66d0b91119e23389a30de219bc38c869b076a1cfa233c467129619c434c848b095625d43a586db0de61bd44c5895f0cc2154c399889111262104677c03f0086137c27085070a8615ca3a5c46712961c6422185410d7a05cc00c801b06ae0c3a233c4670aaa155c4ba895f0dea149438b446788ce1d2633982e90d35119e33388f108ce1ba417890c288cf010c860898300da006c03d88dd08ce262c379866d04321722233c647002e117c036807701a623c400d807b0b66086c3a4807d003a)) (q (ReplayFast.packedGroup 6 0x12d425f80f10911490e08892418e1e1c2435e523f862607aa91ec14f0e261c3491dc1332473044435e523787e248d63fb8770a467098c918c2170cf20b12917c103023d48b6185826706f91dee3f1877aa45716d410752298ca616aa913c14f047a0d823dac5b5041e0fdc3fb87b4a44b16941f3447d8b7a11f420452238eea487a910c24b02ba1c548f94693886e12fc347c6930d1e18ea90fc185023948760828179023901a638a84390c1e48742d840658f5e1dd40348065023a048400881e707c1487638a91ff0c96183a90dc6d70b61121e3fb87888903120424352198ae23db290bc3df0ffa1d9290ac6112427021429a52119dda11a46b0520f81fa12fa906c07f0a6922364468f6ea41710b420652098d621372903c4f11c1148160ad8534a4071a1c7ba52018112020425e51ff8e2a18428fec4190ea947ee1178039009204ec82751f9849610e438a8612a3ef14d436586f30d79133626686bca3eb11dc06951f3860e0d82089c1130d7947c6081811ca3df04748d7886ca3db076c10251eb847208628f4c5a70c25479e27b8132a3cb1c541b051e38a4a04ca8f0c7630239477e04c80ba8f4710242f684b88eb31d643d151dd811e0314059908f0ed1476e08d91af0259476637c873ea3af023c06351d5820e059c09687830f1d474e04880b123a3059c3c5875c8d573df45a086aa8d5b1c9435488370fd6226435546a98d521ab48e7d0071f260d928e6c09b239703dc05d51c98482081282ac04320a9471e4198704a38b1b6426f51c381b6036472251c1812603128dfc0e701ba34fa8decc8f18b616d465251bb8f561d4a443c427110d46e612e863aa36f20cc44b51b5850a080a8d9c25f06f546c607980bea35f1dd43c051ad83ca3e3a8d5c0eb017d46a6334873a965f123459751a78462413a8d2c6b906fd1d8e3b18778a343413c8d051a3a15a145a8d0c8310a2d44068808376903f207c05a4af79606123457b51478a0e451a8cfc1e507b616c28cec6d90d79466e33b86fb080a171a8ccc4390c25465e0f486c50b41457e1c19152a08f0e841c2915f208e1caa8cac6df10f5464e369838b0e55464612d82c8a31f07a418a51438de2450a199c1ff06653f8618291011fc146361b886bc888b111431d515d8e821d0c35c915ca3171bec35e51898dae3e7a89ec6c92279461e2e890c2a30b1bc43a05183812e00ca8c0c3a107021d0c3198fe0a2ff1bcc8bb516d873a45b28bec6f522ed45ee37486e3177945e637891778d9a0d5c38d517583fe16aa8b9d017218545c6134837aa2df17442e444c5898a1d1a8b6c265229d45ae82881baa2d31d543b55167841a3b3a7cdc6cd1f35459631c829aa2c70c0c1b35161847a087a823c6270c5a411a8afc6b10d6a1cfc8aec63306ed456e03f84bea2b30c141974291852218ea8abc1ff22ab194c2d8515384be0dda8a8c1f5052d44f6379913ca29f0e047f0514d9eee18ac7fb514b8dee19d439e514986ae1c628a3c5d10e2d45162e883e90b8d44f62f785c70b9a189c33c9023227a08628a1c5290e2d450633c85c6a27f076c100513d83ae16aa89dc3d5080d44e633a86f7085610e42e35137847e086289ac1df043144ce086831d024d44c61ef87fd00d544be215842d0e2d44b643e912b8e0644a641f88808b5318042d45127895a162a892c02f0811448e0ae8534a243092c306511f8d821754382511d8496184288dc2c90596098c10e47cb8f961d4a88cc155024d445e0868126a22b3a0473c87011cb9444e3a987cb05b9222e4458f74a22300543b4510f8daa3e7a886c54b0e51442e378873c85cf0b9c172808aa1e31744283871e874b0e9433ec67d0e8542fe37c8fc08c17123430550b58cf640f2845c5490a7141b60da83caa0bb09041044ff98d8e1c627f2c2490c193f2e17782eb01153e363a987cb05bd3dee28587029d0709541b6489384921842447c6f1110912063188480911b3b4c2da8f5291173c343808f6c910f0f5420548858cf61cf23e6c6c50f99219e21e886690ff164c87844f38b2213ca2d4c5930b5121f6375905c90170e5c405460b8cc6182a43bc5911ef521d63928f8c90db01247f2486b8b2242d2434c64f217d218e3278e8290c3091c8454857807241b2428c3951ff121263918848909f05547e543698e4a0da22cfc58f0b3d046e01b811a8b6f16442db41ed807207b20f7c03903dd07ae01c81ea87bf00ec1ef43e180760f8205ac035016902c601a80b0816700d4059412d809204b208fc037023d030e02380c2818f011c06340c5808e0312064c0470191083e025820e824300dc090411d806e04721f9c04d07e50fd602683f487e301341f843f7809a0fda39bc7230e6d16e62c885b88f2b223c3ca480d911e2032425c88f109d20fe44988568ff721b43fd47a990da1ea23b1c86d0ec520f643688628f9321b43e4476d90da1db2411c86d104520164368804900721fc43047f990fe1fe23d8c87f0f611e0e43f87828eef21fc3bb47f390fe200a3edc7f30fb51f563f987d48f7b1fcc3de4811909620423cbc84b0f2d20de43b8868906b21dc43a4833910e22123e8c8870fa11fc64438850887f1fc421f48278fe220fa412c7f110691ff63f887fc90131fc441948078fe220923fbc7f1100d1f2e41e87ca8f6720f43d947ab907a1eaa00ac88d0029) (ReplayFast.packedGroup 6 0x3f0a3bec65b0dba401a3abc6d722e917a6216904880af012402b8d3489af1d5c28944cd8c4e18b4164405d900a20c202bcbf1009a012c6bd8d570efa170c2e284cd00ae1c5c38c84f72479015e5f8804b1aae01346bd877d0b8a133491c8057101635fa02bc4d70b36015c0258d57244e35945f8804d1af61df42e284cd2472170c6c285b300ba016c38085e9107a20c494e92870265135e02b804b1aae489c6b28bf1009a35ec3be85c5099a48e42e18d851fd2353426b8d7f0e0224049418313024e34b247dc1df061d135e0258d5717e201346bd877d0b8a133491c880a899b01346bd804b1aae1df42e18d850b8a015c5f886b50d961b549138fe91aca353426b8d7f099a13446bb88fb1a5923be7f49281113f194c7cf477d8096355c0268d7b17e21df410e802d03be227c9498fd30265227e0268d7b0096355c3be821d005a202c6bf8fc71a9a015c36586d5244e359426b8d85085a183a26bc6d50d9626043808d771202135c1898d2c901705448f3477d8096355c7e38d4d009a35ec04480850efa35fc27b840b005e04ca3bec04b1aae08f46b2823f1b0a021402b85070e021c7c48083131a5a0166084812680af012c6ab804d1af604a45f886d90efa016427b92931afe0bec0ef830500ae0874110823f047a42fc6c28d650e02244c4cf89890dd20e5c1a2909b2049015e5f8804d1af61b6402c9293060a012c6ab84f71afe360c3be85c3080a452c6c28057047a08546b28701122625144cf88ef04aa1554333880b12de20b60b0901880af01346bd80590db220b427b80571a8a4a5c6b281c9113d20b60258d5717e201346bd86d900b24a4c0ef84f7010a053410e80571a8901660258d57009a35ec02c91c5029e05447e98d651afe170c3808d8480b30c440048059238a04949438d2d105a1dd408f51c5a38a1b640258d57009a35ec5f89298a50f016402e814d02a235146bf92870a351df68e286d90622012c6ab804d1af6002402c8bf10dfe4a6c696811f0efa202494e8fdb2532053c0a8871ea53b01346bd805900ba138c27b85171afd4a6e084814b02664a2636c9293063a43928e2d289009a35ec215842723894a2604386d9009a35ec5f881092536359418e9288a53701346bd842b0112021c04186d9113d412611f904893031c042ce89808ff71fec41848fb8626167447d5299826600bc91c85c508154a5e1de8d6aa52b110c242489f8096355c0268d7b17e2227c10e802d03be4a269498132913f35fc0258d57009a35ec0288bf10b8617149448d8524721c04099889f07fe022a949c4fb0d79015e0268d7b17e213ec35e84e31afe4a1c0258d570b864a246c280570e023594913831b1ad5015e02b805900ba1464948c82f251f1e740e14fd3810e02147e9528d847a0872945c109029604ca944c5c30b8a1c5a943c5671b054a1603f84b6a507052c0a78d2d06263592940c1d7040149fe07a8fc89d6b0aac75a527d840a3fa412285c886ef0c2c1338376a4f7054c09352798b9e44dc2e352778b6209147cf4a8d89321254546527582ae3f5a43cc6c110f149be378926ea4e703ec07e83c8a4e31a54348863aa4c3014402781b2a25b05cc886d01d134d0e861d09030a0e31a841e0871ea08f3ef404586070e3d40b60b9853a9fef1ba480343198632272a104c24304112726290917c938f0e1439749c58b2a1bec8ce49bf8eda1e42397c64d0e5d1a8e83c86a18d46189c350487d8b2221f218cc319138e26f63268ff68e5b1be43a04319863240b437789be86330c644e0902d137e1cb44e68683138a272444789bd092a154482349c5a4e20c644e0902d137e142c39689cd24c242844e286f7074241c2850c65d0b22176c89643198632272a816c72d205a2732823c4b51ec940762a0844920393efe3aa90a0938710f423549bb8c5614e2396c72d203627024d3d02b02e618e41bf47d58bc21c0a396c6e924e6196c3998899113620d43a689cb0faa272436383850e5a1cac7df85430c7a270c4dd84990ae61a2428385d10ba61c5c37989c48fab272c1c2872f208e273432d831913824984316863d0caa19444dd89a7138612642f0885f0d1244343ea472f8a9a1cba939c55524e33e144de526f87421cfa936cffd113a401a893c84b0b4144361c9914e86331b4418c4855a00e187c1b247f18e0a1c9e419887286330c644e3864d22190c6618c854b0e590c664dd864106322724930910d0c5619543288727134e270c2f083851372094c1c589b705fe07a42d0884d16820dac0b0853e8fab26dc43981e90fe216822a7c1cb224d0c662a785291fea18f432a8651134e270c92f89b703d213644e1926107b6168c26e8855022e1f5417e8318a4d710cc1f352698bde1c72933c3ef2022155c44c846708d5499632585fb0b560c9c38f5261a4c2272a931c48d096a3d8a930cff70ca2270c36289b70d7e153492fc38b0e59497632d864124b71264344525984a60d9292bc253134d217e32d86dd0bc2217c8035255852e0a7417780baa4a7111c1f352518c7214e2926d24d1131493e0ff8653052d471e8e3889690f317842cf484b9096220a3dec7bd10f1493641a868aa017402c399524b82e60de28bac65322e949262a18f9490bf402c34444bb89762e3a3edd0c3041a217c3ed8344a26b17e489a85cea48f181c036808aa48b))) (q (q (ReplayFast.packedGroup 6 0x4f496952c381de4b0a651c64f1945487e09f921ea3bb035c8ee52f1827a48ba915c22b245548fe117923ea3ff092c8ff511f8dbe447a28ac1510a29489621b92248b7b10b42de52eb82b64bc28f4c24523d1479612591e4a5bf10cc96f52b5847e4c7294dc58125d53f4e3148fd290f318fc43c51d782f64ad223ec42d08f921f6331887ca387035c8eb51b5848246d28dfc0dd238526e607491be90ef1b9443b486d826e21b2435c6e510d521463928850909f00fc42747c581b60b7494d87c486330c644dc40a181de028202bc04700ad4aa607592a8a2af1b5c8ab513b884e44ea87ec42921f93fbe0eb8fee9fd7109c7f54e6d808239b29c4c67f01a20b32936c39724da1cd29a7c309269d4e1e3789040a70b185430c91cea7070d2c1a0538196320e5455a507b848e41ea9bfc6790b951fee09e83d109da0f843fd85168a2b13e409945118a22019c28a537d81ee02fa9bdc6d50b5d017602e8512a6f3012409e8754a31308048c48202a6ef08ac2ce81d503d94dd636485aaa20b03bc06980a12209031e00780c6a6e718ac2425371846e4dbe0a48754a6db193c34e536b81ea4ce29b4c0d7011e11942b492dd1f0e127a9b3c6330c7212229b2c697241d4d8e1898120a6c303dc8ef535f88a647729aec3a305854d6e3138633052d4d6616f93578f921e7a9aac6f50a093eee07880d2814f09247dd40a5814e029431d535381fa092434b82f8a6a303ec25f45bd8b7a11d4204534f860e00ca8f5c1d723d54d3607884b6a10f053484347d786060d143eb8364a63f4c7c1ef534b887a11529a4c6f509f94d1e2cb85950d6e13f49a2c42908114a3e06c928ea687090c1de8294a41b19347fa42cb81064832161c2cb0c660b0a9a0c25b05c2133414d533f913a1ce299ec8951f22458a99dc1f703c54ce604c8fc88153098405453379f322e8299ac1670f161dca97cc41b07a2118497c51f1826e47c2999c9c5024d146682788310a314cc632585aaa65f11440c5808f01ae02ca985c3d126154cb62b08558a65700ec20d904e8ebf1d7c05953298856022a96cc09325b12e1e5c384baa64f03dc94b5325885211dc20350a7823a429c28b53118d0612d214fc09126210a5614a862d053d4c8e24383f4a643170410e531f8ff6144a8f2c15d23c94c762e1821ca63705fc98753198402227c102531781e602ea98acfe703754c4e0798fc8a623038c22780b2a61f024405952c7827e4b1a986c44d25a94c2e20a83f0a15304e4854812ca613092c0455307811e035c06253058bf64c0e325869aa60310ac20352ff8f360712963c103258d4bf60878132a5f7025c07580baa5f313c41f852f7848a3f4297ac1091015207624f8821103a1fe43b383df001e0312979c67b0e854bc621a85810a6947f602691fc83b7076c18752ef802e007c045477b8ef6048290bc011001a114c90b80b2a5db114c05952eb886a03ec25b52e9801a02ca973c6f50de6102a972c04d07a244c2971c6770b91487609f921ca5c30c947ea409b8136027431d4009806e07143cd879d0eea1d54004811ca5bf169c1f352dd88ca031296dc2ab01854a0611c9280a5b3118c06252d7854a030a95dc037257541261e885b507e5207e32790488943106c06e844f011e207c250447988e611e431d52d588260f441f883df0f5e20026a3c64b1a8d4b4e276812ca5a30414189811aa59f021404385c30c212d9621685c316c947a621991e8a12706f48498512a34f00e409e8049084a469a966c143023a429c28952cb8056034a964c5210d96137a4cfc137020606048f74005900a413c00283f0856703944cf40a181420acc06952c7830e4b160de8fe702393eee07e8fbaa5870adc10d802901a54b0601d841d209d3e8e04980c2995319543598fa2994b32942b38ca8a57f027c80a52bd97f231ca56ec0d917d52b6e2e98b4295b3164c2ca8ad915ba176c56d52bba09e1de408e52b9808200f414e52b7a09e1c043f08350a56b037c04880b0a393164c2cc91c895d303a406d8bea95c72ba45714bf997f20c4c62152b381e2025c05d52b1807600e462352af97f205e460c4bd981be039c5ec52ad803e01bc05d52ab864e244a954c09701a54a9e3c2812ca54b1a5c89052a3906e1fac1b5485f8c7e217a950c12d215a144a94fc5db0bc22852574c5d315d14a7606b904ea53305ec94c40598296016294dc76701854a6606f809101621d7e3af81bc9227164c2cc8912970f17542ed8b86a52f009c05d4c2d8b3a30b2943c13902594a0e0268049181948f60728f8ca3cf02ec0138126a38b1adc2805175994e1c0463b512f9f2621d2867c0cd0909426e2ca8599043942262c98599048a0812824c2f30d3d3f4e03b808101ee03f443f4fc3994e327c2b88c3a9a9b10bc1f34ca385da092c34d4a1f867a300a480c03f1201286650c8a230ba6287a649c42f182530767c8836697f70e64867887497b7324c61a8bdb030a05ec5fd92751839324e6498bcb02fa061c5e492751789324e0c481830316305c93a8bf4982703dc25f499f8eaa4a3a3e5c7cb05b5262607b84b693031adc3598437211125be35b86b3225d25160b8816d202920f635b862f0c6a1654028804f00aa25a4282848912aa20f449b491384860812180cc93194613b4609411982320c0418b49018216026480a483d8aae) (ReplayFast.packedGroup 6 0x2d9c566894b129e4d3c594853b1ec2085c4fd91ad03c5351e2f68d46a95f14740e68586a95b1404a55c6fb1fd552a61d182c4a94f3fac26f54a5a74612cc05d54978d86525aa51c5db10f952862a6853aa93f05ec2bb47b38f661eac107911f03d952760bf8fb6a9370e8ca2654998932217a9fac0af27e9525e37183970606186c31088330fb21f441a59363062e1c1c1a18103026e109427392a0a92b058429d4f8b8aaa3e2aa49c4050a0952463be90070cce2daaa47c64f0e9152362aa84950ae5522e3268748a903094ca4054898cce155c39d547984a651e486554778cd251daa43c3a3035952160d18504a907096c16354818cb649b2a3fc62b0c621a6aa3ec6fb0cf21722a3dc08100fe0d82a3cc74f04e90a1e37d83ff09f909e613c82870c7551de3338a9ea8eb19b42e545c78be61bec33683ff0b8d4dc61749370a8e706ac0d683a3255151c6170945304b60f0c31382c5068e518aa37c6fb0a01100e37d918b080613f2a36c25105aa09d29d6c255015e0b541b2874f2759462e2ca918aa8d719b437d85ed0b8d51a63cc81bea8cf193c34d542f8cda50baa32c2c728c7082c1a054618fa20c52a2fc07f05f1517620083d8a8b70e6c357545985c2493aa2bc34b2039515632a9192a86350c43be4403860e407c2018f60a8a70b849d9545184a649b2a27c20d0fd21f641a0544d81a251328a2c43d0d12451423541c18102032c88d41bf837e01840e0544d8cfe466c202936709020b2421b82e9241d512e4288829218551263a482c3047e446aa23c14f026550be325942ea88b10dc25b538384164e0aa21c25510c951067e382c4a49f096c92753b18ce64ec2a1fc23f043d4f8610693e0a87b176c2db543b8dba4112a1cc6470c4950de2ca8609195950d604c9316a39f0e643348255239d40d6068867f206a18e4164484d96822132a19c6310a7150c644a8f9124b150be2f6869a90cb19ac21e8864a85b0bc41e4542b85d20b0aa14c0d10361509e319829aa84b192c7cf54238c9e0a62a10d2a9035d4e769cd939d0a71502e327829a86d709541b54b858bc22e1236bc6d728160cc2a0fc63f106d4b0e11d92c2a83b08ec17c4acb966e2d742478b98958f2b2c563541b84b64422a0cc5390c6240f2a0bcf231e521c0477e54158c72111c22492b90065504e36785aa95972b442478acaa8231be435e431f863e1af23dbcf7d0f6d4fce9f98540a81f101437d867724f150362f6919aa81707f40fc821aa813034416153b185c64ec2a03c20d0b75186e391861a8d5f19a480346218fd2188230dc61b0d5e21ec7fe8621912e215230dc6210c354e560d881ad013e034a81bc673206d02d604780d7016905de339939482eb05dc0ba9014a80b39ec6e881851a3d269e1d589a6a8070dcc31d54018bda1a729ffd3bd24f14ff67d6934aa7f719442d853f9808601042d853f783ae0a628cac59123294fd62458458a7e7407c9f8c6350d7914662128518a03f0c1c80f53efa69e1af28f1c525217114ce29991e2a7db1b249d553eb88461d529f4c67f09094f9e37985c6a7cb014c02a85cea7c718e414c53e18cb2176c36f85b8a7bf05840c853dd8df213f29edd09503791d7e04880df02f61d7a9ecc10502351e8641387a0a1af00bc01890d6a7af123c9a553d5888640d29e9c65d27a1442633f91088f7b1ef434653d1891e1a229e7c23d05854ece12d93b327623fbc14b516f8f8620d4156868b041645ba9ccc30727314f3633a86f70b914e6612e9398a797010401e82949c43190431f8b3e86671b5c199466f8df619ba6d5d1ab035d09d6057864904e933de6d58e2102fe33da6ddcdbb1a12061472f51298316397a81dc65d20754076106912886fb3c5480e837ca7932eec5d385d517614f1e2f08bb4a78b026c05d53c381ea02fa9e0c5ef277f1bcc2e453bd80aa100c01953bb8c6215029dcc0f726714ede2e98bb8907f20fc43753b58bb62e929d9c29b25f60b0a9d8c29b25f646429d7c051009e06c293bd2770c223e7a894c6df0cb2176c2dc91290e094eb63218274a047408c2d58f890b614eae2d89277040140d633f9034a75309941d4837ea74f026405e53a590ca21ba9d1c2f12743193c34f515184ba45429cfc5d10d15407e184901f0a814e762248032a737111c29c539983ea078a8e3c5e1238e1df23e0c20d0f824e2a951c7252545493632d863f0efa1784926473f8de21cfa9cbc5d5218536966d28e84a72b096c327863aa72710b420353918c4e1ac439f47f18fe21a2a92ac02904ba49529c7c0af19cd4e362f091b787364d8c8db877ca13f12c484f538b8ba6430a9b8c1cd07460f2292cc2ff24b109ce17f825306ca1fac3f487bb0fa21b140f48273062a0b3c1a383c4a6c70d2c3718704801304fc00452478c0a491a8fbc59523ed4c7e20e931ea44704fc91152c5827e4b12853c143214d4b9620992e4800b013400247b588321ed289ac6b92269428637590a08f4710a43d148678c82219a936c6e924d91fee20b87faa6bf10949b852d781ae4d7a854c1072151499e2b192c6a4cb024c96b46cd8d9a499290ac66724cd01a612580688fb710e490a46a98dda1f6a30dc61b0d5121fe314887e9fef196c7fb534382824d8a843c051210d4c761239342a5a3050496852d981ba4b6296ec0dd25b9412620f9048a5a7)) (q (ReplayFast.packedGroup 6 0x40349d8865b24b5139e3cb81912976217c327900d297606443cb81192766178424c93d108be139a9e8c55d096a3c829d9d4bb032204649d8d383237715745b584b5091a3c82806cb3f124e0f4c5a4487994424fd44fd479790f225cc3cb8899106a203c0c894bb02321b8c36a89c303fe455c1ed91bb201a4a8650e919f82c23e0a806c65313962a4c2a2919f201a2ad28ddc80f072e0c0c8e791baa38f12545a44faf8aaa3eba8ddc9cb15262a7c2a2848d270a4d2a4e1c303239e29f24b9c19129760e5c371877d200e41bca2d8ab528ee43842a985ed23362a8a3cbc6c3069606441cb86e30606225c3ec883306824d8c115879690f3194c42fc1190fa30e8ca2947b3891a270a222c66d28010c569ab81ba832719c42224191872e1b8c18181910efa225c3ec8833062a0d2c361943126c60d0c0c98340862b0c541cb81910efa22547c894bb0f66432c52e47b3a976064418a811915aa1f4450e87b315521b04a2c8b8a8fa31a0c0b08b371f062d7425a848f1e411ecea5d831515aa25cc18186e3072e06443be88970fb20d1444a8f911066226485d8119143a0db4554861928b22e2c92691c70bc2217c43c87d50b420d3c1a680e9083a46ec42b461b827a4a821a2c04b00920d12273d38316c50c5e32093d0862b4ec40c841938bce225c41987070fa2473c18a861b062e1ecc2738192a7630e5c3be9371912a3e444169162a49f1374270852707cd351e1d1825b0c9e4ec20c8d4bb0322351c5cc48378b1e191441b4d47a9761b8c1cb8fb3292222547c890cb14e6225c08c8d470fb20e5c18181cd074651c26a3c6e30606473c55a41918dc60e5ca5d81911a8e29743279371112e1f44178811906064ecc5c5941b1552096c927829715aa07941a586c30629506e18191cea7671b8ca5d81911a8e297408c83970c9e4dc42c7889905e22cdc322941b15520e8c9d9541b943a20dc0b0843d1f062d729b8d007204a516c3338b931552506c5ae4d47a6e21b8c1cb94bb1a8e22547c894bb0232525a9b8d371113252ec2a4942f14960464a26542f8a920464a17944da89a14e2a31c3e709c150be2a494bb0232299c2c78645297a518a6a3c64b200e40943338d4705d250ba0c8d4bb0dc606449b888951f221524a4e5371a97604641cb86e3200e4dc47d99476a85f50bc2558b669a8f51dc6a390e0a8371654a0d54bd906e10ec29c54798c9e12aa41bc7250cd2095441b54618d820c0c1a581e924b251843f4540f8d864d8a0fac1f524a946e62a99478a33f196c32084990d1217447cf83db08aa188c9364797912a3e44865889710661f643e883970dc60c0c1a586c3297e0c5c1a08343239e1e5c18a445b84a6432c32480af24da1fac30e880f0f76116c8cf8f8ea26346e4a07449d8c8a151412990cb015e52f493687eb1ffa1874407889d08b2159483743d3872e1df444c90bb112e1b8c18187250b1e1b0492691c710be21e443d80e9069e0d3424e83d32261530643c87d507b6141c26c47d58d821f52a5fc3970dc60c0c1a586c30e0e20cc31054bd8d821b8c12990cb015e49b43f587e90c3a203c3dd883308b63e3c2ce8702964b125424c8b24958b126456254bb8232415e2a69056a9734bec0d554b788621382a5acfe9285e3f1aa57c051025e427aa52c3db09c1527e36086450b4152761cb830304a652541b654978a9214ec29c8161289a2144a31d3711465513632782f10c7218c422494a505354736327900d85e20a549ad900ca35b096c14b500d852e47349d14fb7891a3eda3cbc50b0f66064e3c3886c823340343cb839706061b8c0c9862110661f643e891cf229a46b41c49383139629f41a586c326c60c5c08c831506860d04383822b026e142c3d9878702594e0e06883a305c219fc8c851ad8aba0e5c1818a3307463e0c0b083671ffa227483790250aa629bca268a548f6707543d9500d8f2e0e5c18186e30c421f648a6900d235a196c333947716d652bc1d19383296146b680683890f2e0e5c18186e3032618843ec87d1270a473c8a6926d200e093c44c8895101e3e448b18161235a518c1d18f36a8f3142c2b9546393962a7c53e8a930a8a0d2c361949d062d46b637185550a8252bc54f863106960e8c1709463058940363cb839706061b8c0c99385229a29443338555200e226444a889b101e3e443a69163149612344d98fb78a8a527c7db479786c645340c986e306060e5c9c2825324da1874330866721961fac40787ed0f2e3ff444e906f235a154c13691cf0aba3e542a183910cc240344e58a2127eb526c502500d8cc218749ef93f507464f54a26848b201a2d129fad0e1281e0c1c4e253df95462cc49fa93d4a35b09b42ae8b671296253c7cc8b2913f60e442a280af138a116480f856927bd064e8a686e3292e46b40c98ad492ef10943aa4193871229740c8ca112196094c936866716ba1fb43cb87eb0f76203c32d861d12ee25cc1818397270a473c7ca84430a86150459b816128f202bc7c781930322116422d822d027e039420d9112a35b3ecc8d654b385d20e8c86454af959a0e2452851ad8dc64534a4b8549235a0e5c18194aea963096c33982e3058952be2a494af239e52cc1c48a51146652c452a54b3a39e29f45668acf29630e8c2ab8f36a35b094c865926d0a721fac330866728ee18e422484470f76) (q (ReplayFast.packedGroup 6 0x296c1bc837b0d720c14319927d15a607a474f426982e652ec81c8fb912e225b41cf8379060a09a2a5fc123022909a6916837906f61ad435c830d0c5a18cc13493ab24f20f5401954bd8616099c1bf54bb870a2e72a4fc3e309c131160f48c449fff198c7ff524b860a492aa4ec39312e225b4896549b888e0f62a4cc09900651f1e1c9867d072a2a9a3d3c1ad013e06c2005c22d05b61f1c3d38755001607aaa4bd3bb0e89524e1c4832a9ef71b847bd5491885a1022a21c725288552260ec826aa8e30e041cf83c6a8cb3ba42ce8e90a8b715444fe54598cee10141e981a10911514e08c8b08a89f046458a544d8aa62c22a1dc67108fd50de08c8b04a863046458c542f8d6213f2543c397150d506e2a98f26a81b03f425c51678736459aa05c38106f1492e1cf83812495500632e865f15412eae2ed85d317554ff629493f58d961c6a9efd43b093229aa9e8c42b081543de178940aa0cf192c2fd930521ee16a434c90670e314c2621b9308a767110c337506ba0d63fd258ad14d16294ec62a986e720894db61d39184a6c71b74399534b85fa25ca82dc38d20b5499636a85aaa1eb1b5437a852121e93dde2218f76a4bf098c884525b82b6022c21584350901495e21b9120a3ff3df481451db883e03848ddc147046a45aa8dcc5210a013e9e06884431ec210047d351ad847607741588218a33f023c061519785124daa363c6c70e51450e2a4853b0b0a44c60a98fd6a25313d42404cdd99ba062c6cd511f80fe049a870c61b0006135a869cfe70241431e2c99436a0770614894500d81b64992222c64b08893fee37394889a8f191c8cb4d07887247fa5d4c6cb22852ab6326919293873f44045804f09011df61a9877c93770b848d649738c8e465c0f490c69097191c2ea91971096447a495c5d51751249e9ca80ef0361236e24e882927c121ee181944f093921e62a589bb0e5214e435886310e79217e12a8ffb0939215e099802701a51f461d390308f2f10d425b479584aa495a3bec2450655185604386148da71b4c92f46518ca24fe2393c5ed0b591c169d380bd08921502337c0d11f4d187e21e93fc8c3b12349a546198bc21f5439385e28c2b01fc25c45e38cba125434445a18cb21a222cfc8730d11139e04991d489871be4260c3a70e81127618190d28937040c8ed445b84aa0d921eec64120750f4e37d949286db1744245936c869f097410c434d87aa0f9a1a2c6d5113d06462e8948e82330db40c894bb0dc604641a2945b12e6272c5198aad093a2a4a1a2d4bb06da046444a8f9106061b8c86591cf1465063624c86410d1904661b681910aba52ec1cb86e3031a401c83790250cce154c08c8879068a12745a28b2929362cc21a2ca6f14a2526c52a4119a9760db41cb818d0efa409437190070cce06448378553068a15741a6861d0c2a04642ae887921961fac40782a1072e0d3c2218f950a82150c9d383a327be341ca4d80af16890d3e5948b630a8a192c36a845a869b40943be94911762526c5bf434594ce29cc5378a51281a29520c6c7250606225c1ee858f0dc61b0443d83970fb20d1444d874d112a1e547c88833113242ec1b6819129760f4c30f87970c32096412b825311b626cc52584e71a8e151451c8a510db2126c38287030b42167c1a7834d0a0e143c42b83db09be1e9408b8f830ea205840dc80ad0319126e46d86c10dc617442ea85e50bc629bc8cd8a550aa6142c26184c10ae61c1c00a849b069e1d42273c6c10dc60d2c9b183410e0e447c2e8820b0a1629bc3378a5487bb0f74273836d032252ec1cb83030f2e093c30c82531366299c5258d470b26192c8848a5089cf52ec1b688951f22187c32d8191113220d43cb861904a6139a1eec7d106da0644a5d879704a60f744d9854514951f46a5d836d112a3e4430f85db0ba2226c3a68191072e0c0c3cb861904a626cc5258a6f0a8a12646a38a51233646e452a4797912a3e4439a461fa19629ca273d25b1495131632d868887bb0ba433985d111361d3444b87d91132119c1b6819129760e5c3718303049e187c1298a671496164c32591090d3a2944245855521de15cc060870128c90db6273819129760e5c371836d0efa401c837945b0cae51dc8708553156a110c2ca8aa30c9e44c21b6c1190fa20bc49e5864f06061b8c1cb88970fb20d1444a8f911066226442e90bb09ce1e5c0c894bb0e4a217c2c786c110f6249c9b187050e06270c1a7834d0a0e143c28586d9201a0db4549892b16624e5c2018b4486db1b04a4f864503ca00e42cf8297052a0f74127826106da02ec0b180d50989403618191cf1395249e18186e32976139c49391cf1525249e49386e3297606443cb84e710be174418187d10c9e0bc444a8f9102320e5c80684430ce24db4257854102c2477c1b6824f0535403618183970c8a351c8e78a9e9a8f155444c880f11361d3444a8f911f6e0d9a493c6e329761e5c273885f1132272c4f88a1d106e058421d854090bf0c0c8e78aac8fa31f44a5d819106061b8c1cb88970fb20d14273811907a62ad45a48a1d02c23e0c8dd47d1a9760644273879702322cfc5d38aad093228748cf93d087a70644a5d83972932249c1e944e7a97604641cb86e309ce351c9c1949089cf0c0c3718397112e1f641a28899106a1e5c0c894bb0232139c3e8863d0c9e) (ReplayFast.packedGroup 6 0x12cc1258fdd0e411cae14b862f0c5241fc34f84b30b2a1664125821d0c6e1acc87c82c506be0ebc62b42979fa60e4c2c9872b171a2e5483f85d10c6e18a41ab83b5075e0e748448ad716220a5c4268a5e9fa718bc5ca86370b2a1664125821d058a1cac2c98b8d20fe17441a3835705c2531a61ec5930b2a30f2395c72b172930f621b92a48e5741fc38a85950b32092c10e862f0c6e164c31486b306be30f41da83af076e43e4163872b1f8603c421b9247224130f62ca85990496087431786370b260b1497782e924ad2e5683f87150b2a1664125821d0b2650e41ab835f21122e549778437224230f47e994e119153f4e2c98aaf11ea3f4c62854e18b26165421b91210d2e53161518c6e98af1cac9234c3d8b2a1664125821d18b92e5635d85930b2a2e545c68aab15ae083462b8c3d072a07a4588915f14bd50e683f85d1068e18dc2c9862906ae0ed41d79089052e50e4a628b8d298f2b5c52f82fd0d8a25caa62d07f06ae42241db835f0e2a16542cc824b043a164c7e18c5d18a210dc1069121155e23d47e954398b2616545d28ae7298a29c2857c24b0d6e164c2ca86b3224242bca7152efa0fe1c547e192b1877a321a7e9ca7f11ee07a48238fd3146941fe2ca85930c12092ca1c860f29ca10e421684110d0653842cc821d0c5e18a49d1869f12da0f047e192b11852320c6408c4318aa31f40a380e700960894035907f100e118c2528be7235631ea426cd47109a49625fac0f525de3f225f9cbf5030a05ec5f94a778b26165453b8a689897164c2cc94c6988f312c5e6844f188d5396317862907761a7a4c3c62f0c52261aa70c5930b2a092ca7054e38c5e18a434f4c7b97a631ec2278c80a9c310cc30754df84060c8c14d50a3847e086a5fad0a317e9310662f8c4104e22f42a6ec22f046630faa6dc7ff07e1536635b86b30e35535e1c483cca9ab16542cb84f7081529de53b85d514e1534e28384de985b30b461053b7a76e2ebaa68c5930b2a2b7c2e98ae6a99f314463b8313180153362c985952923020c040860ca76b16542cb9490975b16545d685e10ba62eda5d6c5930b2a4ed45d654cb8d0e31baa64c5930b320a0ca63c241040553160f48c50a43f003490f52bf8e3610e47f2512b821e4afa2dcc6df0d82175489585b8a9871adc2c985950d66182411f871b293b10e43065497886a12f2a1cc43724f92bbe5778adf0baa2b9aa17c62d0c661a6a7f0c6d91fc1504e06f813f030a06eaa05d40b1c2e060c671540b82fa062466c5373a6e6368c0c48ccca6e7061c9b9507d886a41f29b9c18b19c512867b18f731de63ab47a38d1f1b023dc4232868704e212829b1ce7b1ec615a47b853299dde3aa41388d1aa5ef189c9b952638ca617bc9ba52558a421c5a928c60b10b621f28ecc6050c0e022a8bdcd7d228711a47a74ff39eca3d5c2318d829fbf453448b4fa58df226527c7c43d2429307668d8e3302fe37325dec66726c52eee33a86f727c92e7e215843508fd2e769cd8f610a752e5e2f893e69637010497b4b078856202c27b802f080d2c0e32981f724a9265602880550a0925064a0893f006525ae80c854921161474928862b0c6a2c6c26e84db0daa2c1a260cb03098225ac1cf899492d72c0c0b98b970a7649848968f83127e15542a4896a972f0e7c581cb0316312e468618b1497130b8414c4b1b8a3a01647eb914309fe01fc2384b078a3a14ec9298087084e3f5ca1784dc960741ac2608b1b161615547bb8b0289830e9c26049a7a782194c2f791eb26e913064cb84c10df22e2458389970aa22c2c43c8b18932f05cc4d386b9292d265658d8997132a44b25c4c7430c6219ec2a0817316052da627484ed1c192d1e05d80bf0c9e026a238c4291fbe12e4238863a962f01549944a5b860a502a511cbbb14b6288c5a385450a9a2c5a59ac23324792c5e5a38a5b0aba3e549318b68961b157422f8551091a12d47ad4ad38a8218c48ec4aa7912a3e448654a5b94b609a21f9cfeb09fd031e03587550fee1dac06383f2855b19941564a5b8a9214ec0b98b1714b62ef48bd908b02c20c0c1cb844316d2199c8038c1d1129296e43c8bba8f7b190432f82d50f7a09d2507c82927151f1e4088ff284d309a45868a0f14b61f1c5cf4a5b84d22c341cb8a0f973a283c1c68fa5172e1cbc5ce4a0f9f4a2e5c5ce8a0f155a2b4a507ca0f04d22c3452d8253173a3e945cb864d166a2a9c5cf92590fd63ff43dd889d1f1e40940f281e917222e242f694129f4b2e74a4e8aa7173e196c134945116192a9e1d28aa728722e5c5078269161a3e9452d8b3506064eb27d2cfa5173952ee214840aa93b3e9452d5439937a2e72a0fc2cf05853ffe3758ffea7df1b6431a844927dd4fc69f88540a7e71b6437c93f2a7571b9439d53938dda21ea91cd2591f263fea202c5950df6101433b83d30d7a173c91c88fa88bb163ca0f445788ba185c22b527d8b2a164c307522d872e3fda3f6c89b0fda0c0c42ac6e910a93fce2c7872504a650e274fc6f7208118962c78645087a18921ebc5cf0b920f5c9c9420187c61b5410093ab26f618ac3258611085a0f62156c395093a08347f982ac84d309a41cf8173297640e45538b91041a48b4110949d1d8909a61cf826892e31b648f58219047a0cb24b6c245040509a61348b8902e652ec916949d1f72))))) (q (q (q (ReplayFast.packedGroup 6 0x2fda596c8b700ba2f8406b8b2d21022fc2596c3c118e610d435b86b30e3225ee2829204916f1d1461d405d97c2038406b80e30e8a11fc2ca805d116e25ec2c08ae70af6300c5f18c25185e30d461b8c73156e13c42298a5f165922de64f86b70b022f8c840850480bb1adc2808be101c2035c3a2847f07b61acc45b8bc5179201745e38c02979311fc2ca8c3317da319c2bf8c73156e0c0465091bd08a62cb202ec55d01c2035c3a2806100c611fc5e48be3184a30bc6398ab707a213b452f805d07e92f2623f83db0d662f1e2bf84d8978b2f844bdc0d701c61d14618897b17d52f0e23f83db0d6613624bdc635219922de2ae8be101ae038c031847f07b61acc5738c0f17d6325c64c872b183624ac26f472b89d61caa3a2c06308fe037c06c9021116e2f645e18c73156e2f7c5e7908117ae0f442da8745178e25ec5e48107178a0fd42439286978b42045eb84f117b925ee23f908117ae0f444958bc517ba13c4991886c8e8b037c45b902117b231cc5ef80d917862adc5e7908117ae16d44bd804f22561d124bdc47f0b261654020897b0b3a2f323a2c0df116e408406c8bc3156e2f3c5ec8c7317be42045eb85b50d6e18bc31b86bb0b2a069c5ea837f162a1d1464448b7a042039c84488b7120a3202844c0d925662fc2840c47720ff16542cb934498e710dc639506387a20fc2810c0e518dd3fe6646921c987f088c11a8237046230fc62f4fe5a11e1dd490f80b29fa7037c3b1d21d0ec6314a797c1052589323e20c904e991b1dd43cd81be98eb04843ba92fe987f18dc2c986290b3230fca6f891298b31d448478c5382f64c3a608c179020a4aea571c421093e42042894ae1a6ae0b6a56ec4171f7d2b660a3813918212b5e026804b18b122de0738adc8693314c1a48c74909b165456c8ae3109a1784570472b820e186a23fcc8d15ae22dc3178c8d0d6e18d42c9859707ce109c27e847f192a327c6538cab08c21caa62bc5990b2e315a645c4771fd5315e027809700661aec0cd819702292b8e2ca8ae315b122de26384cf18ad229e4538119116d32261cb8296893704dc24d48a5a57a2292642c08f0f892b5e56b8c8c98fb13c48ea4c738b2616546394c79882e4dba639c6971fc9315e2c985970d660f9c21884dc989732b4a658c9e8e5713a42b2872a988b1adc35d86b327e11cae5a8872b16a90c061808c0d988a13a42758c0c988b323c2788c1095bf01440878ade987b18d429c4c0b937e059a5fcc42b29a92f9e35b805100aa140a5dbc04f23052ece1de94d8972b055c21a8534971b0d5c7eb4aef8ac6062409c81bc9257013c4954ae78b2a165ca5d4adf8b32165c01e9498956f08ec15b90209567024407080b0955f1e6c3ba934292db164c2cc896d07124222545c0e7037929fe35d86b329920cbc8e44a77851e46aa482c09701710c56072831505b50afe35b86b313220afa426c5d50ba6288a15fc9050e310a5e14b8c77057e0ce42ca859914ee0afc1c98297109a32b431786370b26165448282c505d2287c3044349867e302215fc2bf06920ec46454a1f8d6e164c2ca86b3257e1c624c3c5950b3208ec10e48f7943e309a1a4c3490746213447b492b807e16642cb809f021600ca47bc62f0c6e0b144828c88909b0a5c35b86290d6617443a4871912550d261a488f715790d2615f838b06920a5c63b434999160afc1c288f706920d2c1d18ca9052e1adc2c98aaf151628d455d884d0ba23fe2482c5950b3208fc10e434991ee0d2215fc8f7130e31e435b86bb0d660afc60581a327e1175e3cc81ba86930e8c53f42bf86920a5c63986bb0b2616542cc86b300920cf409d8c55043a088415f82b51f8e088c11f8be718c20cb464280db120a2b7ca6885d722250d262ca8599069231541d1822086930a5c63983490622164c2cc833d18162adc5598085029608145fc4ab786220a5c63985930b2a16642cb8109021e2fe48448205190a02242da8c7d1f061022559c1a3033a069c60c8c2917ce03647d187670f3206ec09392ae94e318bc31b94a8943f287c61149878b2a23dc55983a318f123de47b82a1130e08341cf8a70930f16542cc8a7691ef23dc2ca8599054208844c38c5c94e316542c98ba50c6e1aec2cc914f22be2b9c5388207188923de47b83030b2a116c3f5885d21862ee43148ca92326164c2ca8ba514e221345734a778442317247bc5950b320a841108c5d0d6e1acc14b85d10e3224ac314862f0d360bc453b8c4b0d320a8435d85930b2a23dc1068b95174a263c8ba9461086a2bbc83c81250661261e58a820d15150a5e6438297195a26445c683af07760a5c4c38ab7175b3174a628c8a956f164c2ca8ab3156e174c5574b95976e083455d4b8d8c5e18dc1dd83af0589297e52f8c2e92572eb42c98595144624ac5d94ad78b26165c6a64a5f984616d461c496592ca32b24c8c5950b324a324b2cc5d0b6a325247bc991041a23da241ccad191a16746284297a0fe164c2ca8483224210dc14b8c87077a3cba395c6291fe9120e83f87150c521acc3958c3d09060d7c17b94e518ad120e35b862f0c6a1654028804f00aa2644241850312a2418c4b2472ba0fe0a5c38a85950b32092c10e862909564ed43958a5f0b2a01444c888f7238a08344b28c5b180a13b462c4a5fa0fe164c2cb8605052e18bc1f386290d3e) (ReplayFast.packedGroup 6 0x45343978903118e07a4464cc351305231e8a688bb070a00f40208ced015e24a2431c2ff239d1cbe47c838504a21b9633488d124da24521c2c3850e5e00f4020886911b90e161c288dd0c9e1b9403689988dcb00f4020838f10c624521c7c6dd11f2473c17f838912050e161c6838f0c9a23e433488c7070a23241cc825505fe21d48e787eb0dba1b943e188d91b4a23521c7c8f90cd20e3c1c388c911fb095493648f984de301c47848d78cda2e5a393c64b0e4d234601f80410db20e047d047278082010c39348b585fa303a3f3c13303611f9636c91488e6f196c34546c78c9a1b1a1cec04100862fb2137cc0700f2010c137803f25921b2c3f28c2500ee010403d807d13064dec86085b10ba217bc4c986270c5a18f43298fc50cb62374a408915073a0b14167868b10de3df448c87368fcb1f943f3484b8de617c438b47e792ea3094021826f007e4b2442587e711361d3460388b4919705ec0bc8ccc916b09bc3658c25007e010c2708cef09be150c245850712523e2c9ea894a8fcf3094021826f007e4b2442587e70e6d212e2a9884a8fcf19e461286e904de010c01f92c9003a01f483788490e6641141c986670fce22d44c98b970be20ba43a484070d4211dc26648b584de00f402088cb122222d48b6838511fa07a49c78922919717c4a4547e7921a4e0c46487e711ad1f963f2826e8e6f309403c8077003a01ec03e8fc508161cdc9d989308e6f3094374873320c21cdc333893a8e6f3094374906f0e6e41841c9890f04ca4e22425cc0712bd09be465826f12fa1b54603898303d21b6442588bb015e01e401e804100f60d845ec8ce4919f0b247f882c284df246413748cb980e232c86288dc919709bc48e8c2511f21b74137895311ae23442f08fb30a922f344658bcf2022233a4a9c03d0082096c17082990c56422a492c5490a7d212e492826f1096247c48ec6d51233152461c484b84de309436e884b0a0e147448c88810faa248c9068928923324746128f7d20223ecc48c484b807e010c2a484da84df09bc603892884df301c13788f9109617542e8896712a62fcc612916d289d2fce36c8079007e010c03e919b17e5254e13788f91096178403c803d008201ec4c98903218a237445d836117b2254a4b3c26f11f2212c2f0897500ee01f425b8c6518c643144b34c6591f225d461286d91872150c01f804312961554a698bbc98c701e4020807b120623744a581e9091a0d845ec8e96909725d461288f90dba09bc2cd8c63179a212c62b8c071295318e03b807b00fa431430984bf18bb00f402188b79a463d2c2278f66909701e401f804300fa301c4258c5d0db2137c45b853498bb301c13788f90d8223744818bd92695212e13788f91096309408c916d1229212e4c588dd17b2212c4814bcd980e2f3446e4975980e25d25decf8b1f2e2ef25e6c899112e42ec41986c1007e010c6a387030a0e137c4bec6d90da2240a3f3c2e90fcd259e5e68992921b24fc86288ca91f3301c4cc465183d233b2137c26f12ce19444ba426f984a23e403b8041008601f448686510daa16c461a863d0ca612fc4948723007a010402188dd1326196c24c8d1b1d523d0464e8689089609bc9d2490d980e260a47ccc2500f201dc020804300f601f42e8937b123e259c4bf8c5d12fa12fc24c8119121a45b447c836106963c1a62ec04300824deca45898298af15545de4c39807e010c2704c358082010c616c6d51857192c2d84c25874a306e4d18c07807e010c3688c06981f163c84c47e58a921f925fac079007e010c03e86b117e9301e2a684e097ef17449bd4bf58df22fce29a84de97df1ac42704bcd871a2f325f6c6c922a92fae24c8eee97cb331c6ce817b1b212f8e0a28db297bf1be42804bd992060d2c4cc495383d224d60578ce49263254c49885531269254e2aa855712a52f562048504979f00fc021851d09b519463678650979b096c32a92b89793014c02786390c620b325e2c0ef28392dde0788b7695c32b840e1434d884e0d325dbc16b061a4ea25bbc42908ee12e2596c0f1085211dc965840895d300d4023929c94031a1c2119112930f42440dd497b89a21af247bc119145122de22194591f05213635890408e8b14740e680ad8a92161a02ec05d015a4d8462240ad916e0174056874512f600f462b4745815a22dc02e803d08fe0f6c31786bb0b2618a42cc86b309be056c62b88f7236a0efc19892bd0e8a4e8c17a869908722fd23a2c8f70b26165450f8609109a2fbc06e8c9a815b22dc02e874501aa4a5c0a986bb0b26166435980ad024e23dc8da83bf06591d1645b805d0e8a02b44bdc3c111ef2ba45f280dd18c91d1602e80d5252d02b601e85990b2e2eda02ecbe100ba02b407080d717ca1adc35d86b3069224ac9f8434988fe0f6c35984de815b2f1402e91c515ce2f8406b874508fe0f6c2c9859518e602b44c383c118062f8c6198c391846297c617833f09da30ac5bb8c2d034a4aac5f98a00815b1d144c388f7015a305419e8c5c815b261c1dc834880bb2f840718c9f00ba2f8407080d701aa10d445b815b165a2f940279081015a12f44bd8bc700f6005c84d8a7101a525ee35b897a978f18bc31491d90d3502b623f8b2d17c2038406b8be52102318c1e88c0700c6117c63584f107e24b544008453015a1dd463491f10996)) (q (ReplayFast.packedGroup 6 0x26a393c6f521791c8e04180810c211b96370865d07de176c362c5b710b611aa355d0192262137232ac6cb09b9186606f8c528c2700dc01a8cbe8c1b18fc370850b0c3117ee32e883508ce123c8a245d3887a197423545ad8dea1b2c92a439d9b7e0614686438581e247d2154c41d07bd09d609e812c84df12642478b0083b3195414a829b03b2081203ecd411c7e0a94721407b802e022c83d82490e3101de00b80fd014e41ec38c40438c9617ec9ba4041828613ac28990ad10d900fe00b8051216500f627b880b005e102a00ec17f25a1006e313863305390066414849c802f005c4688019180e24a413788f1122a095424e87eb0f76006c46e801d04ea22ea00ecc070032006c46e826f11e2245424e87eb10ba0e144d182d5132630d44c1801d0dee1bc44c59397133100766038385134609bc47880190036237416a90411325006e00d80168033005c00e8c070086455c00c82f1132500761678c07125209bc478801711ba234448a88bb04a209d43a7849c8033301c13788f1002e006416782d511ba006e1c493ca8033301c4c1868300f601f400c8613180e09bc478865f070a268c00b801b00f6234448a821904aa0e549e687c113150066341801704de01dc01f804100f6006417c83572925006660383851346260c341807b00fa0064306867522150066603807b04de006c10c88f1070a268c9e6898b0ba6083475c4017803a1b94137803d00320e74154801711c50e7602080430b5e4e442d640178032006c03d826f0dca00f4839821b0d56005a00cc6e5007a41cc00c801b008601ec03e860d0c220e7439f862727d91aae79c82ab1dad0aa6372803d20e60aa400e89210ba6247a00bc03d002e01dc13786c501a635bc00d807b04de1b9401e90730436005c03b86c501a61aac01f80411aaa352c69582a30626357c6b483bb1ac500f61d386e4803b1b1400e8019127e01dc03e84b90dca01ec8a5893b007a1c8c4a186110bb63172391c0190dca452c1ce801b00861bc49f686270e790e76020804300f601f41ce86530c2216b201ec6c5003a24ec00c893f00ee01f425c807b0c1a24e42e98c5c803b09bc00c803d11d6123c03b807d0d8a12e4372801d2296102439191431ec91c8e137801700ee1b140698d7c807b00f4154c019180e264a01ec07700fa006436284b90dca005c13780d30082123c01e8c49189a352415483a71d450aa632082a705520f74432886e807b00fc6e686ab06263c1c7908c07007a0ef445d8d1b030a39da372cc07070a268a362c38500f2306a1d0c3ab132d01e633d8f7e80db49640f48b410f99006603c8c0700da193c3138019070a0e4493789a280f31aac00c807900f61b141c18361074230d41c2807900ee00f4020807b00fa267447088c1130a0d2c0f4893512591b163628c0711911b1635586c50b360e14137801b00f601f417e82190e4623d4476834b0e4e25cc37288c48e4f0e1413788f50ba217549e688e88e471aac00c8c07070a1c9c4ce872307211c9e603838513461b8c1a58c07122a0e5443d8e9f13151c8e2cd807b00fa1b9632782f11122452c30746ab980e240a00cc38500321aac9c389068d5701ec137801b04323a1402190c1007a01044348c0711e223744c1898b041a1d2a00cc03d008221a41c2826f00f2006400d807b0d56267447f88d904320d8461a897f03d2379c26181328d5701e403d86ab06c20e14483807b04de006c10c8efd1d920ce41d38f188d571b943558bf520811aae35589188dcb00f40208869070a1b92355c03d008221a41c286ab109a1b96470838504de23d403c80770036010403d807d04320d841a58e931d7a07a410689850e4e263a355c6b1070a410448345a3830a05e466842ad84aa0ab2225c6c5231d0e3e1068ffe870b453447c838511a2245412a86e4870b240c1c7844b070a09bc03b804100f6168c17c8e908b47168c4cc86c3070a264c47c80410086243c4c18653122216b22d1c077070a09bc03d86ab05f20e744c186c5132618fc1c7844b11f219a401e80410dd240a44318899122a42ec41a83830b461a34673844f12511aae1c7844b00823a421c7c385132623e401f8043059e0b5446e93cb07060e3c48a444b870a264c47c803f0086112c16782d511ba4f2c1c18389122a240c1c7c38f10c6266437392c912bd1a2e0bf8e22889723e4334844b1206234447e891488971cbc1c2899311f209bc00d807b089623741ce89830c7e1a2c1278255122a0e0c95c82190c4e40a444c885d106a4e2c39b898b0ba24efa345c38513261cbc22588dd073a260c31f803f00861a2c463886f0e6e16746e383131e360eec782468b870a264c397844b11ba0e744c1863f11f219a40208043279651941c1868b122a21bc1cc86aa88971cbc1c2899311f219a4391826f00ee00f4021807b04da094432181e905f2260c7748cff18da1b2446a88711252112c7c0472f870a264c47c8669007e010402189990dba24746d8890d0e5e237412886e512061b0c18981e90fe22fdc4c146e58dca23e2397c99927960e3c397491d870a264c47c891d13060e6c926491d80ee0e14137807b05f2264c47c80410086194c8ab85b10b5a240c35f89118ba246da487c6c3271924361c289930c8224a246ac04100864fe42d7863d273d231e8ff88f88e5f0e0c48a4385870a) (ReplayFast.packedGroup 6 0x12fa810c39720ae28aa80fc1330351405e1c58a2aa02b526c0194fe5863a3f520c0ce7b0302368a4d7c9af18ad260e36489829fc30fbc43e836d08dd3f662c385831fa3056407d87cc90ab2d047be8303072e215218fc6d9063d3f2e8b990289f8b147c26f49c3809e270a7dec0d711213ed6217920e9f63050c0a381491b353ebe07b842f02a6472c9be92ad011600ac0fd8d4c9f4f03dc21784b69f43051c8494f9d81e2013c0ae87cc8fef1fdc3b245bf81fa1a5c21b84b884f3075c2df84330b4e39b492982789f2f040c9434f8789da040c8534f81a42a1a1c5cb4f7f8cf24f027b0c08528bd3af611f81e29adf15cc8788688946b00a46b74a2d946a28b210ec1df04393a8e0bc8dd29d3f38cc2b48e169d2f022425f4e93810e049c64c47bd84a212643de4ced805a049a521c49919d928b65168a429d0f0b541564e61838e057a6f3c0ef011536f66dc8da9067a362a6d9c3db24d611fc86b4da581da03bc1e54d91a4c206cc0d680ed011535be013830e8a97152c2c34d6980a608fc0454d639ba605e473f4d5f906a16826aac3fb0cdd01b617f806c9a9706940cb83c8894f12b4253808a9a934b241a687269a8f48647b24d2b954a123c54c49f7893212344fb4cef941a27a424789f486330e6c18c4ced891e2932675cd0b1b7a061473045318b3a14c2588c08301120be257bc6f523712bce1378af7161509be1378af5092a2bca561ce231c661a1c71c4aab832a1502541c0d1099929a61cb8b5e94cf15a42b38f5e945b0e6c5164a35872e28d2532c03b007200d46754a6394c62c441ca8aaa94c70e5c1cd8a8294c3001c0f14a578356521c0694a49846e04ec06d84191f1928f617e8ac2946b0e5451a4a378fe20f2a352c6fb0b2a467418392788a6314c43524a2f8ce24a521bec17306f926be44d874d1f5d14c651b8a690a620e8c517893584aa19a493648d3838e07244ce46c7888e112401945318a6228f451b8a69072e234c49a854314ce26bc52485450d8e295a49ac531147a28dc53483971e6a153453348d394ca28dc5348119147a234c4a546a5947a14c64698b16839f07440e786a5133a14c42c086a28d4b07440e78935133a12c483844f3a142176c35284f2946f28dc9b68a64946f1f441d28a2f2296298453185db27c22174444940f146e460446d8a3c86d309541cc836899cb111c4cb48798d7a13641ed847e8d8f1b1c53188790a7629a40b086e1a67a48b22dbc6e1200220cc8ca85b709ca1c0a1bcc30d02d60de265fc665280d1c1e1a586e30e0d328610c823d047e1c622ddc7d709e216ea64ec08722b5326e122824b0661168632084990b41303e17f8c0e8bdb17b4a124c99a96e1372644c25d267532061928058869f096c1a74295848e090c14a4c7981ee4f12635c03501c2413a5dec5551779219e2c883ef10cd31a6315863101364c5a633c10702cd31961a3844a98c70e047f04c5d8ca64dd2500c2351401316649c93ce87570eac8ae4c5381ae4f6c46c4c4d873246a21a0c3c504820cb2166c6f3068e0d7c1ae83410416173c2e482cd058a03bc48c4c498de617bc3648718987310a423b934c986b1bcc2fb90d8984b19849d54c1b819a07240d84c078c9a1a7a5fbc5671de12fd625790ce97e73e7498346d18da2137a5f6c437097d2f662e08fc6979f07240e3808a979b19243dd880f015e3ec222bc0350076115a5e3c6cb0a521bc438d4bc581ee12e25cec42f09711aae36585290d563ed25cbc87d202e40422a7c1cd0a9e162c25387f08a4b14949a449158736245258bc39f12952bbe0e68fb488af126422b4ab381c2089c7438ab2950f087c11080890062102200bc017178d270e00b907c82eb005c0ba49a3802e42ba4cec01723b1266600b93f2932f005c9f74993802e2c5a4c7c0172219262e00b8b9c930b005c7d34983802e419a351c0170d4525fe00b925a92fb005c4e14193802e064a4bac017295d25ce00b93fe8807005c201437d802e0df24b3c0171ec1257e00b939c92a7005c9de494b802e44b24a2c017203d250e00b909e927f005c843493b802e4d3a49cc01720f5029e00b80a6926b005c8234931802e2512173c01705cd21fe00b887e925b005c7e54929802e42aa491c0172119218600b88609243005c83c491f802e405248ec0171fb1246600b8fd08067005c019408b802e022a48ac20d120d244668682711d41243e1cd8a86921b529423f49079ffe405c7fd4903843e458411f871e91ff005c21a906491f311942b0849f1f0e4c1a020c421008123d606f8fe491e3037c57748ed809a31e22e9c48f0ba51fb61cb87ec87af18c41eb48eb872a4e4a08dc137023523a6209906291c708fc990403d885600f2470c2b71789237632d940091b3035c8cf48d58db24562196c6d906590cbe36c832e91a3012470648c98c565052463c43726c9231601d92e48f6b08ac3da48c18c824f5a45dc01708720924846411b8206046a448c137020613c400792a680831594020487b802e05d482f487180aa01449aa43318db20cc2432c0932669216e0a3817d0ada06f23dcc5f50f71213604b93168fe3005c7de47cd802e4c223e0c03518b1003e3b68805018a003c1f843e187a2104c1f0474b883600ec07381450ea11cfe01a80d70e8d1cf609e855f09ad1cde06f80e71a351cbe9be80bb051a))) (q (q (ReplayFast.packedGroup 6 0x61c71a41818302385a429cdbd236a214a8dbc17f1a1946d66de817919b3061466c48c59e1e3bdc7b38f591e96383c09d80e9118946a67078def0d0e381a8cfcebb0b6a3bb28cac6871e71350e12e8298937326e46a1434f869e47ac14c4deb9d9e3b0c19d8deaa3270cfc19e8f02a31f38046f583391be9397e6618e5ea30713446cc516599fe348c3438d1aa0f301d403885349f9f3f3c6d85053993a14d27e9d073223a0f2a7e7cdd50d0e37327b9c6d9064a1c62713cf631de61a1c7b94e15925a0e42144c28927853706a328ef69b5b10d425f4d9fa0a6059a5f5c1051fa62fac962407b81de01ea6c9cdb10d0e3752624cc491f8d363673b8dcd02f238ca687cce11c9d34265618cd702f23732608cc111b6133ee2fc808a99c336c40bc8e2299af3f3c7274cd59a1e06146e04cc399aa34240bd8e26843b3f1c10e8330974b2e9467d8189030e330a2d1cd8d0b4605ec6614ccb99c2335c665817b1b25335e0bc818519ad338670a8ce102fe367a67dccfb030a36b21bbc37706f241e276dc93b065d3a2e0c289e69a6701246994e75860e0cc26f9c20d0b75375e1458dd6846337cc73a8e8b04623b6a6c7c15d06c136362d18d8c99a7334c0c28d8ea07742cc20346c18d06443459386c116493926044921299ab06240be8cd49b3336644bd4dbb8ca649da6ccc321222d2e967248ba51b310a76314863705392d5e9cd9462966709f4146863a964b2c945ab8b25091e2cca6cec3a703593626315916499df189ca134cc799de36ec0c38189198d33be66f903b1b392cee2f085db167528663418a18958f362456349e78d0633bc4fb849513cd286694f8a18852310ac206427f84fe0a4288bc157222d46060a88c990a69449e49d833099b74bf40d84ba58316336a3eac58f0b222e92360c63f0d82449c3ea5175a04617040ef86bca2db1b54a4f8032a03b1a0c5938ac5151a246c1a586c3203a25a28a1c6d52451435e564849915a90c361868032a09b18ac9f14fe7805a0882593cb2704d13bfe1ec80329d97433475fcfe724393a3e0a892fc97572eac9e38ba2982304fc6084d51809a012c0238d509be310e48264cc9806e00ec01a8cc89b0f4c648f6916c99f333e46f84d33809a34ca563d1431b0e04ec6cd4ac58d062b1c24a8ac49bfb088c10f8eb29bdb37b486b4df39cea3a3a6f6c139028a37b43438df299f3039467c4df199f203a40708ce0998300dc01c8035198119ee240842b0cf52436359890c9bd337a477f8dfd067a3b2a6f4cebf1be20ce46f44ebf86760cfc75f5173a166102286bc139028a37c271fc233044e38fa859c59721ad3bae075809721653b9e94083451fd134c60248d309d371844304824527f519ee33d84850902110420549b981ca26e26a1cd431371362609f8d889c7b08b41198e3c9a8703a46a14e75846a08b411988ef1d35367e6cf84cb1ce91cfe04780350eaa1cfc3b082d501613b967728ee708263baa772c41f08323b928b8c0d5097e33e2747c8ef1d1d45b62cc86bc91df088c4778eb29d1f08bc11b8e8e8e7f1cfc3b391c29a63012c0238d30a2bf11345995159809245626a3c0530476022a668d3072382334248dc499092a246a533ca671a8d456e316826304b646228acc0471a5d451611b909e97c73ec45f1510d8d0644345c2cb8504d1450e0a0813f026e3782637cc6f0d79379e0278de68a2313ac2884e459c8a3d9c20c8f4e9c8b108c20a8f589ab7035c0718d5a9a7f35848ee8cfe86570904123832a99f334fc06f80e719f134fe66d80e31c8932ce6598d3f01ae336a896c1f3066136260a281391b1144ae02780eb011526e68df89b91ab52e162ed8b84a21b2c9c2f08b2498eb04fc63a50f18482091c1984cb381be036465950d9887214d2695c56f1ddd2a3e21983d5069a17bc2044953860e0c2449d895307b11dee11981410ef60d42546c683151a34ac5474d4381b6350a869c055084e022a867c0270265433609f81baa18b166c1a64d33808e34ca657c0db01c232ba85ed13b09c142ce7e080d2829f053c97e45d7818a1d9c2eb50af9baa424c70750ad827e434ca094c8f809a323a855c0db01c232d2853c0f12081427e21292b69a4b0a8c1538d248e971dd43a54f9f8ca61b247cf509b8e920ba42665099827e05e498a921ca12714d4271909190da46bc8f8508d885613dc76cc1510a692dee2768958850b0f0419691b5050a00a4989434186a60d022cec59d16f53b0623192d9246a23a275cc0e30e8e1d543b38761260e12340594e99850a49fa69ec04b008e34f2746ce8d1db208b474c4e8d845e08cc7464eb39d723acc11a82271d813ace75c8eb304563b6a75cc229046e08cc75c50899d86089c76e48f791ee278a843c04708c610540635081846e4faa83ec9930872450283dc2b70476086283cd17100652c9e5118499092a2c9a5f2c6fb0a050cd619a8be49d3f3a7c71b507196b22c044758a989123105423088909f7b11a47de4f47a0e23d1c68f844d1a293d1e22784511e8d41c67a08d1b08a63d8a837c3d91275419e7f9846508c235ea832c22f04663a42488c9111dbd1a2e3458cfe944f046451346d3860a278c2a686d2a0c70d5c9fe505f9f962c52823c31d078d26164c28f82a02f0c1480b9021a29a278a80bc6b9202e0e4c3a05017872e405c8105041885e) (ReplayFast.packedGroup 6 0x37c3e0499781d228024b9c6fb12e5100e36c8402921b2d7c2478b3891eb34841388eae86df0dbc1e541f1a32a3cc2004c1f100124b8429d400983e20ef434181f1121a148428f8009009e23d488e91f90df61b5435e9221131523d600489971c4e4bec7e78cd7030e33e48b28ecb219a2b0c3cd81a111ea11448df49978d0603c46d6400983e20ef40f8852100120ebc0d792130a724e6c9d791df132e51ea004caaf137207c428f80ff075e42c40d8803f0446092c66c8cd71c4e390c2b18008955f1a0c7ca84b4943301348b549b19b9a3c1c7548aaf219926a610882c483e307c429d4885a29640f431387408fb7286485746d7936204644d44685890213dc0d945a7886a03ec25e41f183e2065c21dc1a5079507c634185230a3e14840b68f950a7240b4a0c939b229a18ac21d86390c6a12d40f891df274e4ab4a1a808101aa0a3c4af92110b4e133c7eb84d11b32486c36b86fb23323fcc8868e27175645ec7b345a7a29a4e6c0d88683096a0e241d188dd0b4e10243428dd11e163ab46748f628d0b1a0c25a816120a635d42e181e31da2463c17d89e704de4724342818717fe4a8a2d3c683096a3fcc58f916d22f646fa0f8cf950d0612d429085390c6a18ac9cd852303e2133c7eb84d11b323d1c19486d70df613e490d88850c121f6a0f8c5210a7218c431c862b1f2a05c40b68e8b032a066416485a70532148c0e48389167601544c981f112bd2cee7ca8683096a148428f850523d61ac437d8ed116ae37c480e91428b4f3e5434184b5229a14e4318939b205a147c1c886d916ae138436b85a7163d1b5e02a84f5132d169e34184b50a0a1a9435c83310dae169c7688b3b13cd3a2e34184b51d16470c4f38e771b9a346c7838f650ac642b41a582689a3f374c7758f0c8edf036c064876f05b52fce68f8dd11b02382c5f9886ca423068c1e54d3f9dea484469f431583760c543cc82330ece341446c8d64a4b33b8c6f7833b1db92a1e2e18a86a43f1af4477c6350c5e1212118c8ef0461484e27c81b086e30dc40ba86bca40721b43bf8799219902d605a82d511b146fe7b28dcd24ce381a8bdc56f16b945b66d18d451bca39fc73b88911ce5414e66b916d0ac6390a7a0cf4b1e823ba2633c09318cd35d67278d2b20a533c61528cf09ae735d420c8d72a0cf2b0c90e8fce951715bc545500b9cfe06246904eeb86263aba753c1972031390e7b292031de938f635d8d989c773834716cf0d06763cda6add2e707aa2fba59dcfcf0316459258fcf631ba236047aa8ef31c163dc406d88908927125c2498b28921f38f471d822f1c85230e48788c3072a2c7a461c90f1575229e45388c2910b2cec442462d8c4e18b41624c5da51606aa5e2d1eb04420c1c19646c78d8e14fa186c93b072252f418641fb83f6317259ed00b0d192b6e2a28a93072a2bea462cd151d4e38b41389298911f502c73d8d1f02f638d2442cadb16791f6e8df88c48a7b14f426583a71fa51d0621c92770c1119ee21a921e8c670d5c1e6453da2961a0c909853d0c66223c97981a70cf518ce319921322f61d023a1d3bb0e851d061d3867d1d1e508229ec6330a7a03d483392128a7b484c31986830a7a10d45e28885264e145229ec53d24260544319914b0d0645ec2c487db0a6a389c7e78cd70862061c5f78741110a3bac0d189b91ab545ee909863301e6419e0a89297026514f690991852216068c29e4ff3a0ce45ec7f95257874e0f2a92acdbf030e398a926c1f70b6148a606e80e91ac1484e31992fb24260e9c0d85219a3be06aa909c63324260e940cf92f32551484e07983a723be06ca8e1d3732809460620c8c6aa0a73bcc6f792c71b613f4ea1987429b2b10d48294d5b9d962b0a64cc0e101c63bba63ac0e11ab50e761ce8e628d8333e466b8fcf1e5e2b0a319c0790c6519ee33d84350af6414a319c3a526da1a0c1d387410d6218cc7e986c1241a326474793950362249c04080d5059636947e78cd919ae15746c7831118e932661d2936d035a06bc0a88133004e040406980d5059603bc2ae8fcf19b24b1466b46c199321b047479395243206c2360c1ad035e48a48c04633874e1d0c31886330c4e1d0436d86b922960a441d2936d0a0e056c97581cd0a6a436472490790862437c887821f0d8133a61898ac48d832aac2a08967032e078c0f286c1242533668e18cd6919733a44658cd91b2948a62c4921f81e212e290cc0f10b120b2a909ce451c0e346c6e68f4f1eca3ef46be4e89999e06146c54cb3845e08a47444caf995e32ca906c57b096947fe09f81391b153cee20f84191e7547d609f81451b71334e669817b02f233128ecce351ba205fc68f453d8c6214f28eac2471b1d3b467038ed1067a3c1a8e4c26f04aa2a328b6ce271372335c7e792c72351450e8a181f722d9471669181851ba9002672280091f9d470e8b281851f9d4436740910d1ced3f4e839843911263f4a8dfd0651e1d32e606c80df1971399673283c6a37b28cc1068a6ea33f061467f430b82de0c2c0194e65a32e0f2a66accd51cc9464e73b8d1b030a3732745ce7b1a3e3d8c7458dd0a31f39746f2833d1c813d063438f409b7b464c8c741819b7a06046e8817d1b2938460bc8e288b47168c7084d93a33e3bda684ccd7158634240bc8d92a37341948444caf81ca32ba6dec18102f2)) (q (ReplayFast.packedGroup 6 0xec41df9213035e42c42618231275e06c40a8851f125a05c40b983910e8233948ce84c720dd1d067f9856f16be2934a408b008d0b15a46e981851a4115be9b1856f1cee158c7b2456f8ac215bc73f4231801202d621a8683241d00268a68009016a1adc1188c4b086a132c3418c1308fe164c2ca86b30d0a32b45f08c3f083e1d045d58d2318751d0660a80491802017423f803b23fe06148b546858d06312c21a862f0c6a2fe492242318d06002405a84c70d6618a42ca85210e8102d61188685016a0ecc1de815b032a072421c8d690e7f36f46f546c18c224962342c009098e148426482310d061a1437d87410d1718ac2a04685846210e405a815b03920ecc00484c9132a022c122854d132a1af42a0898f128a31a482683908c4f12644864611a1d20a8c1538d5689273bd47778def19fe36c47768d61082a3ef218acdef05f70cec77142d99b8634440bf8e2a84df1a2c6d840b580121a0c1188521016a09bc26484c723be4e9c0408293051e16c48cc42b392a6462a137c2310872002429084cb098e332429184c9016a1a0c1378e9b1a0e1c8c30886090e8236ec1e58d69097e088c313862b034606941d18485158e015c7688a8d231e279c2498a1905660b5424a8499148909be00484c7099202d40b085210462174434186fb231a0b64282899507a614dc35e81710b86483417d895323ca0f2c1c9826f1da10b660d182d9079502d618a94b901690c5634180090462148405a84c70872304c27c908d05b20c5427183cb034e1f6a18ac683046213e40048521016a131c16c908d0992221421c8c1309960f2c0d3839f09023fcc1fa8d8d062a09a45af811916010fd64fe89f90232277205ac2310872002429084cb016a148c1fa8e171b46379474a909287eb02d411885210872002426584c719921a0c2918543035a0ebc1d18ac707ea03946ba868519a6332c74491b504660c5402491eb0566106c4624685958e138c34281bb0d821e643bf873f089e380c8498dc68d4b06ac2d1c5411f06101622480d2816b08c40048521099613e484684c705b202d47278e171ce6368c72e8ce31cde3a54082804d028208cc0708413257502d611884f90a420b6405a43f589961a0c2d18e231b6245c476542d9a3ca0c6c8ce40b5887200242658151098e332434184c9211a01442a184e30796069c1cf83a3195e0fd407f8d6901163544111824523ea3fcc05a8e3d05b2332a1facdad096a1c8c20286770d490c562b48ea31d3d0b6620a8000816b47d46608caf13622f1405a42d787a2104c1fa40b5a3ea34fc05a82d905ae0c5205accc900ae06ec8b5879b211e32f42098d77016a345265ece2f1b924c6c68b4c75863e076a5ffc23321111e863d0855897d734bc1528ddc816b1e643cd8767211e02d250cd19f1b61261e2b481bc90cb077c65047db9a8a39dc70b87639cde3b047394685958e138c3b18e4f19c6038434247638ec637bc67f8e2301be261a3b1c0e50ec61f6c0dd476381ca362c6ed8763199d1f6e3cc877f10da04b46e8810719791cfe666886d199d1b0667c8e071cee261c71946859b46338c70b8bff1bc908c63418231086a4d44004852104621a0c342854d098e1a0c25a919b08be36b407880d50a4610d42658c1309c6219439f84f70d821f6a432cbab1d011b068cd8bab23891a1626384c9086a443c9bd86c10c4e18ac342831e8d8312d48cd8dad010210d4887937b1b76189c315913f0d7a1a1627a92448463148400484c90a46131c265823100a213e484681311f9e1b040ca819d03361a144328c690a812196561810522ca05fc63a89e70d7a252c8e9894503b64ca2360c13100a21b0497d848110ca068c04c91df0a6e3bfc04086bd23e60f2a432cfcf19ae2b0c6849067020a21944f38d7c8d83335c72184e319f21b040d08ff30e7d1b0667c8cd922ca3f3c66b813f006e2b0c3608beb0ad22862118c0090996131c264852109c63f3c8d48103026e21b43c08775023e0c446bd823118d250d42a04231a5f6138c7e791a910da1dfc3c28137006e26e48d4804903620ebc1188ce89af700242658fcf026e040c271886d0f021dd408f83110efe1e14291851f2126012401b84c70992459466c817f1586065c63a8d7b19d333a47a04e27a3be389a7b3cf971e971dfc3cc9412943328647b34eeb9e9e3d643438eec9d5f05fc5614eada3564ce40d94d7b877a08c2674cce90e8d348e1de87188e7f348c39f8cff1dda3ba46bd8d609a47348c7ac8f4b1af6361239fccc91e7608d439f8001027e33346e38d2d1af723a404792350189000602b875500021d1c3b587ff018a23a46bb473f80ae372468b8e3d1af604fc39f4e8b9a2a06146e34e3d9b92061468b4e27817637c604e85409433391411a868714323d3a6e8c7990f361dfc84792e9025935d66d680f1035533a6995841f1ecd261e09c8107130e04b25ffc86d210a4c6a5fdc107250d2fd6858848097c72e845878ad517f62e4a562cd1b03163732137c683158a09bc59383670fd220cca074bc5892e45aa5c4c0d903792d5e35a8e3c861745845e2416b82d60c2a59dc13f17c528f61818a3c963f19c45fa4999826e48ba301cfa5133107ee30181fa88831104a2e465f8cbe45ba39ec0490e792abe09e90e080ef10d403b4a0184b62e22005c03900151b1633186c48f83) (q (ReplayFast.packedGroup 6 0x3ec0ad926112422674573d47f0a812a6673d80a092fb3c046ff833d1d9925e615382ab1d6d1b063178ae709110dde91d8d908143056c0e480a120620ddc17990d90872181c4be42f38ce20bcc49b8b9f0d450dde05086c102e6056c930837711a643621bbc15b0d4224dc35183bf21be0dda360c0a10392056c3608269240a43642188979032e2cac84d83bf05e24ce4737497982b61b0486c80a10a8224de31586310d311b0605081c90d82065c0ca8a9911a601544aa8979126e242c1cb85571e552a660ad86a121360efc17a899311ae087c531898f9df237dc19e8ec48d8302840e4815b24c2267429686a28143028436082f312950c36930898e81433114050843902b607246b486c105e622ec81a830d032a2bf2360cc45014210e40ad90d9039235a41868197032a2c9445d808b0bf20a441618ff30d822a62186cc45014210e40ad90d9229a0724384870f24c222ec04583c5048a15049f886350892111c717904d0619311629e884da29a2e62050c0a105e6252c05082f303922134724897f032e3e0a426c0a1109a0efc81a8f83032e0654240842b220e1bcc973803104422bf65318e76909b028417981c9078a21340cb897f05ca36ba426cf83014302840b980a1032e2134902842b1353453457e484d8142065c426815b13522c9602a8ff3126d178636c832f06f71ae438c4379988a48ea050c84d02b60f142f0837906f604cc05081b28bc321340e48e95240a10c41348f2719be39fc29d8541099618ac31a8e2f183a443c59285e11e513a56930884d02b626a61e2852d05ce36ba426d14d109a05cc1df884d032e06544d48b51a40a10ac7f98b5116b646a472184f11dd526a688386f305224cdc4d44e7f97362dcc2ab8b5a99ef05c40b6898b098e40524d4ce4317362d6c58583971e55213693094a1131e0efc0e4884d033626a48468afd9fe62d724d4d1070a2a1bcc945802d004e150405d86390c620b24531822115fa2842426d2610366056c4d482690a7621342658cf6935314b4883808b0d7214ec2a084cb0c7218c40518447022a034c4d480329cf710d49a84e779c023c0c19e8ece9ce713348214e719c5e14fa737caf514c63c425c3cefd067637ea5c2c269170a2e1a67bccd31c162db20f8c1f11dc52bf667b8e0b15fa2a92705cfcf1d5e4592443cf351c160cec78544e1910e1382718c96912aa25e449b891511cd38be31586312789387665c80d71a89384e17894669bbb10b49678d6894cf021c03f84bc8bff17fc5338ddc8bff299c73c45fd8bfe17f4045469d8c5618c434e4e038be2428a102ccef260a08126f5c67126063532219c4331ad132de07080db196d0ac60ee82b104d521a620b88688e171c4438586bc9bbb39fc2b28e7698cf041499a93d8937f319c4df91c09b4f494c6d34dcb96ea2e845ae8aa9122a2e4a66fccdf142537264a2832e99bf27fc2ab89f494b3040c30d4a47a12a4702521ca4714862962661ccc319be060c7094dbd8ca649326ddc1891cc52ce650989ad13be52045064af595ea046459c4daf94c63c62434c4251ce10a6e25484af1fb90a561cc8e82840b0bc4327886905360a5412e82049b4f0d345ea49ed93ce27b26d2c44309692d2e3138b4a9b031bcc1eb45d781b2175a6bec149228931d677282a518e935ee64e947b1d2e0d826bccb11241d0786a44826b03c20cb26bbc42f08520f626bac1f3065935ce34b83cc99e32bec08c8b4c858f278c6788a2884c7098c1634d578fd2350e4198706981f1c946074d3fa9222fb2697c627173534a66948d2e86b71b2c26c435986b60d6269cc087250934be73d8f690ace3dc2696c235209d34a66948e7f0ada3db2694c55f0ac639e2674cce9161d349607887969a47193c81342b38db20aca68cc62b0c621a7a0bac6370d7605d48094d17957a0e54590409da35602f49be809d090927864f08a229a2b374c69081851cfd33f6183912c944f36bc0c28cfc93c3289c4f04d079fd251ac7e34cf1823228aa674c119174127b64fb89ec99a72e6c08c8b0a96db284c08c89de96972d2c2468b6c999719c46034cb19a32372c0bf8e3095fb2bf466582a3054e32c2665ccf1196d2bf657e817f19960a8c1538d36999734e41528e1c95fb34946d382a51a512a5654a839515f9330669682a51b5132f6894921e995b0e7c0d64c759ae6107c2098d78987f3d5c7ba85b51da911161a684451fd52fe61878c751a852fce339944897c710e421a869c97ab19c42444bc59eaa3dc46c0846917e52d7e1618673042e084488d4b2b887210d435042c784220b1a580cb1915d6218c55a4a8d8c6a24c42a04a699d0a0ab44b44a4d9ffa4cfa179c04f00aa1202176c2ed05e6022a522c0cb2321287e3188449209a472c34f49f9961e287455449dd963e18ac86a435986b2022a4d8c2a71909254e7c98c4c921b2f8c55448c586060e6422d8ffd113a1ba4626406d8c8e01b2118c0cd0fe102d61cb8b1880130024118868307760efc50f80b50b2616543418c3b218e327c5c28569195508c68a68230910b29a4580407b809e01ea3a0c5c917a9189e313890d092a2caa118c0090e82148c28f83b1077e0eec1188bf5275e033c6f3892d04823e5426584c70882252c89383908e8300241d883bb0e823694027851f0a460b9c069809f0fb7028c2a047418012) (ReplayFast.packedGroup 6 0x1e5c43d80a11196055c26590d9126e14fa4ffc0cb10f626e41658f830f2e284c05089ff017e232a509c4cb1a3214fa4dcc87b137a05cc4dc49ff871a0e0c4dc49f99a3215024e0c2f11656448c1e6487ba29a28444dc80cb20f2028416581731f06525c43d84cb1596363243dc87b1381277e1d19428938339c444749b9819626b6674826892d30e7c52d42eda1da19c432792ad05da491ca3349538ce60b8c9d0491f9b7e3844731490b8732254c43a48e7a1ce393a429c6b9247520f66868dbb1e490a566268f9305291e5638683ca81974db4065474f986e2ff40c28bdc85db4ab417693c28e27345480584cb1ee11c3e6b18e368c671adc4b44607944e392a2e6c6af1f260da2172ca191c9d081692a8f24819b0a5c41e89308197032c1d1839f019a081417b82cf0a5e14b44908d4711ce29a4485420581960e7c10283a307260b9450989c113be173437486690fde12722e6cf8319bd0b9606583a3019a08141728b2b0b9a3e0c2a08e3128fe1c2467242e58142032c1d180cd040a14bc303839f229a0b941c8460796560f3438a835d0d4251fc4e18c5d10a603dc19a42e5840a033429d84c72182193c2a0863528fe287c92082778c0e47b2102c161019a2cac065839f07460e4c05082050c660e2413b8a1313fe27044ef86e90cd20da43ca87eb1ffa217444e873b0b9a37cc50542778e1e0334595827709963e5429c84b71a3109de0668b2b04ee3e54389427781960e8c0668b2b0b9a05b438780a1040a18cc1c483570a5e06940b0839f229a14dc17280730c0e33f400b8713285e08840c9824d0c7a07945d08aa9161e297459b825506d202bc3a78276918b262c432c5390c72078a389c0cd01960e8c8a68dcb0b9b1b2c2978e850de621948fb42058a5e032c0d280cd16560e7c1d18393229a028493a85cd079a1c541ae86a128fe08149dc885313ba1c4c50989ff13be26b44e9923913e91c4e3898cea90a7247474282e48e27277499b42058e2a51fc350835d1656193c10287d301ee0b922e6c0cb073e45341c8870f019a193c3e9852f0196069459583a30b9a19c4221869b0c0e0b922e6c0cb073e45341d185cc8e1f0334065839f229a0e8c4ee85cd97422aa4587933711890b96045899317aa38c2066c0cb019a0ec48a680a105ca263c50883350b9303d471343799c52398c708817d1b7e132c79240cd85ca14bc05080cd0e2a1c2438780cb074645347c185410a764fc431886350892111c265923b14ae4c04a398081226a087c4298a1085e7058407f40cd85ca3e0c06642e5819605841cf83a3229a03fe4fc8ba0819b12d429780cb229a0284066870d0e260ebc50880ff131e0cd41bc947281ff032c1d1839f019a0ebc1ab87130e1a0d1c05081a502da05c4592891f0a5a0b943f880bd01fd0b9686e90b303b623ec980935b0b921732066c0cb073e0e8c8a680a105ca0bcca3983cd019a0e4459c86d90e321bcc52189a99586335c0bd9164819b03344c7c4cb0a750bce17280cb073e0e8c8a686ff014206944dc83cd05e60e4418886d90e321bcc6fe82911486335c6f681c30f3a1f7c1a885cd9fe641c2179c3cd071249d417986f3220d0bce56389b91bfa0a445218d331f9e335c01b81c31c8a4142172c0cb073e0e8c8a680a103464a2c1e680cd07222ce436c8d0915321c62066c393071228446848b7317362a945688b0b16b644bc7fd40cb8a5e033405080cb08721c24387807b019f336c0d740cd819602849d780cd019e14bc17940cf8196028417280a1275e252c29780cd019602849d7914d0b9a06b40d78133251603bc06781110a5a24b40458b391f9243c470a83348b9b033406580a1275e3a3ca148c1b14c6453429686cb1a8e022c4c78e150e321ae487884cb1f290bce17a88ff05e50b960ae8afd0e1a1c4c296807a819b032c05093af019a06b40d78151026603bc01380d30a5e14b417340cd8142032c74781b1124e0b94296852f1bcd032e05080cb0e2a0f2a065c0a1275e17340ae835d15fa270c06580cd13512bf60d7814f0361032e2e687130e1a057405080cb06f206b2065c0a10b9a053c0d883c925c24ebc4a586a1229a032c4d4c52d0fe1032e97d80a10196298c5088acb19a917361e580a182b602841a385cd240a4bac86c83b7077a0f0435089a90a7a44e45c7867d22ba2a944758b0a9353056c2e690d901420b2c97583c10d420ef471389a91f0614ec79384cb19be382c73f49a982b6436497586a1059641e47248197032a25fc5a849698d7624c49f845cd82b60724050835d13260f041db87150e1a14b448e87f10b9a013c4b482c31b26184447340a181420e7c4d44a998de6290e5b98b9b154a2d6c48a84ba935302841dc819f14864814724907905964bac215897f1351290e050819907460e9c5218ae70be2234c7c18e30948739ec8a680a1074e0ecc0e48199033e056c7c1852d164a022c2a0853b0c6a38bc6c484cb16722e6470582451e42244452140a182b6028497580fb086a2a6457e817324c224844ce942f234a441a57ec0a125d62a6421a918501f6056c57e8195188a0efc17482f51242298c4c989551e263c5c2788df6988b056c05080fb25d610d454c8afd032a065c8c2929b188a298c2218bd500aa267488386f325ce00c41108e76988b426c6b4940895fb2a6405092eb086a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236c2ae86cb141e07ec13f8b03061e259c1f19015113e0fe43859241179e0f341fed20f0bfd09fe365817102da110c9c181fb043e0ff435c8c8912ce0f8c80a9155113e0fe413f9241179e11d42ff43fd83f6194c365855d0d7a16a40ed8bcf22aa131c38d85ff075e429c57e41df852e1bcc7c183fd0cee4f9486e8f9502da236c18785ab179e077c277cf271cc6159c2b48f231e42132c118d3610739077e1fe86f30cee4f947c1816d052e437418785ab179e077c221825d0c764e0c4d38f950d96375c14984ef0de619dc9f283fd079608c457e44ef947a05841c983b3075e068c38d84cb0e26463c74484ef116a1fa41b38b20941f28f45df8b21157a2ee468b8baf141e0d9a4ffc6b917f122d65788b21175e1c9445a49c7938e36d472b81851a01271e66e81870312331204ec671013927062bd87d887530ea418648b58dde22d24dcc2252105251e97d8fe92099241e1c1942c82df0e7c1c18fab22a60f241e3816f1fca0bbc05d839c91b7028480d80ca90f702f405f91ab004e01fc80f48558cf20b223ecd1c324ea223a065c0a120d6032a38ed11101851ab612a83990d591b36240842d126d1aae7318d0d02f638a233dc3a3019d17e65d593c88b9f0e5c68b43fd8cee0ff42fb93e68b571bcc2fc821325c5085610a85f9277d032e0508fb301950f5e64d949c8197032c3e880cb07ae02822cfcaa714a9131633983910c9e096ca58919125f652d414c43d78b3e07341eb8abd1642269468b83032032152484581610b12161c3158e83096612c429587eb1242131442e947f230e2ee21ebc3d70b55103e08c8ab887af103c0e690190a9205842c4858709663a3c9ca839305e60f5c99e8ffa8b57422c31c862b081e152480c81cd0b0e16247ef85270a5612cc9b08921098a250ca3f86fd049609146728d7305320e422cfc3a329660ba40e68549211616242c3863928fe3e7483a455792a204644a344c5811624843dc440f8a9214a42c1939b0caa0d6c35586cd1a990c5e5508119153907d60fb81f48197028406581cd074e167a065c0cb1706032c0508b0915de0f5a0fac25d2046078a065c0cb03ea2ee45b88bbf0cc6103c5e085db294640044398bbf062e2d3a0fac0cb098a02845b581f51761131606580a115de13145828b150e3a2c72262c0a101962bbc17984c507de155c8088b971132176c23385d31699131608c8bb483eb155c1f781cd03ea3d5a207caef014107d6148840f1ef210346bb858a819702840fa80ca87af04645c043438bde131489e40cb97062c2408c80cb170107d60fa80a085e750dc5b742178cf2085c2e740cb8de60bcc06541ff83fe498a179d08b0c624f9467240cb8a521b2c80c8549211605b432a82f31faa032a0fac67b06862c845df83d706060e8c55e89a5072615248458b4f131618ac9d68a79071207d21ebc67b0746073457790190a92422c9cd85870b1218ac31c86310a4e49d4980936109725034663808107220d3c14c83d70b9647a45f743438cf60e8c1c9887b16320d0c582859510aa3fec44b8833113242ec37385aa86872b0417e8b051ff6225c41987d91132119c2ab86e715de2c74361834b0e0e0d0c27685d315f521eea3b86e726e2401a42ac6f320c516ae58e8b19122e1b6480c8549211605c49cd898b0c56530449d8b1303f216ac8ba88c48cf707342cfc549203216242c38e8f0cf606c21d6caed12162ae2179c4470a923a4c927925324ea1362144c679148902868a682890fa20a241d0859f051202845ba8b99166e19048bc826922962e4c32c85db10aa0eb41798b5d1596528c41f868890ab2e4c58788db1551197e3f586750cbd167e144936d04d20e9c839885505e62e6456a859f0cba19645ac459f966e2e4c56586410bb6167c41985db281d215656a83a720e62aa45cc86c310aa515c58a485591b62e4a2e6c3990b99212e35c871a857f0afca5847ed8892111c5e4803285130a243f3c39f061b05cc18647499e4637ec2758f268bf719042fd4333a2ae134c199471d8bb62e5a144d14d05111b260688a8317e519861748fff10fa082c2e8862d0e9118864698a3685132c3c5ba82890d9219cc67482690d960c0c5d0839716ea1b9c050884b0fda18845c99069200219848129451112a29747c882e322c605847c1933716ba3f8448380c10416520a364c30317421b9c8e78aa88c7f19cc174930485132e84587828907262e645ba86e7201222547c883a3093a2aa229fccd304d10a264d6828916ea2e845cc8b0f17261bbc32d8397060649b4a2891cf0c46297455482e127064cdc5ae8f811dc10bce06882cd9f064ecc9ea816d193a10a49a887e685130a241798b990cf22e8458786e90cb60c0c1cb926d0c42093c3ec82cc898b44ec7cf42f385e62e621bbc9671f050bce05080cb05121bcc365871d0ba22e845878b8b0cb62154a28863f10de2974262938315950a26144835d06be1bcc2ca86cb05e630d41bb4289814203fc0b086f30d961c7437985951f06150486e86311b022d9489a40cb8de61b2493440a1a29a028429e87d11731028605080cb051209a443d89c716d90a2650880a1937221ec06582cb01420a2429f82f1017e0cd42658cc31cbd14fe0658289014226e443d82cb1f061e5c509833510f6032c16580bf01422702144c9b9019627fc14482cb1f06) (ReplayFast.packedGroup 6 0x2de41048aa307460e5c13942098dd2242a0b1c2ff03b22d544ae896111b615747cc8b7f092a0a248758b7d208a226444a8467106a3e443338209072e49b49c283670c46096412b868d02c611ac23683eb01b61c72144c66705fe08245518b7f0de619e491688990bf62cc2104c399149a116a0dcc6050c4106360ec87e7021a063410483430b52236c2a986e712160bfc1668b4515260a241d182e90ce606e442c93050722292c3e78b3f18ca0f12166c667087a0f741d182e90ce606e4982836d059a29bc3e38ba287bb154c558860b08ce22642e78c248687076446d83dd06862ec45a4848d1f1d0d0e46d85530dce08244858ab5169215141a18ba7091a199c2a986e70e66226444b889b08ce303c3a687b309ca15ca1eec1d911b6154c373820912164ec424a889908ce217441a82bf07ba199c5a28a9307de48547ff83a308de185c10580c1283e1a321eec8db2762154c373820912161bcc44c883508ce12543338a93074619e41a18e21154e178c3468a4b0ba20b3c8a0919107d2030423743438bde44f47bf913b1dce4dea15fd3b111361d3444c883508ce203c33385530a8a115c92e88c10ba643bc1ee8f8b20b2107c026823501b614343e5420991b6082458c85a9162a2bec2a9860b102e119c800889905124274612420991b64ec424a889911361d341048b151f1e2bea104c6cb11b62bec37988350a8a49748a38f8a831b076446d87e7021a154c3738b0512162a7c0c68b6b0ce60ba49828b6307462ca40dc839114a20f141e480af03d208248d88ce683730e8c15f86a6831b154c373890b165215149d8889b0e9a22547c88899106a196c4a4894d0aa6126492e818d0aee15cc11a81b9036e142486587ca821b04345c1428987461982086c7e703b2236c5b8810d05122ee414b8b4f0c16205c40a9001101a416453c838f0d4e2af2144c9a50de619b474285f113063fa47098baf0722206453c410d83b22dc43f38b2111b62efc0868b4f1772154439285450c1649443208867102a17449db8253101a29e430e83db1f3d04360ec88db0fce2dc42a88b7111b62efc24a865d16421c942ae8b4f096a151421e8641021a0e4453c8c7f04a63eb4807410d852e1bcc86e86cb16e2236c24a89a516420d0c55e83a305c20a2412d90b3146a02ec9188967021a00ca1a1cb7105fe09541a18baf0c8210f432e87250b1e117431292a3108e20447db46a785e20e8c3399077296205dc98289468b531b2c37988d7186a40ea086c10d1961097e12f8383120e46cca1a90f6875b12348e3436d8c16205c40a9001101a3ffc330905923790b3653790591689093e58e8a7514462ae47438bb483b301e47bb81d883bf327406741d983be07641278b83059a0db43f38391075a02bc59843ad813a34321b6c7e714a6046451d42cd83b2093c1668b82849f3ddc12781d90fce0e44a0d88da849f07647bb87e707223e0c9d38d0d169e02bc53c41d9875a193c338824f19520bc482d838d180e1b3c70991cd18f209140ec424f849e0eb40ef938311b63e147c1924906da2b3c5c086dd1612218c551436d82c23e149c182f10ce21b9c2a987070b522b0453e8295189a1a9c1b647078aa61b9c7c2938305e219c413f86c306da1ccc334840f881e2a221b6c50b112e226c419874d1ef60db42b943ad9eee3e1412781df27060eb4a298b80875b236c2ae8f8302c21b9c2a983ad0b52142c7b68d951eca435c57545a9957e173453d43ad8aa61b9c2d493b1112e20cc13f836b8a161b0c383427f875a2c72127cf771f72077c9c188db1f0605845c18b2117822bc455e82ff0a161b0c6ab836a83bf236c0ef824f04fd1cd69d391b110f513be152876e849f45343db8f8309de110c187893102e62c7c338864f05e240fc70990d10fa6093c2e888d30fe20f2c0d28bd507d22df4584886b10521cd23dbcf8309de110c18789310aa62c7c33893830c9e0bc481f8e1321a209744698e030fe20f2c0d187139daa3c3419e8e0c84ff077c13f914d059b236c2ae8f8302c205cc9d382cd0e262dfc52a8b310f7a2a8a389c71315d64ec444c87bb14722b24a368a7c8e27154c37385a927621edc38942cd81a20e8c166471387221c4c4318d0b146602bc549471395f62904a368a8884ff45340ef88db270609fc5678f8302e60584373855314fa2b04181829484ff077c7c181732706058413f8b09143a2a8a13fc8db1f0605840b9938324921b9c2a985a92762226c3a6817102da09fc389849915f6218c54947138aba15dc78f81b5239632740938cea8b532c6455a82ff052909fe46d8f8302c205cc9c185532762226444a889b106a3e443a6827f05fe173c1b3427f8cb64e0c7c1817315f62a2424c8641073635bc1d78f3683bf077c46d827f09df45343f383910ce2110c7c184ef09522e7c517819721fd13be7c18443061e2c7c3f885a91f2909fe27793b311b6157406883a327aa10a413f44ef8fce45341c888db1f064e9c7ca8d0d09de066478c8a2d015e2a522d4c4ef03320fe60ca83e3970e3c6213fcc9d26a2033a0efd14d1706110c7dc81df04fe0c3e027805517a909fe32782f10fa60a5c81f825d270619c470990a30ba243442218b1f0fe2234c92383cb0a5e0e4c51e8abd177208343548ed509d63b4a0efcfb91f2a4e0c0ef89a51f0605c40b68161052e)) (q (ReplayFast.packedGroup 6 0x4341e6839104da0774038855d03ee09745638caf231e0b940e18bff26b1097693a80ac83ef068c1cf83a303320f341c881dd034a11f4563828f0aba09b434184e323be4d8406a918f0e2646e476881c30f321e7c3ad87c90ab20b7c2328d6083bb193c356936103b901c619a8199079a0e7c1c885f700e2193c0d1810d02da09740fb85950df614045fc918b0992470a12ec1a50ce228bc22189dd17aa0c3c2008e13151a259c12e869283ef043419a8199073e068c2fb83cd072201c48728445165617bc040806f069e14e44c5947f03ee41321a7c5ef00de02040868335034606641e6839f072217dc03890e5088a2cac0d2826d0d0617b426486a719ee36f43078eb3069d17be0868335034606641e6839f072217dc038844509860e8c3cb86d112190d3e6648ac71a62463c1728e3d069e3a2a222c5ef0c4901c61d181a3073e066408684c31fae49d4043808500e201fc280887f0df61114269866d096e40fc220825d12cd19b62ff890c8bef0e7c19a8199079a0e440d1810d051e389c041808100de01fc4ee80f70d46207c3368af70c1e30b468c810d0bee14e2368d18f0e2615a4768447d9fae01fc713433588fa0ba417b85a308fa0bc49e1833507720efc17b82e9031a0164202433588fa0bc49e1833507621b440d44335866a01640d5447d88fa07340e486e68e3b3bb46b08ee91d82388a281c6f50a42140c38f805511a51c1e33892f70d3d1b9e2a08f830dbb3464a22947e88fb11f429d46ad8d5a1a7a0eec64f03b91ab6350866d287d1a9e27a917288fb11f426586a713f111f6356864d1fea11f2368c059119511f61e686ad071a043423e80590d9f1c14465447d835613fc61c84ff0356193434f86a1199619b423e8feb005600bc368911f14ad1ab608683cb079a0e7c1c886ad00b2193c2a08a1f051e232a356c3a3035613fc28086fb165a27e21a7c413247907760ee834f0f720882353c5d3119507760ee93f68d0321e426c94ab09fd11167ca80591fae49d469c84ff09ca111426c466195b6298a328c2331361189627284dc8c47148c730440f881e2af2310c05915ed18762278ae28c2f0164265927b224a13fa0fbc1f70c1d07960f28db68bef131c22284fe880b3e0c2a08405036517be2f684e509bd097e151825e8bdb131c1f945e38a822a34717409b8692026a2e9cdf12395170e02a83d512cd16de6bb84b68b53344c0c28dc482d705ac88045a19082167e7be85cf1a2e40a4544458f8dea140402c86548ae7016419a45198c6a38ba286c3fb07fe1a02284c281052618ea272c6b10a0111be23291c088bb096c1cc829888af012455741fb81e206840fd84fe889703c40fd42ff8e021462166c2ff059a3d7420f8f3c87d700dc01a8003025a32ea1eecddd0b861c8a17fc42105fd0e668c88fef05850db665a8d27030a35021a1cb3b1f620d0a1b5c221043e00a404080d286cf00c40168409010e049a0fdc477038102de1ea834d255a07ec58190d3016e00ca1a1c3431ca90d165308298868705040a28da085ff106c2118f4285fb0a249df42cd883a109479f42bf806e00ec6e242898bee33ea12ccefb04b237e213fcb2704ae0464579426580e601c41b0425f854e353a12cc33d1d8d095e5a58d2e8413529c9ee41e59cb2061468141d980b2132c28041c1885212f20dcceb51ab106466dc8e2502fe34120c6ce29236e36fa0bac42926a105be0b78b2309322d4a0b7c495165d058e0c88b96821b45340b18acf02c604340ec88db22962b3457283ef0aa20e9c3e8918515d62bb429e850b0bb63d449058f6a82c704340b188db26da0e9c3e8907316fe2df45c085db281e22246af8b3082c704340ec816326da0e848a5816f11b615442ae87d11762288c1f7850b096a2d242468b0d05223d320b7c53d0d06236c0b786c30a1642845868b4482df236c24a86830aa215745da83ef096a2d3478f8f4d24a20e4489d85d1068a17e20b1c10d03b2236c1d383a10fa241cc8c28b0516d62d9c5b7872505fe19642ed86c30b6e21cc2d08b28821b043456781d9021a2b3457888db02c62b045668ac9087a12342a2866720223e3c44d8ae50e9a3e2c2858aed0b522bac32086ad057d058e5648af1202222644078fb920b228e2086c1d9021a058c46d8b5517062e0462b8899101e2cc42a289af20b206d452a816f28a5058e0ec88db02c604340ba82f320222264233880f0372142c0c68cf08373199c2a986e7163a09fc5a6890b0746416487782bf14ea030483b8a2282eb076446d8163021a05d4808889710662264407836b169a3ee482c8a74831b15145de417591b6154c5b7818d16d605d42e8839f11b62ca42a281b90e6a07040b994bd04110706528864b038249948878b6703ca0f6c8308bcd1131082652880af16c6081c32841c18c961b542f6926522764a04a3a41b9873e097a0bac18d16d61b0c4a78175073e154c3738f7b110622043e78f7d20c21ccc5b3947705d209945db923105fa0d2c7dc87ed14a240dc225864b16c506362858553165215149ef4163821a076446d816317822dc446d8b4f0aa2142c361848d0ae6350c42241638a8a2d3a086c1d911b615743f3810d031a3e645aa8b0902c60824875890b154619cc17483a312c607041cb81b92066384c2cf42099612258c37985f10cda384c4c18a550722) (ReplayFast.packedGroup 6 0x14fa07fc007035e06ac1d78572816f02dc1a2858a816f4bec3828335000e04341b387e701fe4d8405b40ff86ce04342c78367000e0d7c08686f509860cd405b90b900a22b7c0d1853709fa082c14986f509fa05842ff914d098616b496485c3151e497c07f420ba85a0f241058b32816f0d7c0d781ab075e04c496480b70e4d0d9e003947b1c4d0d169b085d2866b001c02c8fd5223206ac01080eb0bc50bbe1dd839c85d708ac64742c99faa0e720ecc10d111e0764465428b8aca3c1a141c0370076371a13dc0590669082e170850d125907ee7318f270ad23c820fbccb91c3a338a03fc429085e13f43588fc4800f01fc086800712d501fe03f81fb077e0ee41fc807f03f607dc1df85c9031907de03f81fb077e0ee40e380592262049c0d9802d20f607da100cf371e66159479841f780b207da0fdc10d00fe001c10583c703f608040b9820b021a001c03f81fb078e08047329005238609ec13fd14d072109ee73283c7275e0434872807f000e130c17082ef07060a0c13d828b14c605b40b88a8d0a6e18ec13f812f125a147c2ff88c7096a11d4820919b1cb60d1477f427f85d606c431181f50a3e379a12ec4290bfd08064658905035d07ee1e390e50986138c02c87a7036206b405c92751fae13fc28081fb010e021409a86fb0bfe224c134888b222a1cdc0e187990f3a1d6c417825d07063d84a14836708123fac10082cd170a144c7b7425da29a15641c8845f05c2249a105c07f0762082c03f85c90739082e03f83b1021a43940038059041649d47eb8501010e1bec44983fd282e09a2105c059074606ac07780590d4906160c28dce80ff453408690e5080a05cc086807f039a10140ca820b04ba189400384c30392389c7ca8dad04fe2b147b1420b880a05cc03f8405032e06540e68007021a130c1b983c504ba0e44238938304b60b2432b82c3041621542f684cd088a0e6428380090a3e13242d385b1144612ec353845c88e30dcc1e283910a8601fc2028197032a0734003810d098609740e481b502da389c0fa84c91b5a04340048a230a0e0e44669847104fe32f447792f713fd11c679885a10af110161b992611296101222ecff30b722d82202c10d00fe073400384c304ba07247c18e27096a09fc60e43eb8aca1a1c7b74373821a439403f83b3073e06640e68007021a130c7c184b504fe3c8212ec07f04ba44c4a5043438e3a3bba12ec07f038e049c0108b1704ba043403f81c7024e0404898805909c60d0c1c88d0d1dbe38a46fd8efd01c2060c024823302763c9409684cb09a61e1479192c11e350d0e12e810d00fe44c41a183a306e50f4e3168a0086e7096c02c8541131e18c4826946f28810d0e03f913100b20724202825d00fe44c41d98d890a810bfe266845c84bb01fc0e38127004e4c5a110d37d0bfd01fe8a6807e811b087c110808519d901fe1e58007021a138c03f855d011a068c0d291e304ba2b1c1b98caf068613fc17283d303861e643bf83eb00ae3a244368db91b9e0cf411982ff1b520f746ea43d3821a138c003807f0aba0f2c04681a3034a478c12e8373068613fc1728caf158e184c8ac8e79231e39741ee823305fe3a021a1c34306e6270403f4373811a4d841a141879b62393c0c38ef2868701fc086851d0b150a0670b87631a8902361e58373034e0164086807f0aba0e7c1e683910746001c28e858b069209b44658281051e0a4c07b808d08e213f2046c8cb2396023401480f71a1e0d0c35886fb09be08845ce91b908be0f4c0728ae1038633043cc81790ece031469d43d39a8a13bc720437380fe0f2c1d1810d066b06ac28e904b09fe162c37d8b2c80ff0cd40b6810d00fe001c26183cd0796068c57b839f07220e8c0fa80091446334c1b9805509ea2a341e991c307c74d842b743d389921af447d8713098204645df4373821a141436d8b01177d07d627f84e50a02137c35c86fb069a170c32981f480ff001c08684c307960cd40b0839f07463f5c93a808700fe12fc2ff80fe866b0f2c003810d21ca0e7c1d1810d09860cd446585d31b1a3e0c13f434fa972232a19ac10d00b206ac19a898f0a021bec596866c866b043402c898f09fd01c619e8ed2800f01c419a8007032a0f1c1e582f1229a05cc1c84317947e28c41568a6c861f1a8434d8671096d077602a81c9038e24645e784290d41001e4de8335021a001c93a81dd00aa10ac187862312410c3e00381dd0856043402a8071066a0f2c1e28bcf286a1f9c0b68a8d0722193c3dc830f1f2a4e6c204430f8c9e13d42648bf90d7907760ee810d066a001c93a86230a3e0bd46f380710a0a484c1df83e283bb043419a800724ea01c426183cb21920f1459581c9032e140ca1a8173021a138c1c884c503ba39dc3308bc50a6e2f5425b84931fe6184416fc31715010ad63088ee31d760aac6b0400780e20cd408684ff000e398416f81c9032e13fc02a84e509be14041ea84270df624842228707056a369a16fc05507960ba449383fb1241001e27f80552262042c1e583c703621e9c17482f1124e24ac28083910ce20f4c23d84010d720dcca0180070066192c82e81e280e326f403842b58bfa37aa038c3350346043403882df00a60ad437d85c71242148c28042df80e20cd41d881a303ef3bf46fd833d1d9101c61d18335034a068c1cf81990d06))) (q (q (ReplayFast.packedGroup 6 0x31dca67877a83cf16542cb805d0a424f4438a829f06ba11fc1ed8593132225942418a1480bb0174a6c409b88122adc56b405d869205545c6834900ba264495586b70d661c5c639835d0136079c04d92ab0d6e18dc31486b30e2e31cc14c914d064a18dc35d837e83cf11fc01d8c83183211745e98c4318c2315420e827100962aca04dd1cb004e0d5c88c405d86920174970822506ba026c7e1847f07b608941ae81e6813724047e188b080bb0d74112809b1f86017423f83db03cf31ec4f4405d9f8611fc1ed809b07ae0d24955822506ba164c1928c8113a627a450488af00ba0ff462381e70539026e1a48c870d661adc38b862f0c520c9404d83b8853f11fc1ed86b70b261acc12183231b0d0896a6c822506be122c1ae86b70b2618a42ca86b30e2e26042e88c730496448425584b3128641fc01f88b317ce22b445588a90dd630341f7843d0d89089635986b7044a1c6a14ec47f00761d447df908f1862305c14f8bca844b10141eb855d06ae4aac37f847f007616542cc805900ba0ff494683f9044a30cc61089b9184508961ae86ff08fe00ec0e28fbf0f3a20bc8528c4f044a316a0f4c29d08fe0f6c2c98c7b188627ac4e881e913551176614814719050ff656c83fc881301340238be887af11fc20d841d192d0dfe1bf839086cf25bc208835d0dfe329c64a8c011f0e30521aec45d000e1aec1ae8f9b0c6a12ea1aec63506ba12ec22e435d86ba11741df86b70d76164c2ca86b3077a001c38c836707ad0d7622e84ef06ba1314265883c86bb117427781570a4213142498123026613bc22e84c509260c941ae85950b2e102429093d12506017423f847b09961434209832906221bfc35b85931ee631cc69f86830a0a243c74694dd03122f42286cc2f17ae0624648450588fe00ec3a987e306a2317c6208f8c8a0731cc38c44ef898a1d3c23d862f22160a5c22e84090a4218d435980a10c66154c2aa804f0d8224ca262c45d081211ec21a937d18262624654852f05d911ee003847b0d6e1acc8a4447b88ba18d423d84bb899614e2249c4cb17b511f6122949c88f7117438a862f0d76164c3148595000e326c198949d14fe1a7a238c5cf21390ee60aa847129ca0ee2238c0f7255a1f3222ec6b722ee001a222c5530aaa24ca204c5290a922f0a202c47f07b61c821fecc33027a300a1fcc04b009230121bfc3af06fd0f4e31786290d3e0ee6a6680ba873701d403784be87330bc49e14373965614d21b3c62f0d7618a41de833112da1a6a1b0c07500e649f21aec35d184e04ec601435d82720514604434fa3d639d410c4335899a2fca187cd111d4a09c477142ff9c123ccc19d8f0885df38ac733817b1a210b968d7899885bb47ac73a913685b71b644294293828a0524723426ba91239d4135427b8fc21f2416e42658712001a130c2a51d85097e35c8b5682ff333c6ed817f1b15064e014801f004e09840c9420b9e4a3c8c2b58f2083eb021c044836083b333c45a7418d8b8218220afc52302bd0436040808523cd02de004853c8137009c88c809a800f04340c68007016e07241ae8af70b5a1c9c216803e831b043400380b702b20d84121823d04960224132818d1f2a14e49cd853b118a18c40ca86b90e8106363f3818c8373097c0dc418d800e02dc0ac8361048608f412581d9263a02241e083b7077a043426189111e3228b4a04947d0586185c0cb818c83b302dc07fc0f31c4d033697d9218816f453408680b70a42001c05b810d23aa1474066805906ce03fc0d088ca81ff0d9c05b80ff0fb203340d183c906ce02dc08681310a2a016402884c903b20dc41c840cd816e033410587d8819b033405b84cb069e06946a5820b016e132c14981d9821a02dc00484c30706001c05b815d23ca0d8411e824303ea40141e981d884174bec066c007036251ec1d781ab1faa389c1ce40b7800e0434066858b04161bd41ae91e300a225d42a780b7281a10a427e41d9977e0e6c16d40b783b20434066858b0416001c8a6835d23c6068c1e480510a9e4d1c4ba81a102621bd42458fd5098602dc80282e504f61c4429286bd0fce17441c882ff150e2fe4308863d05b62374344859f10dd0b6e5df839715090b269648a8f0e4d09ee08685ad0417001c0ec8fd5016e0bbc066854b041607646a580cd034204342c584ff08ee10a404f838501e2069425c87e70989082e066854b0fce001c105922703b2068c086812f06c2091c1e4824304460224a3d8265019a162c3e6855d1faa02dc271839104da07d425c845f195e345417286110ab20b6c3e4883a83eb50bca1140cd83b2043413d81a1217207640038fd5016e470c3f3914d021a02dc0ec80071faa09ec1ce8391034213fc0d284c3200a30e42ff80cd0a6e07d40bb8a6284f707640b9800705920eec08680b703b23f5413d90b902620d748a686f5072221fc86e85ad0d964b246d985a517f10b260ec8007016e0b2213dc007021a51ec0ec8fd5098602dc105812f0346489c1b080890496091c1e482c304f635ec187864d0c9e0a4e3f3839084f717fc66c86a1154a2e6c1cd90048417001c0ec8fd5016e06c41d7839c83b3043405b81d911960164a43827a83b302dc086820b0dea0762105c0b7119602dc07f810d0986001c02c911902aa06b427f8cad004e0d841da83a304960e144d486a10bfe) (ReplayFast.packedGroup 6 0x3bbc2c4846522f518ee0d081a5062911be08292cc83df03dc2624017a3964df460989890c9e005a0f6d22908dd07162b18b8880c709240318ee908a607ba031c2490c76018c0e284cf03da3bc231dc18903df4bec67f41ed8ada09241258edd028a09147488039047e3aec025822325f633fc0c480df15ba07b48628eec838b09241258edd028a0914748823f1d7607540da8543030e36c40319343247e1dd4136879b235633fc06f864d0389018e11f82491d76012c1258edd048a3a441118085010201cc2a187a90f561de403185fd03de133c9a18db083df09241258edd028a09147488039047e3aec0258223010206d4778858717da3bbc21080e70ea5018e3d487790f5a20240a28039069a3bb49a18db1099e18f477880630ada144c2748ef483db09241258edd028a0914748823f1d7607540258223010a02040f681ef04da0c4418991ab1b6233fc7eb863b1c4518f62678ef10ada2b720f5c17d02c209241258edd028a09147488039047e3aec02582230102030406c864b03d602fc31e41eb82fa09241258edd028a0914748823f1d760754136865304464a640de8cff0f3604343d2831103d5194e124864d8ac63bd2325cd611c46024c6d8831318cd18f667f84531dd2133c778856d10b62b743cc8eed0ece0f541a68cd108be1e8a31dc0df044602ac01a84cf1de215b456e8eed0c764ca421084510f8118ee23b8c8b0bea2e7231bc4a90d9918d6114822b1e1d18ce6908ce30ace34722c6c6970b1918be5158a0513f6245451046298ae2189607384210c474a4428946179f8e075c7f893e68533023c02380df006a0a647df461588721df4045452b8a3a02b2293c52b0a4e2482308c4cb0add0b96172886c8bef014487945ef89860282021c1fd008517b637a84048ba71c9442f45cf99ca15022c2c5490b0917368a68b308b931bd420445c7864201622e1d14d139516861ab85a08b83184477145bb81ba118c00745b9827a040c8f745a9887224dc5cf44858ce212122d3c319139a0e544f243d78986162c1d280790c2a0e9c06785a51f76433c6ce43ab87ae276a1c3c387075508c6118891e8b4b027c7dd45a185e2535a2cfc6f50db21c6c2ccc31b0809165e2d48e6a86df0dbc1e6419387020f2200bc0170325165600b868e8b27005c63c42db802e0b6a284c0170a11163e00b870a8ae7005c691456b802e460a2a7c0172789152e00b923a8a7f005c6cc4525802e445a18fc017063d09e600b82788a1b005c6344505802e1cba281c017282113be00b897a898b005c5a340a5802e0292255c017221105de00b8176894f005c8824479802e11e2089c0170225124e00b92708907005c949447f802e4a2223ec017233911ee00b924288bb005c9204409802e4372202c0170d790ff6097812506aa39821fcc35306aa250a1efc35306aa129a0fcc6d903f230aa1ebc11913dd0c661cb831887a7111c2a043b9870223521bfd44f17710d9e00b815522661c2a1b0c55d11b50d7632c943c869305842e6432d88864fa2180c23f04390bb635a884a853f0d8c2e7429d9bd61a820acc08902b1026e228809a80ff10d403f417b82f64772043c0ab1c3901de0438076842b19e410a4299808e3ae214bc6ef0b75031e02380c6850b052484f422589d61cf20f4c3bf0509079e06e908682b301cc62c409b81c623e203dc41107bd01de044907c802f30f400b86b7151a01d403b807b0afa26549024077951a152403b407b951a2f9c00b836100aa014c0288595194e30544b28b7b192901de00b836100aa014c02886b70b2616544ca90790602256c4aa895712b217546528a5e80bb03f421a8938802f30f402e807b002e132c1ae86bb0b2601dc7cd809a80bb017400b805306ba18bc31b83bf21f20ecc5d688a28137436c452407b8d661adc38d8077a562017200bc07b00ba079c2c0815b02b203ec04d86b70c6a1acc03b83c5002e067ca4b90e50d81079ea6c815980ba01ec07d8159086a1fc20acc05d02b201ec07d87cd21f501ee61e81e700ba1adc35981e900f622ec38c407b8136079c0f4835d0d6e18bc35d86290b2a1acc38c807b0d3e0f142e8832d2986132c53892bd074e27544db8fcb052d07a602e83c10e2a18bc314869906ba11fc1ed85931896285c1ab89130905079e35986b70e3601741e086b70d661c5c02e89a301360d741ab891303d21adc02e83570d661c5c31a83d3004e49ec5558366813718d429c809b03ce0a6421a805d02b603ec04586b70d660efc38c824504490a6635b86b30532026c38c429983ce017438a88bb00f630f4112c4cb0449079e5d9805c81370ef402ec05d190d01ee35b862f0b2618a42ca86b30d3e11f438c405d987a017426586b70d66079c03d85030d6e1acc0f3871912da079c1e5914d0d760cc402e807b0af6026c21a86370c5214bc14e8299073e0e4214ed37d05da262204dc6b70d661c6402e85930b2a5274122822480f7079c35b86b30e3201740f38439053a026c1a4919700ba1adc359852f00f60a7a1a4c05d03ce089414ec62f0b2618a42ca8a7f048a1a7ca4e409b86ba079c02e829d0b2a165c29093d101360d221afc8f3055a26321a4c47f1876327c6288c01183e31dc117874b25a10a7e23f8c3b193e32ac5f88be10836113c9b4429d83ce08961ae86ff0d6e1aec3598c6f1802)) (q (ReplayFast.packedGroup 6 0x3bbc7748eed1f4e324c1ea829c807b3b742e38067007a3bd2033ce4f1432239c9708ede807b3b742e38e4f19fe037c1218e91007202040448085123a3aec025824b1dee088c30d8ef1007a107c7748067041f131c29d40678b8e393c263811a807b088c76e824b01020224042891d1d76012c1218e910072171c7278cff01be00f48b58e4f00ce04e40a3813f1bde3bc46d881a3034e04242678ef51c46239c945880b1ac23ba42718eed1b26083c23487f707ed00f62e38e4f19fe037c1218e91007202040448085123a3aec0ea804b04963bdc1118ee3007a358419f8def03423bd471188e70122186c778864d0c9604fc6d884cf1dd2083c3ae878b09963bcc90b85b88c9b108c20f84191dde3ba4776847707aa13dc980464b81be3aec025916a8c37051c21285671f7d0cfe0408089010a247475d833f1dc5083e67f809101be4bb42658ef2807b037c75d804b1dee023c15592db0ed61ec4107833f0b66364c6f7803d1de2051c4bb45c7877a3b7a17dc0011bde3b7c1d982fa868700041a3831983324962137cef1023f132c6d84061867a3aea000c14d00020d0c77780fb032a06740cd8d611dea36c47118105023e09bc0498ee30b721e3c3c887770eda0474030814125b60c6476e426f8022005c137411f9b62104421a842f08523bc47748eed02860f4423484e907e220043ba811d023e16f618880068b73059c7114343800236c476f83bd1dba05041d98ee3032a388c01b814d00a207240cd8ef500ae3584914846523821dac8408ef7068608fc19c8eba8687022c82a891908721c7477684e91de1000600085c70b7206741e24001833a16e476e8195021216f477984cb24f6134c7788ee90292066c77a841d1ac23ba401d84d51dba0f141c4832920ca4a2c27184831dda0d0c234800126fa035c67f45bd832a150c29d45b980b216061928ede82b3046c72740118a920044727882d02b115f606c8a47171100462a480111bde15660ca853a8a67302c0624511886e35a21efc237191d089606f80d919fe46ac6b041c58f1e059a0ddc9931dd9062e2698ee882d322440df4011802215240e240118aba004477781691c46041c0c5857d1dea3bc427584210c35062e77981691c46041c0088eef0aba3bd40dd8cff044a062c27192fb1c46358491488db137d08967778465037d062e083932d107220ec3c1876d025a01848e081be82d3004477781971ac20f7c77981691b6204dc081818b044905a61ef81691dd20044267858287bf05a477480111dde15742be84d31dea3bc46d884eb084229620b4c19700223bbc1ef8169083615746b0922910390f7e0cb8d6108ca3bd20c5c18b23c24cba0b4c44f044900462ae85810afe3bd47788ef3027a13ac0b48ee9083a1cac711861b00224c7c2298225a86a33fa0b4cef50b023bc4275857f1de605a46d8899f1c4650d467f818b0b7105a61ef83d5025205a464593250df6412a0b4cef50b023bc4275813d0afe04a42ae8d61044a388c083809304ea139c3c08789000e1e344138edf0db205a42ac832106c6117c34080ca844b0f7c07d815321a6088c1ea80550afe3bcc2c08ef11dea042c898943519fe00d406b8225084a3bdc9128b1b086616f40528033127621921efcef50b023bc4275813d0aba3bb420b8ea71ac2186c28984690022536c4154319923a3aea0e2ce4f023614ea031c0631ded06fe97d8d60837732640c1809108a2474405941599c46046e779864d0235053e38684048237061c1a581bb037e14440da8ef50b12046c6d8927525c21474294814f034a35841d3839f114e0f7c1fa939b08d24c04776414f836a0f2208dc1b5030e0d2c0dd81bf0a22162477a81c5023637bc08781a3029e06842998ee30e5a1964a3d89d902b20c6208dc1bb030e323408d41c5827e045c0df834b0376061c77986d90c96053c6f7849b023613c43ba8eed0f3607146b084772179192e36c84e30c9514464e980a10db2138c2888db10c97126c6f781a309f23b8c80b84048a230574085884f1fca4ccc267806926f6370450441bf83760d2c0c38ef3036a3bc42b681bf1bde3bd42c384eb13a602842dc86d91b623f947ca8680837f3bcc778856d0376061c0da81a30a223b8c27181bf0db2405c2418eed082e3bcc778856d030e06846b080d91f4106fe2c389d283770d2c0c38ef3036a0c447ea8db1027e06ec778856d037e1e74417851109c6136c26e86d50a26105c1a68eec837706ec06c8d61034a06843258dee8377195c271834b06223f546d8813f006e061c0dd87990f3e1dfc4368def09ee3bb429086590446092c6478ef68cb3363c1a546578696053c6f7864b075e3b7a329c0e701b23bbc4e18d608c970d2c0ae83111faa3b8c19f8ebb0c960354073891d086a3bba325cdb1027e061c0dd836f86de1e6a288c58701410dbe3ba91f086973bcc8368ef51dba05140c381a51ac207143ce882f0ac6068c6f7836f06220e8c1a5833d1d7647ac74883131b6249d42888ef086df41b476e814502c2061c77981b506de0f340d292570746358477a85c3038a1e6c3ce87750fbe194c0d18def0236192c6d84653939e28744ec464b87160ca483283510dfe0b1a31ec6d7136918ee28a8404830f06d40c38ef302fa388c76f92e11dba001c36c818919fe18ec6b08ef50a723e5431593610e52) (q (ReplayFast.packedGroup 6 0x3bd400e8e4f0ace018c6d8814b0342013c00080f1011610442148eed09d23e8495988e6807b011c6b0801d007a393a031c0471ac200747278063007b039c06f803d1ddd018e03180471ac20684711801d1c9e05e48664063803a393c0238d6103423afc7114047810a138c00e8e4f00c6388c039811b099636c402380d91dea02c49018dee816301cc04284e300c6388c00e8e4f0236132c6d8804701b213dc2638eed1dd211a4209800f0f3e4332042cef5002202840318e2300e60074727811b099636c402385691dde4d8467f808508be11a42a885551dda281c8a58290810b023c09f85d680e73bd400e8e4f1de2051c02380110ace2e243ce882f010a10840394085803a393c0238ef1028e159c5c4879d105e1e6c84787990ece018c711811b0a8603640088c7118da3bbc9b08cff011e02cc0588c53260e1924128866b0c3e1074039c51300cf138c050404780c6388c00e8e4f01b2011c0088187000e3bd40398ef1028e159c05084e3010a3bbc9b08a1900ce3b7476f84d303860ca4774879f20ca4b02042c567028e1084289882f251d01ce0318e2300e637bc77a81a31dc6014400386d9003a393c0c380c10022132c50c93611dbe3bbc2b48465014213e43968bf506e22212039c0070db20074727818700c6388c06c801100e63b7403393611dde021477884cb1b623b7c18d8ef5112215a42028eed09ea0282042c0631c46007472780731dba019c9b08eef02720364008857108420284271862280e7018c71183470252001c00e8e4f030e000419e92591d7601cc50c834f05823b7c9d385370a1101ce77a80070db2007472781870022132c778856701422bdc27f826922064ad42f483dd09a6075c6154063818200740b081ab00c605ec0b0801d1c9e036429d8ef50212052c00e8e4f0996134c7788ee90266159c20e84e31f41018e0bd801d1c9e03640238011030e018c04280730996134c7488edd01423bc41498ee9007208bc271841d09ad062e190840482f700747278db102c2343c06c90cd1b6200740b08d0f020a024c6cf411f84da0a3c8eb8cfe810b16040034073803a393c2658bf71de9018e0b0801d1c9e001c67083291dbd010600385c2803b171c00e403da56633fa00ec2fb1db9000601e8347000201cc6d8803d003a3bc40a480631c4606640d181a51c9e37bc77a8d6109d6159c06c80411f2e3bbc3bf93610f3228640de4073803a3bc40318e23044601cc0cc81a3034a393c6f78ef502363584275856709a60364774841d08ad01ce01e8347000300041e5401d82f60072000cee3000237bc19d803c803b018c711803d068e021404480111c9e0d2c2658db1003a37bc03985352126043e27180bf800e0c4417240738a42393c0318e231dea00746f7803d068e0d2c2658db1028a004405085691dde4d8467f8a1906de3f8a00ec0631c460074087880a80c7058400e803d01020224008807300ae35840bd8e4f028a02fc25b81bf08be33fc47393071dea15f43b485630ace3bcc77884cb00c502fe72780d9028a0584111808101123bbc08f81eb017e117c8e0876b0ece1d543cc803700760cfc0c58db083d7393c67f88e7053102fe7778e4f028a024c05f80bb0056101c27181eb1bde13dc77a8ef10bfe4b7484b851283d7036408392870f0a47ec76f828f1d2106fe609898908ea13120bdc2fb0079047e20d84211dd2083c7784073807a01cc7278001033e0c52039c01d002230e4777803d044602140408073023e05662b48ef4823f4bec0b090e7028a004461c8cff193200d4777875f037a22bc227879d1f7e420477484971dee0d342fe8a0c80c736c40829222803b00f400e82fb1c9d012e2788ef4803b088c01e8eed0096388c0ac8cff21ce018c06f8035009a3bd40bd8ef7048a3a4411280df006a05147df904f0ace1de4778801d023d05ee01e8145009a088c20c916a80c7056467f80df006a012c01e81451c463bb411180810112004477980631ac206fc77784b708be05ec8e0876b23fa07ac77b406382b233fc06f80350096439c01e81451c463bb402682231dea158c8b5875f0832018a0dfc33f212a4b620acc04b010201cc2f1404b807a0d1c0df804b06320562025c1bf1dda02048ef81ef0096393a112c41708263bc42638ee883df33fc77a80df006a37bc01e822309e207bc0d28d6108d24c1c3b5878311da3e5c13741ef862a00f20dfc001007a0d1c0d1906d1c9d012e1a1803d9dba171c727803d03de08947768eef01ce092c14e82431d2200e40408089010a247475d804b044600440df8ef3030e34ac7df8147027e3bc46d884cf09a23ba46e085af22bd06fe111808123be388c0df8147027e09ba0dfc0e70072012c3a3876725b206fa112cedd0b8e393c0f78eef01ce092c01e829d04863a4401c80810112021448e8ebb0096088c112904f0ea21e7c3d2833f23be388c20f84d31821107e77b8e911dd24ddc13680be867f3bcc0c38a8a844b04e40a3813f1bde3bc497a8db083df00f4044801113123b7401e81ef0b8e393c0408089002212fc22f824304963704774829d1d2200e40408089010a247475d804b1dee088c00886830ce2328c99c82252356388c6b091c10ed61fcc4018755209217ac09c81471dda1bfc6f7908d1de107be0088fa7192619c40f7429d9dee0044211841f0832) (ReplayFast.packedGroup 6 0xa7e2ca933083d74b4c24384ed05ad00fe21780fd007d02c612480b083a3039c4c34055847601520c3c469002102161cb86e080cf43d48be86211a91011e37985f1220d00f68a6803d1456011c3f388f6808f011c2a480470d0614a42c3858303a2125a023c18707ea123c8a6803d0d0612d4023865506b607ac0428a0522764a2c03340858dea14e4112808483d70fd4247914d007a1a0c25a8187145611142aa8f5a830f0fd4247914d007a011c51584450aaa148450293b11f1e226451086f3286617ea023c543145611142aa88b9117a10f432e8641008e20542338813101a211c43788c108b215dca46925d23b61a32023c555117222f421e865d08d611b432086e9205e07ac0c388991136036c20b88350e9a49748dd8576807b0d7401e848f07ea1a0c14f84b50d961bc49fa87171eca0e1c1b38046870f02842a88402853f2f1c5d48549053d0d768a58387229a123c51486f90c820d742838a210b22176c36f93d310e621bc41987030d7e1b0c28189d70da6510c22b435da7ba0fa451086df06b90e1e3418387096a123c21e83f50a7a126c8a58403093e1544050449f8dca3d6c2858a0a89371a0c1c384b5091e0fd450182690aa23d921c3c68309860e1a1aec6410bb60d7441f93d2892f2e741ad44938a9212d2247d14d13f5115e7e085c287eb1a0c4f3848f07ea27f422b83878a7a0e1a22bc48f07ea115c28e89e688af279c4fe848b17be16140ca819d15a50fd6247845713ce1cc480d83f488af279c2458529039a162a222d14d1421107e07384610009100e8a68a04810b018402c808487f30b8c12d942287af06cc0d680ed01a50e6e8a68a88870f07341eb4365a29a27c2039c30306c9007e00f807286fb007c30a4377803e149a1b8c01f0b9d0dbe00f83f886bf007c6e4405d803e01721acc01f1fa10bf600f82fc8513007c144416b803e05aa1a5c01f06f90d0e00f8bce867f007c1bb4319803e231218ac01f0bf90a6e00f829a8567007c15942fb803e0d62173c01f0d8d0b4600f8eda8583007c80a429f803e3f620e7c01f039d0a7600f88d28533007c47f4293803e1f32137c01f1339089600f8ce4841f007c4c54209803e26120f7c01f12fd075e00f840282f7007c4644159803e259a08dc01f12bd032e00f89448167007c49d40a7803e029a058c01f20a9022e00f82e680eb007c496406f803e24a202ac01f1245013e00f8860808b007c4904033803e3f72012c01f0065008e00f808a80431fc400fc0751776046c027805500de120402280b30042007c01180250196250449e8007074a0e1ca2a88e512123a1c4664075809e01540378481008a008400f8023004a032c4a08951009e0154037848100ea02c4050815912363d9208dc04f00aa01bc240894f019701bc08d40758166001c037804f00aa12049258fa510e23f7c7f9855680df01d403781cd275d01d6022839a80df01141cd855d008a02cc0378075073e032c2fb857b1f2a12e20acc4450141046e02a804f1fe502c62ae80b30162236a029c5370925011602280b300a3492c003404580aa046c0eb86ff229a235c450891711e6263412a804511be07bc188938702b21bb414f835f134a432c0bd87d705a60b443f5813b06a221743f08cbf191e21da022c1d7016601bc178804502c2001c2d081cd0dcd0116178826d0236075c8a688f300aa235c4c6891711421a0c0598053008a013c028800707120d5c2d083c503320564a258e1f1bb234dc70c8a491c35075e10487d103ae2692104caad03df001c059411b8746046a0f5c65b1679075e48b8119133506ee7b68b691ead061e535873282f7245c475898c82f30cf477e4169854a00020acc8f3041a263208fcf3108c63cb208dc053009e50aa059d14d117d02c628e85f6810b482426e84db09fa1b541a6407b8dda32fa039c6d912761012033ce0709da3d3a031c29124161c5a030c4ff09ca52b426c404b8a42167a023d14b216a082201ec5210a7900760be90a8802348dc8e040018022011c6b0804b1dde30e40008ef1007a3bd400e8e4f0ace004427f80a0809700040398ef080030074727804b000205647774001807a011c6b080011386055c0ae8edd24b236c40238d61003a00440d28e231a1e3bd461c803d1bde00747278eed09e221b424d878106220c4c8478edf1d22047c9408060809700f46f780471ac2000400880631dde270c0ab815d1b62019c61c886d00963bb2033cdb1003a393c3c0877500ce48747114067807a011c6b081a524b1018e00e8e4f007a37bc09c80471ac2000407380631b623bd403d81a51dc60cec76e815d00ce21b43bf8799037a286407581690375019e008806680f700f46f780631b62040c00e8e4f01ce343c96240639dea007472780631c46132c08d406382ae0074727803d1bde04e40318cff0ebe113c2678ee880c700f46f780471ac20074727800101d644ac4c984311dda3ba427892f9090e2fea01ec0471ac2007472780011dea018c6d8814b007a194c4e18eef0ad2132c779808501d644ac4c9841108623bb4774846107a2113424f88210ff201ea042c0471ac23bd40d08e23003a018c6d8803d1c9e052c00089c31dde15a42658ef319fe239c22886190eca20942a3403d9de200f477780739dea007472785670022051c05084e30c5100f601e80471ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e00280111d1e0de2002c00f1e460044731814709c63c9c2b3803f1e361074289882f0f3a001479080e70385001603280ff000a3c7421480f7037d019679380111cc6003c791856701fe051c271803f1e361074289882b0ece001478e807f1a1a037c30e8f2100ca11dc4fa81a10d55019603f93071ad500fe0028f1d07aa0044731800f1e46051c793856709c601fc1a686d500ca3c84073842115c6144c415882f007e1e7497d80111cc6051c7938d0d08a23c94269839d03a101960028f1d07aa0d3436a80111cc6003c79181471e4e159c07f8c391ad600fc3cc882b171208c411b84d3107900fe07f8f270022398c0078f230ace35ac06c80051e3a13ec271807f0ece1d6c8e080c90ab638a41508731034605ac6d740058022398c0078f231e4e159c07f83e9000a1c9c134400580ca3c84271800f1e46105c03f80111cc6051c79385670a2620ac3ff83f1079e23a478d83f7106200fc00280e501be036404b403f8446177c114803f1e52000496f822d1d410196271807f001e3c8c20b80111cc6051c79385670a2620ac3ff83f70b6623a478d883110460fa472d80e7083e128c11185dd0d063ca42e48f88801f138c03f80111cc613dc78e80651e42003c09f8dbf0996133c792930d1e35003e0088e631e4e0194790856901ce040427b8f1d01fe138c03f844506f206846b5800f216d01960088e630186031403240c389ee3c7427c84e300fe00447318f27028a04fc77e8dbf099613442678f25080a3c6c2b1831d11d2001c3ff946880cb040427b8f1d009a13e4271807f0022398c79380c30ac63c9426584c7099236fc1188f1b0506101447488010ffe1dd43d7874702420f8411180650622166c8f68ea0818713e4271801101860de4003823109de068c823410189ee3c7407f80111cc63c9c20a84131e423c6c26784c704623c942b1844481ff004429540979dbe343404b8d6a818701fc0088e631e4e1e840de407f80fe157407f8011015a01fe03f80c3014101fe03f80c388be00447318f270ad2159c7908f2305ae34946b5407f89c601fc0088e631e4e03fc79181011e4211940618d6b0342247a080c07f002208c422240ff80fe36fc0088e6305ae35ac0d08e29123e0314797407f80fe132c16b8d6b034214ea03fc07f00b1031606f80d9068a3432061c0e708423e8203fd28b00223c9c36c807f1e4211842328f1d1ad6120c0d3904680ff0044056928b00fe1b642718f2301863c74241847f063a09a4a0b88c70799030e03f84450022398c0a38f27082e11a42898d6b105e06843ce82790d5501fe0088e631e4e004e2b185671e4a132c79140119e4e0044790801308ca066c6b5401380fe0654714810900263c8c0088f2108423c9c2b280c509c6066c6b580dd23821dac3b887f3105e209c9968f2509aa49ec2698f1b0a264c2c0a48f1d1dfa0c74241407f9b7e01fc0ca8e2901fe46da03fc013018a138c79180111e42108479385651b7e06542378e288023156403f8109032a38a408080fb018a004c791814d09aa49ec26983111e36066c0ce803b00ae35ac00884290906008c00b831d0446343477e83c501ae029c1428f2880233c8c20e84e31e4e3c7472d83d108d2004406b80db1a1a3b7c8d8833303d101fe06281951c5204040098f231b7e01fc0a18105028204743bb81951c52066c0618d6a8283005c8db4101845e15fca4a40c5832a38a4009819b1ad64a2c6df80c5236e14342a040c59b7e0414791814301264cd408e40c381260712009c1cd051a10d449f81951c52040427b84e3029a3c9c0cd819d1ad63c6416b8013131e36fa009cd6b012603ec21a8f1d022e031400082a701b6030c009876b08321ddc794835906fa091477e800725a23a82062c2471a8e3bf419c8ec8802700dc6b580930446013406281870ed6004c3aa81411dfa092c123823d1e5206e43da8ec8851b0654714810109ee3c742718f271e421054230819b1ad63b042dd8f1b10764cb42638f248203053409981951c520a346868091021236fc8db81011e4e066c6b580d7056d0b5e793845f08d22c1c78e42b7888a100c2a88532851b1434555422f832a38a2114cefd045e08a4750427d846243fa0eac13d09da3c6c7948419006a01240ea8edf051a0f843fd87f50ffa1ffc16b88e90b6616d42ef845f1d9209f4035428d80923ca478d84ed027a075476f8507083200d414687ff1056145ca0b85e50e8e037c1e08e62851b075476f8419006a0b5c47485b30b6a17542ec845f1d92468413ed2c301ae35aa0eac419006a038411a87510e8e46843d787ff07c2175416b412da5f6343423b8f1d1e4e13c40248107025a1e140ea8efd033e090e19d8f1883ab0d640278f29000208d48c040eb826a04ec0118efd04860e1a04bd1ab04da025c0758e9904fa0a347508479255216fc15082e3056e3ca45ce8b771d923c6c78e81d526ee1d649154345a5f635aa13cc1c301ce036479092b31ad508de7918e6309c608dc792856d02fa38a404c851323961084790423789c63c8c2a482370a260d1487f42378822108400b8f2084533bf41148233046e3b2476f82791e510e1e11e8ec90112013c0008081076e00841a980071e320a8c2e1862d058626ec0cb91ab20720e94488863c85f7057417d853486cf13e423e435d8d0648021adc6831939) (ReplayFast.packedGroup 6 0x4dc22280171a1a024402f8e630af2056c07d88431f22424c08e803b00421dcc78c8efd0f160e8c19b816508b6170a00ac0151cc6017e00e8011018a38a484c8dbe802b056c21a801d005638a40028dfb002236fc09b909300763c640cf8d6b1e4e024c63e84e71e3a138c00a403b886a03ec0108005170d00ae7148011028236fa00ec43500220074118815b01f6008c0cc800706560d4c1e2401d803a138c0088dbf000a42446fd401d8022007421a823102b6481407d802300420664003832b0789007621a80051bf600ac90280fb00420072015c0a126c2343479380051bf600446df8103026e00ac01d8f1d0aa204743b98767260e30e46b5403b9cc600146fd80111ece36fa015ce63000a37ec0088dbf020613c47a59286802b10d40ad920501f6008c3658d5b217a138423a85ab05fa0854650401180223c840098e29002a10d40304015801e00143a490570806004c71480111e42003c00a800301423c9c791855f1e4a4d8468684d301f600146fd802b0fa201e40e084bd1e3a10dc0ea402b801e005400180131c52004479080a11e4e3c8c2af802b022e06d40c7879316824d8468680050e92065c0cc85cd015e29545848b8326820da4551402b8006004c714924b226100560e68002802700146fd810702c2004c4c780051bf601fc79140138f0e1f8c0098f230006004479080fb02a610d40118223000a37ec075800f25d61b2c37f80211dfa0d4419e833b06223b2478c852507461bcc04640138f0a20143c0878d000a37ec083800300223c8407d800f02a6141c09e80131ad600540158f250afe1d240cf80a11e32100c003803b00460d4c19d8efc80771b64001819f1e32141c00287491e4e3c6c0088f21001e37ec21b84291e523c7419d81eb007623a477e85b31d92117c2aa832706d63a842d783a50b3900ae3c080131ad61e3401592fb1a1900ae0028dfb020e02440154015800a37ec08392fb1a1a024400a8f250057060c0b3401580223c84217800301f600146fd857f025a12da009c0051bf6041c00180111e4203ec0a980930026017c06b80db1a1a3b7c05380151e3610bc8e5802323620434015875707cd00560088f210006054c0538f290f0200146fd80151d9200ec78e8429009e05e201dc5b503d5005600180111e4203ec0a980051bf601246a3823b08523c741e881eb002a16cc0e9821b05721412009c093000a37ec09e87850eda1e04083800300223c8407d815300923e8c15080131dbe029c79491a71d420904011842f08523c6c78e803b07a207ac17580150b663b240e9821a802700146fd813d0eda000c0088f2101f6054c024900d1d9214447948425046a469c9608ae91d423c6c7d78d0c8023003c0088e290026035400180f9000203b46b580f31a1a00d404b8f230842026c22f808308c63c7420380310102030c7d1900d0542086476440c38006004c0798d0d001e004471480d501f200040768d6b006a025c79184210136117c2318f1d22763c6c2278083080e0f3c3b587f90551026e0028dfb020e47043b5878326f24b4c11a82271e3a3ca404ccfdb1d91004e00980978996004429d407f8e9209d2009c07f001e025c0098f22812f1524050407f9e4610840028dfb027a0044714848b0006054c0248f25041601fc686803503061144071930f0ec21d944178755100e088c25280230a26146c27685e71e3a10b4794407f8006054c8f38011024602ec032c02905cd00460088f251e4e1584001848b001e02840cb8583039635ac2678f1b0836026c7138d0c8023003c2658f2300220284009c5651e4d00460028dfb0006132c791813d09a63c6c7538f270e9235aca1a80651a19003e00180130022003c89894351a1a00146fd8f23027a3c6c2718199032e3c9c27f85011ad61ae40328f2108520d041a1406581ae1594232861c8027004478d800f1e4610740028dfb1c523c9c39584e3001e3c8c0028dfb1c52041c79382750f0a13fc0088f1b083a04f40018153009215742b28f2108520d0c00b82231a1a31ac5748edf1ad60114225400f8006004c714800f032e35aa007c4cb1e4a004478d851f002638a40308f21089a106c00191311e4e138c232809b25aa343478e8099001d0186001913102a600146fd80fb00460d4c00ec19904863bf2009c4cb2929004626784d3000a3e54030400d8d561112001ce631e4e004c00184cb001a001c41e85391c4e1c14107862b01ea4542007c4f52736007a006c44500061474001800d099616242678f1b000a4e6c99293011ad6117c25680cd1e4a343441e92d6801b000c26585891e4a133c78d8e63018a3c9c0028dfb1e3a13c400e8e2926c23c940028dfb1cc604e4686883d11e2114c6e84003815a00143a48f231bf6398c7938139014213fc2728003001a3c8421484d3002e3c6c686841d01be188a006c0051bf63c8c3a481390c49000e7318f23088a00146fd813900923c9441e817d1c52026426c91cb084e3c8407384210a2620ac41887670efe09d4001800d209e4b7411182291ad605548954005801e0044056803f000a0282007c03f000a0044731800f25163a3c6df8ff91c5100fe0088e631e4e158c79285671e4615a47908435000a15740a884cb1b7e04fc26382831db21b2c0628e8f0266152c714802f08f61c3490e92e71e523bf43bc83df1e39)) (q (ReplayFast.packedGroup 6 0x37e2e085c281bb1b742a0406183fa018401140d986aa0d4c01140d792f2354c1518d5c803b00744f040d581e6153a064c03d13e5030e15a85c2801b11147c180070a820dc437d80c3076e0ebc1d1830b001a1c14a399399026205ea061c0c3018f0ef400240c3888a06b40d792fb0d56320446540a584de1a8204fc3250009026e0038066810f3c241458f0c806705d424484b4800700cc00182f5010e055c0228299087224dc29c40878732000c03f91c28067001c001853905ee1b6426c84dd024a0114058842f126d000e03f87e70732153400187d105d200cc1d880912009014e291851f008900ce03f8399073a000e001807f05d20e6401981af0a8218ac3188443094d00ce03f83b10d55000e03f84cb05e201bc17480030342069404f89272062001c33886d90a6e00cc04c8321080a021c2ff805326a60e148d684ff0b961bf2043c0070a92028404d84ff07f60112019c07f0a920bd417b8033053617fca1d83fb0141000e03f84cb0a920ba400180a1000e1f4404d84d5008a0a1c0438347076a0eec18e81b102e6120c29b8a6317aa3c4c6b38f1708d241c2043c5490006001c050806f155a1f4404383811359021e265854900de09a404d82f505ee02640d19417123213fa001c07f010e0eec001408780fe01bc26585ff0d2a1a4405282f105d24d4c9b582cf01ae0f1c2698007036251c4194814b00a60ac45328045082210a42e580d50c66021c06480c3111644542b381b71afe3d4c4468ed308d20aac06340c385d20bc403782cf0185035e03f85ff0d2a1a4405282e905e20ec4029837503c2001a06ac02b1a22030e18b80af16862a441568af880a717fc0298d28810b01bc1e5404d93921f9c310804d0a823e0c31582c90b922bdc6a492650222076a026d14d098601340b087e7144a28ac04289e2812b073c2c584b30962008203ec07d0b99024e08f8d7080fb2ca45a78a93122a2d12035c0e901c2346a033d14d13ad01362908066808727c401e8a2480770e44002403180620d5c04c806f079a066414e8ae6806301bc049947f21160d5c03780930e3e51fc25d804300de0d5c01d83cb0542024c35086d90e321bcc6fe80c507120c449c3914d0dfe0cc48f5937d006228ac7c181a3034a2b1c026836d04c20002026c3510fba1dd4026806b13320cf46cb406b97d6377a026c0011d1226646604031809a0e2403780930d421bfc8a6938706221b641ab804b0e3e1c6437982a10076010c062833121824df48f580a11bfa2cac20687971a4a28ac0408d51006206dc6578cc900d631d43a987e306a205a41b6406b9d860d443f0904f1e763b5a026c09300de0d5c38f947f098e14e2021c06f06ae0e0404986d90e3e012c38c86f3018a51fc1c4914d0976028435082a1066247ac9be8935162a278c57d8a4116120834057855319e500c615091eb0a5e1bcc6fe86ff012e270c10180d5095e03dc69e807d006200b420686131a9a14547348ac71fd900ee1508357070201bc04986a10db21c7c02587190de637f436d8b2b0a0e122c062947f07124e1c8a683b30686010c026803b09760cc201dc669054247ac47e803a809b28ac3ea81b501420a8406b87bf108621645dc8665041a01ec861804d0832268453c8b21175e2e0c04882530c8e0ab43eb85d3071e0a5c1f682af05a604ac2ba809500d6151421f40938702024c9c385d10be24534061849d0fd621748618a20812717c41c080d9229a012c46d806f06ae0a741e58393070217c437486690ba20374861809316fa12742a987ee81bb19a442c90011f22225c24e944d0e7103669c3914d0ba2035c42c90c31771035e7c8849d164103367668ee1054a35b2061d05f13c9024e2e885f1172101be17b82f501260bc4174806f26a6030a064ccb30c6a3b0a062c6b506f502462388d1680df024403f82f705ea024c03780970bfe0282061c0970e3d02fe03f81dc80c31b5403040a78472185a04dc52307f901de041807681330f1403f83c6812f14b4297802280df01bc2a4858d0e3d024e1dd800481230bdc87280210c0a16b203fc3bf000901861f283152849017e872928a80ab3124736404f8a3e0ffc5f2403ba2ce2c5201bc37f176900ae7818f330e023ce200ec03d0755004e97d8e35111e067c8ec888f0026001c192819b110d005e37a90e2802b10e46b44011817e4242002c0151e4600143a48dfb002236fc081813704ea1e043ba92f10b7a047200ac0051bf600446df8103002a157400b8e63018a4b1400a8017002215241024017839a00560028dfb1e4e00ac71480151e4200446df8103026e0074731815b006e001c08e90910ee61de427184f10ece3c742158535002e3bf419d833d1e323b240cf805503da35aa01bc15b000a37ec79380151e4200446df831113320b943bc84e309e23c742158535002e3bf42f0833d013100ae79380151e4200446df80051bf60074731815b032e06646b58f1901ba224478e842b006e001c188899905ca1de4271802b0a6900de0088dbf000a37ec00a8f211e4e007473181971ad603744488f1d0856066478c815b020604dc08e90930ef200ae19d80171df9007608180e70ad24b1408780a0802f00146fd80111b7e04dc01b8049009e1c540008f2901d2108c6964015802a150c21a801d005638a42458507000a37ec0088dbf0206) (q (ReplayFast.packedGroup 6 0x1ca085c3a1033d029604583ca812715247e9408d8792065c15a407d8ce6193c4a9859307f101ae03783a301a21b242f8909a80cb0c24a5f401383920734009807d018e0262009c4cb002650d429d40138026111412f807f00fa133c0a98065074a023402c903500d63d1c7b280930b99023603f843523ee12fc36484b680cb004c1de825f00fe01f426781530b8601949758435012e47dc22e8dad218200c4a17947f024e023425b802d049a15cc1034065899e01642b586db00ca3d1c186853b13b60d244f940658a7a063a009c07f002650d405d802709960192009c01300fb06644c74059814a0dca009c07d000e236c26784cb024614e47ca862b0c62111c224802500b22f8c2968439221e046c009810a823715140dc85cd027e04ac30681408217132c267807d11b615740038099064e03640708435094101f60e684cb000e0ecc267815300fe0844194825f042a50d40858fd30432025c03e845d0a723e54a3f84b5094101f629680a10a8a14e408d8f9500f908661088215286a133c0a985351c924bac21581ef1e8e3fcc0a042158766003410881b280fb47dc318826300f908460cb898e816302c421982c284170c9400342058606052207bd14d01ed01f68a6807c806f453401b403ba29a00ea021d14d008507f68a6862e83db453416341eba29a0bca0f4d14d286107668a681d883c745341d641e1a29a103a0eed14d049d02468a6809083b7453467441d5a29a2b2a05ad14d0169074e8a6938083a345347cc41cba29a25320e2d14d175d070e8a68b04838345345aa41bfa29a28a20ded14d14e906e68a68b4c836f45345b741a7a29a2e020cfd14d163906768a689b283374534510418fa29a28920c6d14d1455062e8a68ab8830f45345e04185a29a2aa20c1d14d157905ee8a68b8282f34534590416ba29a2dfa0b4d14d174d059e8a68b6a82cb453455a415da29a2dc20aad14d169d05368a68bbe8297453453c4149a29a2c620a3d14d176105068a68b28827f45345a4413ba29a28ca09cd14d14a104c68a68a40825b4534539412ba29a2cfa090d14d1435047e8a68b12823b45347cc8b82822f12a42424013832e004a087c567030904362a980fa820b1bd407541039e663cdc2b38e66820309ec1a840ff81b2026207dc39721963e4c42440598052016406c815705a103e61cf94710326318c1a98de7242503dea188bbe80b3008c06c805881eb06ac15d84a681db10dc07d802281d713f42008f8301cb05c400f40d78dea0dc2066c0d70199038e191916103c503860ae871521b1037e084863a81b71b640c540c98db21662061c2211195023e11a875480d727b4222401d803a03244f04059860e35d2005c005229a003457b800b07661cb43f382c68017002c0068e0d00160ecc1de8e2c8017001c025838b07020ecc3968059001615140ec400b801601640cb83b3000e0e240e4800d039a012c7568311077a138c03f81c70002015c03582a10586017c04780c3199e34d46fa803501c2194446c80090ed613fc704935f07ba383a061c33b1aca3c2c68290ab11b200d43b5878310da36e4269832909963c1474e8f09083a08b49bc408f80ae35c47818d111c0232dc04788d9046600d409d876b0f8a1f7c3aa800906a2143c799406b8016065c02b807f00020ecc003838903920034756838b07020c441de872d038e1cfc0488f031a22380479a8cb7006a01ac6e1812306424ccc265943f1e6635f479c406b89c6004202fc2c301d6426a02cc1cd00b1002e0e6800b00b30ecc3968007070200fe1c5804b1359002e1d981cd000e012c00681b30712072475686d906220ef403f85a30542034437383710a76150406586fb096a18ac31c8631000201ac1628fc720460cc40c684cb09a60b3417f80870aca0524994800b1d5100e62a98555152d00360cd819d00fe00e4161800d000e030a006c005032a25a40cd819d00fe00e4006838b0e860b0c0484039833a066c0ca807f038e00141de805900724a2c16d833123d600fc7e34039807208e48f5805f1f8d00e6002805900960e2c0ca89690db2071c0ce80e3077a00340cd807f0002037c19089c501220a84266833508fa0d9c2419023031a17e402b8f6f1d623c3c6c28e391eb2105c0a48039045a036c8b48fa281bf001402c8195077a032c198405f80be0d0a02cc1c7033a001407183bd001a066c0ca81cd00fe072404d805901da03d47e38d1f01ca04c406f8023042203a2072c0070806001c072844481eb01fc0cd819d032a00340e380e3007e03b600387e70b4d038e1d290730e5a038a075c5111ce503a63f6854081cb154c2a88f8313f9037e044805f2776446a02fc6fb01bd00fe78a8854801b03940ca805f039a00fc00680a081cf0f4c2a084490049039602f819d0131037e03b82868127154ca2d405f8126017c003807f033606741de809b00b20e347818dc306263a9494082c301bd038e7f38132812701fc0ca819b033a0ef402f800700b2026c186839104da00047818e2b1ae2370c189810501b63a948e9828f1a21017e0ce819b039a01fc0e48aab0a32110c02f86dd088a110c6d28f371ae23444798846513ee477202fcaab0886072428c862b039a06540ce80cb07121b641de819b00fe14ec06e849305b20ca426985b12516017c8c584830c12024c18781f1149d) (ReplayFast.packedGroup 6 0xcc64e867a804b04fc2a280070aa63fec33381e3087a206c44c80c1101e119c82c860b08d604b40a383e903fe1bcc0b48645106e115422c816508120f6c0558217044a0c241ec802502b202a201dc361031d00661d39073028e01e40b3816b029200641d28164803300641c7400380fe000c00e83770159003e04580988007022c00182f1061a00ea001c6d900060bdc045809924960364029805d085e137c007802080a7492c001809300a60082049c08b0132024c03f800321fe1112049c07f06ee0dbc2c5408b8762001200dc01b0cfe0be203ac5491f690116070802f813200741e5402d8016008200bc6b507960bb400b80768057126424a8140803b0ec403f801d0e5a1f441d292f3005e249c0498f6101de215a00ec07f076200ac0d681b1003a00bc1dd802d0006238439f403f8c66043c68a402b803a00fc1d8807f0056011474785ff0342077a035cf6f0ace3dd2027ce5d1cf235f4740404580560074001802d82e60082015c01d005e00fc1d8807f035e00b40a885ff00560ba43488695094e00fc03f85ff08e61502015c02b14cd00be1c1804e805b01fc1d881af003a0114099928b005e00b4013811100ea0e0c035407580fe0ec40d7801d00ea2c449d480b9011501d607783bb076201fc052833f01a501ae170806b00e9022e465802080d72c44027c26500410116077803f003a01fc174804510ae19c425485a90bfd00fe00e80a0805703447b0401d8762007403f81ad00560b84027803e805700741d8807f00563e54493402b811601fc00e802b0762132c27f946f0bfe2cb40d8402b812a09a4045801d07760ec403f84450362249c186800701de3e54531838900d6132c124802a81170ec403f80a7232e022c1868a63200a1112053c01d076201fc0d6408b8762007403f808b018a029c6f381b0814f0eec1d8823b0e7d022e1dd807f003a057a027c01d077601fc053815f0762007403f80a70db2013c04540c58a3e097427f404f8a3e013c7e2942907e5029e04a82e9070200748cb807f0652036c37d81250116147c27f8427085a10a49bd85ff170a09a445b8af4807f1f9c13f401d803a15042248f83076200fc03f812f035e03bc06982e90116369428f85fe803b00fc1d8807f232e04bc00e8003000e0e240538d290bfe14dc07e8d790926355425f40a7800e1b640b881a109ee484c29f8225003e470c26383d8803b0ec41868095003a002402989e0803b0c3403f8d29020614dc2d382e90116355400e40958776439201fc07f012a0eec22280a1000e51c401f409783b609a204ac3b10e5a0282049c4c30fa23d84067407d801601de00a80478fce008201cc2b500723fcc5504015808e004c00381c9014e003400a80c70e7d011e02381c9039a39247c1819703dd011e0638013000e0ee40e481cd0f2e01f403b8047240a39242158095069e024a04ac19907660d7a049c1c900fe02547f98092808f07240038013014e00540238096814f031c0ad83b306fa1782023c0070026031c67e800d008e065c03280e6808f0734063807f0026028400681c90f2e01f403b800719fa083c26383b902b606cc0b0816d02e20b04148804705121bcc062831f014e095c12c40a7814e154c2aa8039143a2bfa053c0cd12fa0e5c1cd407783920034003801300fe031c1d18077002a0b0c0cb809719fa01940744015818e056c00a80c5014e08e44c940c5818a0cc203bc1cd240a10c40ad90d91c920e8c003801300fe031c086821d00ee48cc35c8331065e456c1c488cf2312065c345410d839a4814215815b21b20e8c03e800700fe0b0c9bf81970dfa0dc203ec3a70cfa056c03f81cd03921e5c02c800d000e0e9c00980c726da01f4724834f1bd101f6003853d074e07340e487970142004c063815b02de4db49028e4921b210c4215834f00fa02560cb87db01a501f6006807f00fa154415a8a9a81270ad416f407d819a0afc76a8d831c1a374c7ba8c3f1eca3d5c115813703cd01be1ab800680db15743a288da80430084201406b80060be2010c06b031a01b4021902100424a842e14021a7060082036c06f004201ac32782f100da01f4a3c812704b612aa03ec19b09c607f424781630b8500f608d81be804300f4010806f80d607b201ec365031e01bc7d9803c80430084037c19d20421114035810d031900860e7806f00fa12c42598021079a09fc01894b30b8501f603786a100ce073c384858a80db1bcc033406b80f2123c1d3809320e6066c3e8936d031e0fbc33184450aa206fc28584f280cf0254810806f024e01ac20189c900ce193c4a9817700fa1f4c87e8d07074652c2033c095024e408403584031392019c31f8121270e06341cb819d04fe0e8c139406ba70e06341cb84450aa601b403387e50ba217c40cd8c251132217443e806b091d01b631f8121270e06341cb831108121b2c036819d291e09dc03e4127a70e063437484452042170c0188067009a100c2a9890a812b14a404a93fc823704643f3902080e706f40df8073000e046c16a8abb0cb65144925839a82370014136810b00e6001c1c088c300020eec03f8e6702363cd40938dab05dd049e7329005099615240818268823706240be8d11232e38aa085c3b1000101ce085836304da1a0c03986f703b901ce08583630316094416a864304da1a0c0ee83950cbe)))) (q (q (ReplayFast.packedGroup 6 0x4c0148017008a0284291851f01f1005e01383e3002d00a66948027000e005c00980451f724dac0458192804f001c009883d004e0e0402240279a52004c41e80090142470c5ca8042803b4b840174017911e001409f808b1b55004e00b80070db217b400386d900da0074013832500261c6c379871f02a64a2c01c86ff0052482c037802b1e9e381c7198f5f020e04f2037c35d01d900a601c8f82803b009c0368007064a0072013c027005200e4465401d827e0072014c07d00de01b409f808b002e001c38f800d06621b6438d8bd90e7d009e00b800700da009c03e80f3077a0cc41478fcd00521c7c64d808c804f005c00386d9012e009c0a78330804f00e4036828f14ee022c0d481510266009c05e4097800e1b6404b80ab09bd025e01c806d012e1c7c1dd8d08812f005c003806d0b1e0cc4147801d811600ba00bc00700da0c6c00e813f0116005a02ac481038100e6036813f0116001c1ab806d230a04fc00e80971392005c1e580a1066201f40ca81c9038e065c02a871f16360b0c71d8c9b01da120401c409780da011c04b806d25c2007404c8543014e008436c871f07460f2c0a981c9032e02c426c40a78132025c03680a70de6240c01083290642150c18c40a7a2ee008204cc02100da012c0368021003a4a2c970809701320ecc8bf9179110e01b497080970e3e4a2c29b873f1c763f6ca1f80750cde047204cc13f25c2022c1e5409780da14840099275003a04fc045879501b5019e033862680db01b404b807f033200b4045409780de0262046c2030c020d0a036c06f001d016e21784de809301748d4833b03e101162f78096808718442ff402b805603f200cc07d0fce0064265804300423e0c71380cb28e60d9c1654043807a232c00cc06d0916132c26380a90596389c0218e8f0031010e01e839d003a04fc046808b0089006672487e7004200f4245801901ea008401e8685069e463a00cc00319920b2c021848b05424f541d180190092016c2b480010006122c11980f5014e38fc7ed8e4c81eb000c070805c80b7016c3428e4b132e08cc73e80e103c90126150848b000633e466480490b2e234420d91130c0d01266648569022a012200cc003059604d400c40498542122c0018cf9009203d208ac4111cce106c17d8de30676394207ac00322260002054c7e70042131c2648171099614dc03682b3015101262b480490396377c2aa813681cb13e427b949b01c902a6010848b03f600f4245801d027e002402e93a70d0a01a401783010346463a034c32300d101b6021806d04d20d2c0ed406d891601f401e84cb098e132405485411f06001c050862b0c7218c411280cb0a3e00248c584f9022a03d4073811300da04b430740a9808614dc134902b03b5023666c805c80cf125432d81c328a204e2026c3eb1c85010e03c85ef005602e2020c07f07520e4c021830514b6453c1c0826712e2023402040478702010e003803d808600f43f38066808702e401ec04700860634026803c808742d4021407580ea06ec70284eb1ea501b61228ebc804b406403681730049029e72c8de11ca613c40a240238152029c01141478b6e35320a2cd9b00223782080c233020104f609e92d3082e13b48d14141814611cc7dd413f87120e0c010413b875e001204dcde51c1a159c70440938e1215aa016c5410a1a3622010c007004201340038021000a00b404d827f0986019c09d85c327060e8c3a28445001200bc04985fe8277408415085a710ea3ff444e813b00cf07b4033802082773fdc0c6409383ea51ec04940678dea019a09bc48d092224bc8894131823204c2039c073026e04641cd82d50261022e1cf83a301160e9c1c98001026e04ec16a9481073504ee7fb88951f2204c424e813a826f052c16a818280eb0fa45b492070375006e341801a80b31a0c03a401980b20062033c067003100ce341803280c3018400c4085810a006206ec0dd0031017e02f8018825f0a7c00c403180620062021c6830085014e02980188007000c00c412d83f20062095c5950031049e341849282431c1c00c40bf817e006208dc68302e9027604e8018822f0c5400c41138d3a0062088c6831b49043e6d38018821b346400c4105a1ee006207ec68303a903de5af801881df1a0c6ca40e98d06410206bd09b0031034e14e8018819f51fc00c40cd8d061c8a063d33100310316137801881731f4400c40b5a8ea0062056c68324ed02ae3418c92815317d400c40a78be60062052c5f100310256327801881271a0c25e407b8d06182202ec6a100310106925804080a718dc08b403b828a2cd2007c00f079900960e6852b004100660c780250032001c36c803b029a492c05a81e90dd205241028a2301ae17b40b08307052a059410481670cce4cf439d403b80321b6401283a10df242fc301850302920814089816503a605840b883071d061fac42e803b0cea25ca01dc1650032051c801820d00f63b341f49484804b063c2608019004a42fc0b2825500f2059c33586f906c6001c1b8816103a621443f587c310ba452c0a3820d00f611a4157402589820d8c00c814d004a21342aa8167031e001c07b8a230a420412012c06d031d006600c924b000e063a00cc16b0dde052400c814d01ee0e5c511803b109a154c0c7802502ce3e0c22181611f520594068867f065a) (ReplayFast.packedGroup 6 0x1c00584cb001e10d4002813f2772008400b8ccf0022138c72482cb01b212dc68289df067a0d3c67a4011999a00446674017800a04fc00b40159db2131c072400f801e001c00481710016008400a800d0002000c36c804300ba00bc2b7843b03460e8c09082dd0036006422e8709014a02cc03184c72935006600c8ed08037001c01781a30a4202a4768400f8012002c0108015001a001400080030db20c6c02e856f080a038426386fb00d1002e0108009002a001409f800100061b6418880070016003c1d783a3034a0af469485ff23d614dc9b0812b025e32bc085863300ae00d4027803f005201ac26985671e8a3aac0138530801f0024003800d000a007400d80090042007c0d880f10db2003c02d80d8803f00840058007000a068400f80230636003a011c001000603dc01086d9080a238c06b400f8012003a00fc00700420024005816d001a00bca2381d722c1006e00485ff0029002e0038009002a0014010800b0342000400381a5004a000c2ff843b01e20d5406480d9052610a40154015801200340028021008a012c050400b8012001409f800700164ee400d83af034634c48c7809b007e0054014401b8002000c9ae801b0002000c15a401b80120004010802503c100562b380711e11002e2ff80098002008400580150012073400d401783b2005c05781bc80130d5c004401b800202e400f800b00ee001c0cc802100360224019401f805a001c0ca8001000602e401086d9077a0ecc03e8171001607240e3819700be00cc044801f2736111c011873f09be0b74087814700b9008e223800101720ca426980db07b21bf42e280230499007e0e381c90016000400180b90042001c0ac81f3003e1bf40118213049900ce0038197001606540da8045006600041a180bf00a601d40d385cd038226bc0bd40338a8a0762016c0210db200040e481c7022e0184063402b800213fc05a86fc80530084194800725c200040858d290c663db478688f509a600d401d841d1e9100961ab8084802704044e3400f805e00362958360800f00340008007012a3c5409f810527760352006c007002604fc48f4007800e003400089c906ae003c00a8008801f004c367400d801e001400983bd076600940c882d9001a0cec0bf4025a362003e00080030052003c0148025235600040018005002602740d58047008a0174061870f1b1a06042b484391db22c1c26384e3050100a69be80259196004e80c8007013e000400981c900063e0c06e401380260e8c01740178dfe076405781310295004e00380170dfe004c00080030a76132c09184d3004a150407385a303ae050409680830102183c0894025800e25a437f8001017207840488045018200940bd850b1f0615040ae8155028215442468f5a804b1b8c00389690dfe011400080b90cd21abc44c84671f0607440f590ef03b1005e00980010172001c4b4853b0996049401280010172005c0144025800200c40124029800207840c280430e3e03c406240178002000c1d180d1078602140db813f008a061c0cf855501f606f2009c0010172001c4b481af18ba0e8c4e48013002e00960c38935033d005e29d8c5d035604a408481af07260e8c00984d30996005c08c83030002001c4e480b912d2039c0eb812d006e07142ea86a8802f14ec269800712d200044e480130dc602e426581790d5e226442e80e703ae04b401b9397023d004e00389690002272405c81e0801f0434492400981a61c7a000c0250012000400283bd07660e948a592f3001e0d7410f800d0e7d003e009800500120ef400080b70742011404383b3074a452c03f800d009250fc39f40018012005c007819702220004a1a803300fe04fc6774001802e044400781730026002403f80012622046c3378072804f34741388eaa801f003c00bc0070026002400b807f00160034013808b03663e0c01580a300520f5a015c0170a8100a62a082250dfa019491980e6804f04fc004807f005a005e004807d0012005c00580a0802f005c00481990082080200bc009032e06640ca8013008a009c00b807f001608040158e071eca3d7c0148dcd000a0cec10580868057000424a802b085a0132013c07d0011005e0048197032a009c00b8ff309fe00ae03a8054804f00240cc80070037072407f4017802601140048199032a0ef4043801700fe0d0c09f8049047e019c768401780260114004819725ee06640ca80070db2004c94a807f0cee005c20083d50dfa02b4064807b0092021a00bc0090016102a004c0510012004c0228017003617fc02180191b19006e004800f82221502004c013008a003c0d2801b001217fc08180270121006e00780d10012004c02293110bfd003e00780170026011400485ff0056134c9b085370042068c94581d7024e03ac22086b909f605649d9848926ce00bc1a980e3109e0f24939801a801f06c4045813b027e003a015c013008a002413e802b036204fc045402b804200240098017008a1b642ff9361007e39e401581d71b46050c6a28633006a07dc02b931109be117c07580e900b24c1c27d80cd00021dac434808f1d0100ae0098009008a17fc9b0803f1cf2368c68a802901360d6c97e402989d60042004c017099600a4009801700320e748c9800901dd00a6009817101760b2c0048004804f01e42d24017800e)) (q (ReplayFast.packedGroup 2 0xc4400386ff004a0d5c01881a3034a32bc0098093019e14e2009c001174a2b1c0094011800a04fc003800f277200240b8800b0042000400183110a6e132c00886ff004a0d5c01881a307460694563826b195e04ac3f286f31bfa042c0808d65190a3412008c00b001e10d4004800d0042001c00a8009001a) (q (ReplayFast.packedGroup 1 0x84003800d0016003c9dc8011238604fc00393b90006083c183816d0db20ca45ca815701be4ccc7ca83190f2e349404081b10746087a001c0010006) (ReplayFast.packedGroup 0 0x1e8051000202e4002813f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32148 : (runProg 6 (evenMask 217) (s32148,get4 s32148 0) p32148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h62 h64 h78 h79 h91 h96 h102 h106 h109 h111 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s32148 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z911,(R Z4871 u78 78),Z911,Z911⟩,⟨Z1802,(R (R Z6166 u64 64) u128 128),Z1802,Z1802⟩,⟨Z2706,(R (R Z7264 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z169 68),Z3858,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1110,Z5224,Z1110,Z1110⟩,⟨(R Z2025 u111 111),(R Z6546 u30 30),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2857,(R (R Z7488 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z387,Z4303,Z387,Z387⟩,⟨(R u57 Z1245 57),Z5535,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2238 u105 105) u111 111),Z6835,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3072,(R Z7702 u111 111),Z3072,Z3072⟩⟩,⟨⟨Z659,Z4683,Z659,Z659⟩,⟨(R u96 Z1527 96),(R Z5814 u62 62),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2498,(R (R Z7033 u64 64) u128 128),Z2498,Z2498⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R (R Z4896 u62 62) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),Z6294,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),Z7334,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3966 u62 62),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,Z5267,Z1129,Z1129⟩,⟨Z2053,Z6674,Z2053,Z2053⟩,⟨(R Z2910 u128 128),(R (R (R Z7530 u30 30) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4494 u102 102),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1320,(R Z5586 u62 62),Z1320,Z1320⟩,⟨(R u106 Z2271 106),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3104 u128 128),(R (R (R Z7758 u30 30) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4729 u62 62),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1583 96),(R Z5852 u62 62),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2582,Z7077,Z2582,Z2582⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5113 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z6358,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,(R Z4046 u78 78),Z281,Z281⟩,⟨Z1173,(R Z5338 u62 62),Z1173,Z1173⟩,⟨(R u57 Z2097 57),Z6734,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2948 57),Z7586,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4540,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u27 Z1363 27),(R Z5698 u102 102),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z6935,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7807 u64 64) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4777 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),(R Z5872 u62 62),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2648,Z7139,Z2648,Z2648⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3795,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),Z5178,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1982,(R Z6454 u30 30),Z1982,Z1982⟩,⟨(R u53 Z2817 53),(R (R Z7450 u30 30) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4186,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),Z5408,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6787,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u57 Z3002 57),(R Z7657 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z599,(R Z4615 u62 62),Z599,Z599⟩,⟨(R Z1444 u91 91),Z5739,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2456,(R (R Z6981 u64 64) u128 128),Z2456,Z2456⟩,⟨Z3375,(R Z7837 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),(R Z4822 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1736 u42 42),(R (R Z6026 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2677,Z7191,Z2677,Z2677⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,(R Z4883 u78 78),Z916,Z916⟩,⟨Z1814,Z6190,Z1814,Z1814⟩,⟨Z2713,(R (R Z7286 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z173 68),Z3862,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,(R Z5233 u62 62),Z1116,Z1116⟩,⟨(R Z2029 u111 111),Z6594,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2880 u64 64),(R (R Z7500 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4380,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5557 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,(R Z6844 u30 30),Z2247,Z2247⟩,⟨Z3086,(R (R Z7726 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z667,Z4699,Z667,Z667⟩,⟨(R u96 Z1537 96),Z5840,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2504 u111 111) u128 128),Z7042,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R (R Z4901 u62 62) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R Z6310 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,(R (R Z4004 u78 78) u102 102),Z225,Z225⟩,⟨Z1143,(R Z5296 u62 62),Z1143,Z1143⟩,⟨Z2062,(R Z6702 u111 111),Z2062,Z2062⟩,⟨(R u57 Z2920 57),(R (R Z7556 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,(R (R Z4506 u62 62) u102 102),Z493,Z493⟩,⟨Z1331,(R (R Z5661 u62 62) u102 102),Z1331,Z1331⟩,⟨(R u106 Z2280 106),Z6892,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R (R Z7768 u30 30) u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4754 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u79 Z1593 79),Z5859,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2607,(R (R Z7106 u64 64) u128 128),Z2607,Z2607⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5132 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6377,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2763 53),Z7430,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4134,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1179,(R (R Z5361 u62 62) u102 102),Z1179,Z1179⟩,⟨(R u106 Z2174 106),Z6740,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2974 121),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4545 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1397 27),(R (R Z5703 u62 62) u102 102),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6953,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3331,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4781 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5966,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2661,(R (R Z7157 u64 64) u128 128),Z2661,Z2661⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z5182,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z6478,Z1995,Z1995⟩,⟨(R u53 Z2821 53),Z7461,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4234,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1217 96),Z5412,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2194,Z6797,Z2194,Z2194⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7666 u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4656,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R Z1471 u30 30),Z5747,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2463,(R Z6999 u30 30),Z2463,Z2463⟩,⟨Z3384,(R (R Z7845 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z882,(R (R Z4842 u78 78) u102 102),Z882,Z882⟩,⟨Z1765,Z6074,Z1765,Z1765⟩,⟨Z2690,Z7221,Z2690,Z2690⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z944,(R (R Z4887 u62 62) u78 78),Z944,Z944⟩,⟨Z1818,Z6214,Z1818,Z1818⟩,⟨Z2717,Z7295,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z180 1),Z3880,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1120,(R Z5255 u102 102),Z1120,Z1120⟩,⟨Z2035,Z6638,Z2035,Z2035⟩,⟨Z2895,(R (R Z7511 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z427 65),Z4406,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5571,Z1288,Z1288⟩,⟨(R Z2263 u42 42),(R (R Z6855 u64 64) u128 128),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3093,(R Z7733 u30 30),Z3093,Z3093⟩⟩,⟨⟨(R Z676 u30 30),Z4708,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1551 u78 78),Z5844,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7058 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),Z5070,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z6326,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R Z7385 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z249,(R Z4024 u78 78),Z249,Z249⟩,⟨Z1156,(R Z5305 u62 62),Z1156,Z1156⟩,⟨Z2073,Z6718,Z2073,Z2073⟩,⟨(R u121 Z2930 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4518,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1338,(R (R Z5678 u62 62) u102 102),Z1338,Z1338⟩,⟨Z2285,Z6904,Z2285,Z2285⟩,⟨Z3211,(R (R Z7786 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4765 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u96 Z1634 96),(R Z5864 u62 62),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2611,(R (R Z7117 u64 64) u128 128),Z2611,Z2611⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5146 u62 62),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1939,(R (R Z6398 u64 64) u128 128),Z1939,Z1939⟩,⟨(R u117 Z2784 117),Z7436,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z327 79),Z4166,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1183,Z5399,Z1183,Z1183⟩,⟨(R u106 Z2178 106),Z6767,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7622 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4552,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1420 u32 32),Z5718,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2406,Z6964,Z2406,Z2406⟩,⟨Z3351,(R Z7824 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4787 u78 78) u102 102),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u1 Z1663 1),Z5986,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R (R Z7169 u64 64) u128 128),Z2666,Z2666⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,Z5186,Z1088,Z1088⟩,⟨Z2004,(R (R Z6491 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u117 Z2835 117),Z7472,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4246 u62 62),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1223 96),(R Z5417 u62 62),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2207,Z6809,Z2207,Z2207⟩,⟨(R u121 Z3026 121),(R (R Z7681 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z4664,(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨Z1479,(R Z5752 u62 62),Z1479,Z1479⟩,⟨Z2472,(R (R Z7008 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3390,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z891,(R (R (R Z4847 u62 62) u78 78) u102 102),Z891,Z891⟩,⟨Z1787,(R (R Z6098 u64 64) u128 128),Z1787,Z1787⟩,⟨Z2697,Z7242,Z2697,Z2697⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u91 91),(R Z4891 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),(R Z6254 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z7320,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3884,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,Z5261,Z1125,Z1125⟩,⟨Z2044,(R Z6662 u111 111),Z2044,Z2044⟩,⟨(R Z2906 u128 128),Z7518,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z446,(R Z4470 u102 102),Z446,Z446⟩,⟨(R Z1313 u30 30),(R Z5582 u62 62),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2267,(R Z6871 u111 111),Z2267,Z2267⟩,⟨(R Z3100 u128 128),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4722 u62 62),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1568,(R Z5848 u62 62),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7070,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3753,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R Z5086 u62 62),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z6342,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4041 u62 62) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1162,(R Z5310 u62 62),Z1162,Z1162⟩,⟨(R Z2079 u102 102),(R (R Z6730 u64 64) u128 128),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2938 121),Z7576,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4530,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1346 27),(R Z5692 u102 102),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z6923,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨(R Z3235 u64 64),(R (R Z7796 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z773,(R Z4770 u78 78),Z773,Z773⟩,⟨(R u96 Z1640 96),(R Z5868 u62 62),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2635,(R (R Z7127 u64 64) u128 128),Z2635,Z2635⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3786,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1043 53),Z5174,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1948,Z6422,Z1948,Z1948⟩,⟨(R u53 Z2807 53),(R Z7441 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4178,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1195,Z5403,Z1195,Z1195⟩,⟨(R u106 (R Z2183 u105 105) 106),(R (R Z6778 u64 64) u128 128),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7639,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4604,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1435,Z5733,Z1435,Z1435⟩,⟨(R (R Z2423 u15 15) u45 45),(R Z6972 u30 30),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3357,(R (R Z7832 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),(R Z4798 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1706 u105 105),Z6006,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2670,Z7175,Z2670,Z2670⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3832,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,(R Z5192 u62 62),Z1103,Z1103⟩,⟨Z2013,(R Z6534 u30 30),Z2013,Z2013⟩,⟨(R u117 Z2845 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4290,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1231,(R Z5529 u102 102),Z1231,Z1231⟩,⟨Z2225,Z6823,Z2225,Z2225⟩,⟨(R u121 Z3037 121),(R Z7688 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z653,Z4672,Z653,Z653⟩,⟨(R Z1496 u125 125),(R Z5805 u62 62),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2480 u64 64),Z7020,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3417⟩,⟨⟨Z899,(R Z4856 u78 78),Z899,Z899⟩,⟨Z1792,(R Z6130 u30 30),Z1792,Z1792⟩,⟨Z2701,(R Z7251 u30 30),Z2701,Z2701⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,(R Z4873 u78 78),Z913,Z913⟩,⟨Z1805,Z6174,Z1805,Z1805⟩,⟨Z2707,(R (R Z7271 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z170 68),Z3859,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,Z5228,Z1113,Z1113⟩,⟨Z2026,(R Z6550 u30 30),Z2026,Z2026⟩,⟨Z2859,(R Z7491 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),(R Z4306 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5538,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2239 u105 105),(R Z6836 u111 111),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3073 u64 64),(R (R Z7704 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z661,(R Z4686 u62 62),Z661,Z661⟩,⟨(R u96 Z1528 96),(R Z5816 u62 62),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R (R Z7035 u64 64) u111 111) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R Z4898 u78 78),Z970,Z970⟩,⟨(R u4 Z1837 4),Z6298,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3984 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,(R Z5283 u62 62),Z1134,Z1134⟩,⟨Z2055,(R Z6678 u111 111),Z2055,Z2055⟩,⟨(R Z2911 u128 128),Z7533,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4498 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1325,(R Z5654 u102 102),Z1325,Z1325⟩,⟨(R u106 Z2272 106),(R (R Z6883 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4730 u62 62),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5855 u62 62),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2585,(R (R Z7081 u64 64) u128 128),Z2585,Z2585⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z5114,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6362 u30 30),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2757 53),Z7423,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4048 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1176,Z5339,Z1176,Z1176⟩,⟨(R u57 Z2099 57),Z6736,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2950 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4542,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u27 Z1364 27),(R Z5699 u102 102),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2348,Z6940,Z2348,Z2348⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7810,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4778 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1653 96),Z5954,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2649,(R (R Z7144 u64 64) u128 128),Z2649,Z2649⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3797,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),Z5179,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,Z6466,Z1984,Z1984⟩,⟨(R u53 Z2818 53),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4206 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1212,Z5409,Z1212,Z1212⟩,⟨Z2189,(R (R Z6792 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7659 u64 64) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z605,(R Z4616 u62 62),Z605,Z605⟩,⟨Z1447,(R Z5741 u62 62),Z1447,Z1447⟩,⟨Z2458,Z6990,Z2458,Z2458⟩,⟨Z3376,(R (R Z7839 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z859,(R (R Z4824 u62 62) u78 78),Z859,Z859⟩,⟨(R u106 Z1746 106),Z6042,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2680,Z7194,Z2680,Z2680⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3671,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,(R Z4884 u78 78),Z917,Z917⟩,⟨Z1815,(R Z6194 u30 30),Z1815,Z1815⟩,⟨Z2714,(R (R Z7289 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u68 Z174 68),Z3866,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,Z5234,Z1117,Z1117⟩,⟨Z2030,(R (R Z6598 u64 64) u128 128),Z2030,Z2030⟩,⟨(R Z2881 u64 64),Z7501,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4396,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5568,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,(R (R Z6845 u30 30) u111 111),Z2248,Z2248⟩,⟨Z3087,(R (R Z7729 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z670,(R Z4702 u62 62),Z670,Z670⟩,⟨(R u96 Z1539 96),(R Z5841 u62 62),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7052 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R Z4903 u62 62) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z6314,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,(R Z4008 u78 78),Z228,Z228⟩,⟨Z1146,Z5297,Z1146,Z1146⟩,⟨Z2064,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2064,Z2064⟩,⟨(R u57 Z2922 57),(R (R Z7560 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4508 u62 62) u102 102),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1335,(R Z5662 u102 102),Z1335,Z1335⟩,⟨(R u106 Z2281 106),Z6899,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7779 u111 111),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4756 u78 78) u102 102),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u79 Z1595 79),(R Z5860 u62 62),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2608,Z7109,Z2608,Z2608⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5136 u62 62) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1931,Z6378,Z1931,Z1931⟩,⟨(R u117 Z2780 117),(R Z7431 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4146,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1180,Z5366,Z1180,Z1180⟩,⟨(R u106 Z2175 106),Z6742,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7599,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4546 u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1398 27),(R Z5704 u102 102),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u109 Z2377 109),Z6957,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3335,(R (R Z7817 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4782 u62 62) u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5970,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2662,(R Z7160 u111 111),Z2662,Z2662⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3808,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1070,Z5183,Z1070,Z1070⟩,⟨Z1998,(R Z6482 u111 111),Z1998,Z1998⟩,⟨(R u53 Z2822 53),(R Z7465 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4238,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),(R Z5413 u62 62),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2196,Z6798,Z2196,Z2196⟩,⟨(R u57 Z3013 57),Z7671,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4658,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1472 u30 30),(R Z5748 u62 62),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2465,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2465,Z2465⟩,⟨Z3385,(R Z7846 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z885,(R (R Z4843 u78 78) u102 102),Z885,Z885⟩,⟨Z1777,Z6078,Z1777,Z1777⟩,⟨Z2692,(R (R Z7226 u64 64) u128 128),Z2692,Z2692⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3680,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z947,(R Z4888 u78 78),Z947,Z947⟩,⟨(R u4 Z1822 4),(R Z6222 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2718,(R Z7297 u30 30),Z2718,Z2718⟩⟩,⟨⟨(R u1 Z186 1),Z3881,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1122,(R (R Z5256 u62 62) u102 102),Z1122,Z1122⟩,⟨Z2036,(R Z6642 u111 111),Z2036,Z2036⟩,⟨Z2897,(R Z7512 u30 30),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),Z4411,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,(R Z5575 u62 62),Z1302,Z1302⟩,⟨(R Z2264 u42 42),(R Z6860 u111 111),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3094,(R Z7734 u30 30),Z3094,Z3094⟩⟩,⟨⟨(R Z677 u30 30),(R Z4714 u62 62),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1553,(R Z5845 u62 62),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7062,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z5071 u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z6330,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z250,(R Z4032 u78 78),Z250,Z250⟩,⟨Z1158,Z5306,Z1158,Z1158⟩,⟨Z2076,Z6719,Z2076,Z2076⟩,⟨(R u121 Z2932 121),Z7567,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4520,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1339,(R Z5687 u102 102),Z1339,Z1339⟩,⟨Z2287,Z6910,Z2287,Z2287⟩,⟨(R Z3232 u64 64),(R (R Z7790 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4766 u62 62) u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u96 Z1635 96),Z5865,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2613,Z7123,Z2613,Z2613⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z5162,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1942,Z6406,Z1942,Z1942⟩,⟨(R u117 Z2786 117),Z7437,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z330,Z4168,Z330,Z330⟩,⟨Z1185,Z5400,Z1185,Z1185⟩,⟨(R u106 Z2180 106),Z6768,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2979 121),(R (R Z7626 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4594,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1431 96),Z5721,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2407,(R Z6968 u111 111),Z2407,Z2407⟩,⟨Z3352,(R (R Z7826 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z811,(R Z4792 u78 78),Z811,Z811⟩,⟨(R u1 Z1668 1),(R Z5990 u30 30),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2667,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2667,Z2667⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3828,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1098 u30 30),(R Z5188 u62 62),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2007,(R Z6494 u30 30),Z2007,Z2007⟩,⟨(R u117 Z2836 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4248 u62 62),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1224,(R Z5521 u102 102),Z1224,Z1224⟩,⟨Z2210,(R Z6815 u111 111),Z2210,Z2210⟩,⟨(R u121 Z3027 121),(R (R Z7684 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R Z4665 u62 62),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨Z1481,Z5798,Z1481,Z1481⟩,⟨(R Z2475 u64 64),Z7009,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3412,(R (R Z7851 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z892,(R (R Z4848 u78 78) u102 102),Z892,Z892⟩,⟨Z1788,Z6106,Z1788,Z1788⟩,⟨Z2698,Z7246,Z2698,Z2698⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R (R Z4892 u62 62) u78 78),Z966,Z966⟩,⟨(R u4 Z1831 4),Z6270,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),Z7321,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3885,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,Z5264,Z1126,Z1126⟩,⟨Z2045,Z6666,Z2045,Z2045⟩,⟨(R Z2907 u128 128),Z7520,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z461,(R Z4472 u102 102),Z461,Z461⟩,⟨Z1315,Z5583,Z1315,Z1315⟩,⟨(R Z2268 u42 42),(R (R Z6873 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3101 u128 128),(R (R (R Z7747 u30 30) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4724 u62 62),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u27 Z1571 27),Z5849,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2560,Z7071,Z2560,Z2560⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3754,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z5106,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R (R Z6346 u64 64) u128 128),Z1871,Z1871⟩,⟨(R (R u117 Z2752 117) u125 125),Z7399,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4042 u62 62) u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1163,Z5311,Z1163,Z1163⟩,⟨(R Z2080 u102 102),Z6731,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2943 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4534,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u27 Z1347 27),(R Z5693 u102 102),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R Z6931 u64 64) u128 128),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨Z3237,(R (R Z7802 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4772 u78 78) u102 102),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1643 96),(R Z5869 u62 62),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2639,(R Z7133 u30 30),Z2639,Z2639⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3787,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),Z5175,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1949,Z6430,Z1949,Z1949⟩,⟨(R u53 Z2808 53),Z7442,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4181 u62 62),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),Z5404,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6781,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z2999,Z7641,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),Z4612,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,Z5734,Z1436,Z1436⟩,⟨(R Z2426 u15 15),Z6976,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3359,(R Z7834 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4814 u78 78) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z6014,Z1712,Z1712⟩,⟨Z2671,(R (R Z7187 u64 64) u128 128),Z2671,Z2671⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1104,Z5205,Z1104,Z1104⟩,⟨Z2016,(R Z6538 u30 30),Z2016,Z2016⟩,⟨(R u117 Z2846 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4291,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,(R (R Z5530 u62 62) u102 102),Z1235,Z1235⟩,⟨Z2235,Z6825,Z2235,Z2235⟩,⟨(R u121 Z3039 121),(R Z7691 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z654,Z4674,Z654,Z654⟩,⟨(R Z1497 u125 125),Z5806,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2491,(R (R Z7021 u64 64) u128 128),Z2491,Z2491⟩,Z3418⟩,⟨⟨Z903,(R (R Z4857 u62 62) u78 78),Z903,Z903⟩,⟨Z1796,Z6154,Z1796,Z1796⟩,⟨Z2703,(R (R (R Z7256 u30 30) u64 64) u128 128),Z2703,Z2703⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z914,(R (R Z4874 u62 62) u78 78),Z914,Z914⟩,⟨Z1808,Z6182,Z1808,Z1808⟩,⟨Z2709,(R (R Z7277 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z171 68),Z3860,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,Z5231,Z1114,Z1114⟩,⟨(R Z2027 u111 111),(R Z6562 u30 30),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2875,Z7492,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z392 1),Z4309,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5540 u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2241 u105 105) u111 111),(R (R Z6838 u64 64) u128 128),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R Z3074 u64 64),(R (R Z7711 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z663,Z4690,Z663,Z663⟩,⟨(R u96 Z1530 96),Z5838,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2502 u111 111),(R (R Z7036 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R (R Z4899 u62 62) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z6302,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3988 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1135,Z5294,Z1135,Z1135⟩,⟨Z2056,Z6682,Z2056,Z2056⟩,⟨(R u57 Z2917 57),(R (R Z7538 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4502 u102 102),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1326,(R Z5657 u102 102),Z1326,Z1326⟩,⟨Z2274,Z6888,Z2274,Z2274⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4732 u62 62),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 Z1588 96),Z5856,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2598,Z7086,Z2598,Z2598⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨(R u68 Z1012 68),(R Z5127 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),Z6366,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z7428,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4122,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1177,(R Z5352 u102 102),Z1177,Z1177⟩,⟨(R (R Z2105 u42 42) u45 45),Z6737,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u57 Z2955 57),(R Z7588 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4543,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u27 Z1367 27),(R (R Z5700 u62 62) u102 102),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2363,(R (R Z6945 u64 64) u128 128),Z2363,Z2363⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7811 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4779 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5958,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2659,(R Z7149 u111 111),Z2659,Z2659⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),Z5180,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1986,Z6470,Z1986,Z1986⟩,⟨(R u53 Z2819 53),Z7455,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4212,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),(R Z5410 u62 62),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2191,Z6795,Z2191,Z2191⟩,⟨(R u57 Z3010 57),Z7660,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4620,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1469 u30 30),Z5743,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2459,(R (R Z6991 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3380,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z864,(R Z4825 u78 78),Z864,Z864⟩,⟨(R u106 Z1752 106),Z6054,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2681,(R (R Z7201 u64 64) u128 128),Z2681,Z2681⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u27 Z935 27),(R Z4885 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1816,Z6206,Z1816,Z1816⟩,⟨Z2715,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2715,Z2715⟩⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z1118,(R Z5247 u102 102),Z1118,Z1118⟩,⟨Z2032,(R (R Z6626 u64 64) u128 128),Z2032,Z2032⟩,⟨(R Z2883 u64 64),Z7508,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4398,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5569,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2249,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2249,Z2249⟩,⟨Z3088,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z674,(R Z4704 u62 62),Z674,Z674⟩,⟨(R u96 Z1541 96),Z5842,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2506 u128 128),Z7056,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z5059,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z6318,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R (R Z7376 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z243,(R Z4016 u78 78),Z243,Z243⟩,⟨Z1151,(R Z5301 u62 62),Z1151,Z1151⟩,⟨Z2065,(R (R Z6710 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u57 Z2927 57),(R (R Z7563 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4510 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1336,(R Z5675 u102 102),Z1336,Z1336⟩,⟨(R u106 Z2282 106),(R (R Z6900 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7781 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4761 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u79 Z1599 79),Z5861,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2609,Z7114,Z2609,Z2609⟩,Z3496⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,Z5141,Z1018,Z1018⟩,⟨Z1935,Z6379,Z1935,Z1935⟩,⟨(R u117 Z2781 117),Z7432,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z316 79),Z4148,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1181,(R Z5371 u62 62),Z1181,Z1181⟩,⟨(R u106 Z2176 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2976 121),(R Z7602 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4547 u62 62),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u27 Z1403 27),(R (R Z5705 u62 62) u102 102),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3337,(R Z7820 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4783 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5974,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2663,(R (R Z7162 u64 64) u128 128),Z2663,Z2663⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3823,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1076,Z5184,Z1076,Z1076⟩,⟨Z2001,(R (R Z6489 u64 64) u128 128),Z2001,Z2001⟩,⟨(R u117 Z2833 117),Z7466,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4242,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1221,(R Z5415 u62 62),Z1221,Z1221⟩,⟨Z2198,(R (R Z6805 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7672 u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z4662,(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨Z1473,Z5749,Z1473,Z1473⟩,⟨Z2467,(R Z7006 u111 111),Z2467,Z2467⟩,⟨Z3386,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z887,(R (R Z4845 u78 78) u102 102),Z887,Z887⟩,⟨Z1779,Z6082,Z1779,Z1779⟩,⟨Z2693,Z7227,Z2693,Z2693⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,(R Z4889 u78 78),Z950,Z950⟩,⟨(R u4 Z1825 4),(R (R Z6230 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z7301,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z188 1),Z3882,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1123,(R Z5257 u102 102),Z1123,Z1123⟩,⟨Z2038,(R (R Z6650 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2901,Z7513,Z2901,Z2901⟩⟩,⟨⟨(R Z436 u105 105),(R Z4414 u62 62),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1310 u30 30),(R Z5579 u62 62),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2265 u42 42),(R (R Z6862 u64 64) u128 128),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3098,(R Z7735 u30 30),Z3098,Z3098⟩⟩,⟨⟨(R u79 Z732 79),Z4718,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u27 Z1564 27),Z5846,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7067 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3452⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3749,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z5072,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),Z6334,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z251,(R Z4034 u78 78),Z251,Z251⟩,⟨Z1160,(R Z5308 u62 62),Z1160,Z1160⟩,⟨(R Z2077 u102 102),Z6720,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z2934 121),(R Z7568 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,Z4526,Z546,Z546⟩,⟨Z1340,(R Z5690 u102 102),Z1340,Z1340⟩,⟨Z2293,(R (R Z6916 u64 64) u128 128),Z2293,Z2293⟩,⟨(R Z3233 u64 64),(R (R Z7793 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z758,(R Z4767 u78 78),Z758,Z758⟩,⟨(R u96 Z1637 96),(R Z5866 u62 62),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2623,Z7124,Z2623,Z2623⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3783,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5163 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1945,(R Z6410 u30 30),Z1945,Z1945⟩,⟨(R u117 Z2788 117),Z7439,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z334,Z4170,Z334,Z334⟩,⟨Z1186,(R Z5401 u62 62),Z1186,Z1186⟩,⟨(R u106 Z2181 106),(R Z6769 u30 30),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4596,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1432 96),(R Z5723 u62 62),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2409,Z6969,Z2409,Z2409⟩,⟨Z3353,(R (R Z7829 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z4794 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5994,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R (R Z7172 u64 64) u128 128),Z2668,Z2668⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3829,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1100 u30 30),(R Z5190 u62 62),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2009,Z6498,Z2009,Z2009⟩,⟨(R u117 Z2843 117),Z7475,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4250,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1226 96),(R Z5525 u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2223,(R (R Z6817 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u121 Z3028 121),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4666 u62 62),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1487,(R Z5800 u62 62),Z1487,Z1487⟩,⟨Z2476,Z7014,Z2476,Z2476⟩,⟨Z3413,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z895,(R Z4852 u78 78),Z895,Z895⟩,⟨Z1789,Z6110,Z1789,Z1789⟩,⟨Z2699,(R (R Z7247 u64 64) u128 128),Z2699,Z2699⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u91 91),(R Z4894 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),Z6278,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z7323,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3886,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,Z5265,Z1127,Z1127⟩,⟨Z2047,(R (R Z6669 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2908,(R (R Z7521 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z462 u42 42),(R Z4478 u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1317,(R Z5584 u62 62),Z1317,Z1317⟩,⟨(R u106 Z2269 106),(R (R Z6877 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3102,(R (R (R Z7753 u30 30) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u79 Z737 79),Z4726,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u96 Z1581 96),(R Z5850 u62 62),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2576,(R Z7072 u30 30),Z2576,Z2576⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z5109,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),Z6350,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,Z7400,Z2753,Z2753⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4043 u62 62) u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1166,(R Z5312 u62 62),Z1166,Z1166⟩,⟨Z2081,Z6732,Z2081,Z2081⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7578 u30 30),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u4 Z555 4),Z4536,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u27 Z1349 27),(R Z5695 u102 102),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6933,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7803,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4773 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1644 96),Z5870,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2645,(R (R Z7134 u30 30) u111 111),Z2645,Z2645⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3789,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),(R Z5176 u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1950,(R (R Z6446 u64 64) u128 128),Z1950,Z1950⟩,⟨(R u53 Z2809 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4182 u62 62),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1207 u32 32),Z5405,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6782,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u57 Z3000 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4613 u62 62),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1438 96),(R Z5736 u62 62),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2454,(R Z6979 u111 111),Z2454,Z2454⟩,⟨Z3372,Z7835,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R Z4815 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,(R Z6018 u111 111),Z1718,Z1718⟩,⟨Z2673,Z7189,Z2673,Z2673⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3841,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R Z5206 u62 62),Z1105,Z1105⟩,⟨Z2022,(R Z6542 u30 30),Z2022,Z2022⟩,⟨(R u117 Z2847 117),(R Z7486 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4298,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5531 u102 102),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2236 u105 105) u111 111),(R Z6826 u111 111),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨(R Z3050 u91 91),(R (R (R Z7696 u30 30) u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z656,Z4678,Z656,Z656⟩,⟨(R Z1498 u125 125),(R Z5809 u62 62),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2493,(R (R Z7026 u64 64) u128 128),Z2493,Z2493⟩,Z3420⟩,⟨⟨Z905,(R Z4858 u78 78),Z905,Z905⟩,⟨Z1797,(R Z6158 u111 111),Z1797,Z1797⟩,⟨Z2704,Z7259,Z2704,Z2704⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z915,(R Z4875 u78 78),Z915,Z915⟩,⟨Z1813,Z6186,Z1813,Z1813⟩,⟨Z2710,(R (R Z7282 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z172 68),Z3861,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1115,Z5232,Z1115,Z1115⟩,⟨(R Z2028 u111 111),(R (R (R Z6566 u30 30) u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2878,Z7494,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),Z4310,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5555,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z6839 u30 30),Z2242,Z2242⟩,⟨(R Z3075 u64 64),(R (R Z7722 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z665,Z4692,Z665,Z665⟩,⟨Z1533,Z5839,Z1533,Z1533⟩,⟨(R (R Z2503 u111 111) u128 128),Z7038,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z4900 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z6306,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),(R Z7358 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3996 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1137,Z5295,Z1137,Z1137⟩,⟨Z2061,(R (R Z6686 u64 64) u128 128),Z2061,Z2061⟩,⟨(R u57 Z2918 57),(R (R Z7545 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4505 u62 62) u102 102),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1328,(R Z5660 u102 102),Z1328,Z1328⟩,⟨(R u106 Z2279 106),Z6890,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3204,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u79 Z748 79),(R Z4751 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5858 u62 62),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2602,Z7098,Z2602,Z2602⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5131 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6370,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2760 53),Z7429,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z304,Z4126,Z304,Z304⟩,⟨Z1178,(R Z5356 u102 102),Z1178,Z1178⟩,⟨(R u106 Z2173 106),(R Z6738 u30 30),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2973 121),(R Z7591 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4544,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R Z5702 u102 102),Z1394,Z1394⟩,⟨(R (R Z2372 u45 45) u62 62),Z6946,(R (R Z2372 u45 45) u62 62),(R (R Z2372 u45 45) u62 62)⟩,⟨Z3319,(R (R Z7814 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4780 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5962,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2660,(R (R Z7151 u64 64) u128 128),Z2660,Z2660⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R Z5181 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,Z6474,Z1990,Z1990⟩,⟨(R u53 Z2820 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4228,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1216 96),Z5411,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2193,(R Z6796 u30 30),Z2193,Z2193⟩,⟨(R u57 Z3011 57),Z7665,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4650,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R Z1470 u30 30),(R Z5745 u62 62),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2461,(R Z6992 u30 30),Z2461,Z2461⟩,⟨Z3382,(R (R Z7842 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z879,(R (R Z4838 u78 78) u102 102),Z879,Z879⟩,⟨(R Z1761 u102 102),(R Z6062 u30 30),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2684,(R Z7205 u30 30),Z2684,Z2684⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R Z4886 u78 78),Z940,Z940⟩,⟨Z1817,Z6210,Z1817,Z1817⟩,⟨Z2716,(R (R Z7292 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z176 1),Z3875,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,(R Z5251 u102 102),Z1119,Z1119⟩,⟨Z2033,Z6634,Z2033,Z2033⟩,⟨Z2891,Z7510,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z424 65),Z4402,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),(R Z5570 u62 62),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2259,Z6850,Z2259,Z2259⟩,⟨Z3092,(R (R Z7732 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R Z675 u30 30),Z4706,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1544,Z5843,Z1544,Z1544⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7057,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z5067,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z6322,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R (R Z7382 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z248,(R Z4023 u78 78),Z248,Z248⟩,⟨Z1155,Z5302,Z1155,Z1155⟩,⟨Z2066,Z6716,Z2066,Z2066⟩,⟨(R u57 Z2929 57),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4511 u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1337,(R Z5676 u102 102),Z1337,Z1337⟩,⟨(R u106 Z2284 106),Z6902,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3209 u125 125),(R Z7784 u111 111),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4762 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u96 Z1633 96),(R Z5862 u62 62),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2610,(R Z7115 u111 111),Z2610,Z2610⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z5144,Z1023,Z1023⟩,⟨Z1937,Z6382,Z1937,Z1937⟩,⟨(R u117 Z2783 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 Z322 79),Z4154,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1182,(R Z5388 u62 62),Z1182,Z1182⟩,⟨(R u106 Z2177 106),(R (R Z6763 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2977 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4548 u62 62),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1404 27),(R (R Z5707 u62 62) u102 102),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u106 Z2386 106),(R Z6961 u30 30),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3341,(R (R Z7822 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u96 Z803 96),(R Z4785 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1659,Z5978,Z1659,Z1659⟩,⟨Z2665,(R (R Z7166 u64 64) u128 128),Z2665,Z2665⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1082,(R Z5185 u62 62),Z1082,Z1082⟩,⟨Z2002,(R (R Z6490 u64 64) u128 128),Z2002,Z2002⟩,⟨(R u117 Z2834 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4243,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),Z5416,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2202,(R Z6808 u30 30),Z2202,Z2202⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7677 u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4663,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1476,(R Z5750 u62 62),Z1476,Z1476⟩,⟨Z2469,Z7007,Z2469,Z2469⟩,⟨Z3388,(R (R Z7848 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z888,(R (R Z4846 u78 78) u102 102),Z888,Z888⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨Z2694,(R (R Z7237 u64 64) u128 128),Z2694,Z2694⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z956,(R Z4890 u78 78),Z956,Z956⟩,⟨(R u4 Z1827 4),Z6234,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3883,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,Z5259,Z1124,Z1124⟩,⟨Z2042,Z6654,Z2042,Z2042⟩,⟨Z2904,Z7516,Z2904,Z2904⟩⟩,⟨⟨Z440,(R Z4416 u62 62),Z440,Z440⟩,⟨(R Z1311 u30 30),Z5581,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2266 u42 42),(R (R Z6868 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3099 u128 128),(R (R Z7738 u30 30) u111 111),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u79 Z733 79),Z4720,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u27 Z1566 27),Z5847,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7069,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3750,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z5082,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z6338 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z257,(R Z4040 u78 78),Z257,Z257⟩,⟨Z1161,Z5309,Z1161,Z1161⟩,⟨(R Z2078 u102 102),Z6722,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2936 121),(R Z7575 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4528,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1344 27),(R (R Z5691 u62 62) u102 102),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u109 Z2330 109),Z6919,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z7795 u64 64) u111 111) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z771,(R Z4768 u78 78),Z771,Z771⟩,⟨(R u96 Z1638 96),Z5867,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2634,(R Z7125 u111 111),Z2634,Z2634⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3784,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),Z5172,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1946,Z6414,Z1946,Z1946⟩,⟨Z2806,Z7440,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),Z4174,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1189,Z5402,Z1189,Z1189⟩,⟨(R u106 Z2182 106),Z6773,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2981 121),(R (R Z7632 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4600,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1433 96),Z5732,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2418,(R (R Z6970 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3355,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4797 u62 62) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z6002,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z7174,Z2669,Z2669⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1101 u30 30),Z5191,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2010,(R (R Z6530 u64 64) u128 128),Z2010,Z2010⟩,⟨(R u117 Z2844 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4252,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1228 96),(R Z5528 u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2224,Z6820,Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R (R Z7687 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4667 u62 62),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1495 u125 125),Z5802,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2478 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3415⟩,⟨⟨Z897,(R Z4855 u78 78),Z897,Z897⟩,⟨Z1790,Z6122,Z1790,Z1790⟩,⟨Z2700,(R Z7248 u30 30),Z2700,Z2700⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u91 91),(R Z4895 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),(R (R Z6290 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z7325,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3963,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1128,(R Z5266 u62 62),Z1128,Z1128⟩,⟨Z2052,(R (R Z6670 u64 64) u128 128),Z2052,Z2052⟩,⟨(R Z2909 u128 128),(R Z7522 u30 30),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4490 u102 102),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1319,Z5585,Z1319,Z1319⟩,⟨(R u106 Z2270 106),(R (R Z6880 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3103 u128 128),(R (R Z7756 u30 30) u111 111),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u79 Z739 79),Z4727,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5851,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2581,Z7076,Z2581,Z2581⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3757,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z5112,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1893 u45 45),Z6354,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u53 Z2754 53),Z7412,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4044 u62 62) u78 78),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1172,Z5337,Z1172,Z1172⟩,⟨(R Z2082 u102 102),Z6733,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2946,Z7582,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z557 4),Z4538,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u27 Z1358 27),(R (R Z5696 u62 62) u102 102),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6934,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7806,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4775 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1646 96),(R Z5871 u62 62),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2646,(R (R (R Z7136 u30 30) u64 64) u128 128),Z2646,Z2646⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3792,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1058 117),Z5177,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z6450,Z1977,Z1977⟩,⟨(R u53 Z2810 53),(R Z7449 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4184 u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),Z5407,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6783 u30 30),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z3001 57),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z595,(R Z4614 u62 62),Z595,Z595⟩,⟨(R u96 Z1439 96),Z5737,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2455,Z6980,Z2455,Z2455⟩,⟨Z3373,(R (R Z7836 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R Z4819 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),Z6022,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2675,Z7190,Z2675,Z2675⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3854,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1107,Z5207,Z1107,Z1107⟩,⟨(R Z2024 u111 111),(R Z6545 u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2848 117),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z384,Z4302,Z384,Z384⟩,⟨(R u57 Z1242 57),Z5533,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2237 u105 105) u111 111),(R (R Z6828 u64 64) u128 128),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3052,Z7699,Z3052,Z3052⟩⟩,⟨⟨Z657,Z4682,Z657,Z657⟩,⟨(R Z1499 u125 125),(R Z5812 u62 62),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2495,(R (R Z7030 u64 64) u128 128),Z2495,Z2495⟩,Z3422⟩,⟨⟨Z908,(R Z4869 u78 78),Z908,Z908⟩,⟨Z1799,(R (R Z6165 u64 64) u128 128),Z1799,Z1799⟩,⟨Z2705,(R Z7262 u111 111),Z2705,Z2705⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32148 ok32148)
