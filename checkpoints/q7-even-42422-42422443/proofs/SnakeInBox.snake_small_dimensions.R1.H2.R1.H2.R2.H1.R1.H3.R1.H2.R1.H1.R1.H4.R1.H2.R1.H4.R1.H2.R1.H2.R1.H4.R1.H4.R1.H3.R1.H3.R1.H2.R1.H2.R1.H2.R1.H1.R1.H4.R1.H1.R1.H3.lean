import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s36453 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440987) (lf 1153029269094957112) (lf 155653)) (node (lf 7046897705) (lf 139647037456504) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 138546787582030) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 7674674275065304383502) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624254603) (lf 100064618266629) (lf 1153049062452035672) (lf 13624254603)) (node (lf 1466419) (lf 9298167914032467279916) (lf 1466419) (lf 1466419)) (node (lf 1080987069898653840) (lf 9371981942711529554020) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974899) (lf 999887088273063958) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 1144013270459334708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 8855473082258443518004) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905540248) (lf 1022431475360464928) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304224719037) (lf 1153049058291286042) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1288063580436119574) (lf 1135024762768031830) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 4228259873) (lf 1008918473160114252) (lf 4228259873) (lf 4228259873)) (node (lf 134705812644005) (lf 1153003977374351372) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359011) (lf 7969876235535350530084) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1597579) (lf 3539301) (lf 7969849227131725791292) (lf 1597579)) (node (lf 33538124898341) (lf 9371756731943835041836) (lf 33538124898341) (lf 33538124898341)) (node (lf 981896882577490058) (lf 9371972927815693402198) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676909) (lf 118756785979406) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593089371192508422) (lf 981879282806915077) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 7527091336166825705524) (lf 1482805) (lf 1482805)) (node (lf 5570600981) (lf 1022399588180606988) (lf 5570600981) (lf 5570600981)) (node (lf 8121131109) (lf 101165136543766) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972959257) (lf 100064618807350) (lf 5972959257) (lf 5972959257)) (node (lf 8120639513) (lf 918834387595395126) (lf 8120639513) (lf 8120639513)) (node (lf 120410617757850) (lf 15235153968) (lf 120410617757850) (lf 120410617757850)) (node (lf 141304358756543) (lf 7231952427191074488352) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3422855203) (lf 1144034160575987717) (lf 3422855203) (lf 3422855203)) (node (lf 14161633475) (lf 8486484170782192386124) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 7969876222341210996748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277107) (lf 999913477626265638) (lf 3277107) (lf 3277107)))) (node (node (node (lf 188423) (lf 3482023) (lf 1153040264614051902) (lf 188423)) (node (lf 130304812916909) (lf 8412634126500250615852) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062963875027697804) (lf 8486529214475047567450) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2089199) (lf 1153018271562596372) (lf 2089199) (lf 2089199))) (node (node (lf 14026940559) (lf 1135001673158066220) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 918833288083767348) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653084887) (lf 1022413881966198798) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 114359276273686) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269907) (lf 112159246712908) (lf 1269907) (lf 1269907)) (node (lf 12617924762) (lf 8855401025763917086774) (lf 12617924762) (lf 12617924762)) (node (lf 193520556703776) (lf 12617277500) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162371) (lf 999903581618815008) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499043) (lf 1080989263955099748) (lf 99517413499043) (lf 99517413499043)) (node (lf 47834057990211) (lf 1035940072535146572) (lf 47834057990211) (lf 47834057990211)) (node (lf 108807456308923179341512744) (lf 7305586271203111387150) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3547567) (lf 999902483180912688) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3187075) (lf 1153040265150922822) (lf 1187973)) (node (lf 104465417158798) (lf 8412679162496524402732) (lf 104465417158798) (lf 104465417158798)) (node (lf 62128917192783) (lf 8855464099248444571744) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347121) (lf 1153049057888632852) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161207443) (lf 1026919680013271092) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8265123228703135580212) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288983) (lf 1022408384944848918) (lf 6510288983) (lf 6510288983)) (node (lf 66527500640313) (lf 1153009475872096282) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12684796045) (lf 131950455947342) (lf 12684796045) (lf 12684796045)) (node (lf 16980091061) (lf 8486529194683838267446) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214162190496) (lf 140752723837016) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195149) (lf 8560262115688654241824) (lf 3195149) (lf 3195149))) (node (node (lf 15503532199) (lf 1144040757645852679) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 119854821228622) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 7305631307199385174030) (lf 893003) (lf 893003)) (node (lf 3211601) (lf 17181311024) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 999913478834225208) (lf 548883)) (node (lf 15637749927) (lf 1144052852877934716) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 8412697199984778100822) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 103363622961166) (lf 8389501029) (lf 8389501029))) (node (node (lf 1155085) (lf 810742499852582956) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 1026915281094344748) (lf 3691405347) (lf 3691405347)) (node (lf 712787) (lf 1144039658134372452) (lf 712787) (lf 712787)) (node (lf 2007267) (lf 7674593214670058078230) (lf 2007267) (lf 2007267))) (node (node (lf 819738705199775878) (lf 963870384875814966) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 1080962874669400116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866572952) (lf 1044959918857977888) (lf 123159866572952) (lf 123159866572952)) (node (lf 140754468831420) (lf 7969741125347505913888) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 1318945) (lf 1008926172224684122) (lf 1318945) (lf 1318945)) (node (lf 3825606689) (lf 1135019264605536332) (lf 3825606689) (lf 3825606689)) (node (lf 8707908163813707907236) (lf 7674566187574735667212) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260709) (lf 1153035864822644772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 107764756545596) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 8043600165833586163756) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386436) (lf 1080981566367072342) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 17181032462) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 1026915281966759980) (lf 2214731791) (lf 2214731791)) (node (lf 33538661834773) (lf 8264961099116549947444) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544308436063285182484) (lf 1022413881831981068) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 1024117) (lf 999902481436082198) (lf 1024117) (lf 1024117))) (node (node (lf 12416393367) (lf 1135007170716205110) (lf 12416393367) (lf 12416393367)) (node (lf 101717040857256) (lf 981884780365332534) (lf 101717040857256) (lf 101717040857256)) (node (lf 140202833862871) (lf 855785090914435128) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153061708850118846) (lf 101165807632416) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12013838499) (lf 1026943869403299936) (lf 12013838499) (lf 12013838499)) (node (lf 6778593349) (lf 9371927886321861476428) (lf 6778593349) (lf 6778593349)) (node (lf 66527500755045) (lf 1153040261258608652) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 14899527718) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3424627) (lf 140752388079678) (lf 1237127)) (node (lf 1062952877965025444) (lf 9298077842039919706156) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535523106831) (lf 9371972930014716657754) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 101165002326036) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027071633) (lf 1144008872412823596) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025317) (lf 981883680853704756) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 1022431474152505358) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 1153040261929697302) (lf 8523800631) (lf 8523800631))) (node (node (lf 1794203) (lf 1144026464464650316) (lf 1794203) (lf 1794203)) (node (lf 8389107765) (lf 8265123229802647207990) (lf 8389107765) (lf 8389107765)) (node (lf 123710025179297) (lf 15235317828) (lf 123710025179297) (lf 123710025179297)) (node (lf 3449251) (lf 8560172043696106668064) (lf 3449251) (lf 3449251))) (node (node (lf 125906229502117) (lf 1135032459483644004) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 9298239989218691383372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 999881590177972238) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162439) (lf 1153025970023153712) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3416479) (lf 1153049061244076102) (lf 1253521)) (node (lf 130854635749518) (lf 9371909854331165917228) (lf 130854635749518) (lf 130854635749518)) (node (lf 101553310987325458780586000) (lf 8855473106447699329120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506789224625) (lf 7305604289999667413014) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 1035926879402246196) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 981883682867068980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 1022435872735952918) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 999900282681229338) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103364428988556) (lf 138547525812302) (lf 103364428988556) (lf 103364428988556)) (node (lf 8523341879) (lf 9371972910223507357750) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 2097251) (lf 811043) (lf 811043)) (node (lf 3178773) (lf 140752387833888) (lf 3178773) (lf 3178773))) (node (node (lf 127005875298467) (lf 1135039055815114757) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286981) (lf 1135030259721961550) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 1153009475066789902) (lf 909355) (lf 909355)) (node (lf 3424597) (lf 7674692312553558081592) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1153040264211398712) (lf 1204357)) (node (lf 12416589993) (lf 7896017206044386557996) (lf 12416589993) (lf 12416589993)) (node (lf 5302214667) (lf 9298140915524447191126) (lf 5302214667) (lf 5302214667)) (node (lf 8389500973) (lf 104463134605326) (lf 8389500973) (lf 8389500973))) (node (node (lf 11610988683) (lf 819749693805658119) (lf 11610988683) (lf 11610988683)) (node (lf 1482931) (lf 9298194935630231552044) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 1135033558257041510) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 999895884366217238) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 1026920779659116598) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 1144013269855305780) (lf 1515577) (lf 1515577)) (node (lf 1558312547386998810) (lf 1022435873675477028) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 14093884496544902529086) (lf 6936768493214165762080) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830161) (lf 1035947767908483077) (lf 6509830161) (lf 6509830161)) (node (lf 1441185969377509408) (lf 8412679180088710447180) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798918) (lf 7674638245168773726220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 17181212708) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3342697) (lf 1153040264479834172) (lf 303109)) (node (lf 90673421238059478307651620) (lf 8855256905078282829868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 1144031961552978006) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 6493974571253223391252) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 1035922481355735084) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 9297978767246163886132) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 1022431474018287628) (lf 48934106587159) (lf 48934106587159)) (node (lf 958517) (lf 999903580947726358) (lf 958517) (lf 958517))) (node (node (lf 14563877013) (lf 1026932874152804428) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 1080963973643878454) (lf 101716906541208) (lf 101716906541208)) (node (lf 1144037465621479638) (lf 972878682836893752) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304359002353) (lf 7010609512704666730528) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 29140078338083) (lf 1135030260326170720) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 1008918474770874444) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500754985) (lf 999880490666328078) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244349) (lf 7231952435987167510576) (lf 3244349) (lf 3244349)))) (node (node (node (lf 335889) (lf 3252619) (lf 118760409858116) (lf 335889)) (node (lf 12819243175) (lf 1008900880974069804) (lf 12819243175) (lf 12819243175)) (node (lf 12322920481182758518798) (lf 9371981937213971415130) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 141303419363561) (lf 1153025968144105492) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422724115) (lf 98961281417223) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759956) (lf 98964100202548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 1044959917650018318) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 140752387751958) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805797005) (lf 119855827861582) (lf 10805797005) (lf 10805797005)) (node (lf 12685058221) (lf 981884782378696758) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441489) (lf 1044959921408114758) (lf 141302345441489) (lf 141302345441489)) (node (lf 3383707) (lf 999907979665391648) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113556504708) (lf 1080990363466727526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 9372081008709192351820) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992019110461640) (lf 7010456380421731205134) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342663) (lf 999907980739133488) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646745) (lf 3539325) (lf 14899871824) (lf 1646745)) (node (lf 7583703085) (lf 8855419034664868462636) (lf 7583703085) (lf 7583703085)) (node (lf 123709085556937) (lf 9298240000213807661152) (lf 123709085556937) (lf 123709085556937)) (node (lf 8892402629997261095088) (lf 6051252714582900473878) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12147925139) (lf 98965107179572) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091763) (lf 8855446060660679245876) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120967257) (lf 828747000475746330) (lf 8120967257) (lf 8120967257)) (node (lf 1007707) (lf 1153030366593335322) (lf 1007707) (lf 1007707))) (node (node (lf 4228128795) (lf 981902375571374166) (lf 4228128795) (lf 4228128795)) (node (lf 17114325175) (lf 1080963974181027894) (lf 17114325175) (lf 17114325175)) (node (lf 1859747) (lf 6493893502061884063756) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 7231952429390097743908) (lf 3162391) (lf 3162391))) (node (node (lf 3288670247) (lf 1144046255673950320) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 1135032458745249870) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 1153012773601722382) (lf 1958125) (lf 1958125)) (node (lf 3359063) (lf 8560136028093227171896) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1044957171689521208) (lf 1335431)) (node (lf 3020251147) (lf 8486313016404165951532) (lf 3020251147) (lf 3020251147)) (node (lf 14698520779) (lf 9298167937122211463254) (lf 14698520779) (lf 14698520779)) (node (lf 16175177933) (lf 1153030365788028942) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758734477) (lf 94566926106668) (lf 13758734477) (lf 13758734477)) (node (lf 12282388643) (lf 9372026947921477763116) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 1144046255204139120) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7231952421693516349462) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 1080963975053443126) (lf 5972893719) (lf 5972893719)) (node (lf 3825639465) (lf 8265060179407863906358) (lf 3825639465) (lf 3825639465)) (node (lf 122610245001371) (lf 1022424878693253158) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358953183) (lf 999895885037305888) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 123156108083344) (lf 119855693889626) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624713411) (lf 9298122895628379537484) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 1153022669072302092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457325) (lf 1153022670817132582) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1351813) (lf 3375473) (lf 1153030369009254462) (lf 1351813)) (node (lf 90673421238059478307602444) (lf 918828887218683948) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 8855446081551400173658) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734831) (lf 8560009907512451268628) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219409) (lf 94566926450732) (lf 5436219409) (lf 5436219409)) (node (lf 93091568007182266614972436) (lf 8043699249423435006004) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419557713690646) (lf 1022401787338113038) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 138554908639412) (lf 108861718052886) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7969822190145161576596) (lf 1080976069815566412) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819259547) (lf 8043744286519220420662) (lf 12819259547) (lf 12819259547)) (node (lf 1843297) (lf 140749837197368) (lf 1843297) (lf 1843297)) (node (lf 141304291885296) (lf 8560136014899087638560) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 88255274378863047984037892) (lf 1035953265466703877) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878448541828) (lf 8855464088253328293964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 6124994650483552600078) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408193) (lf 1153022671488221232) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1187975) (lf 3449251) (lf 140752388128836) (lf 1187975)) (node (lf 16040468623) (lf 1135001672419491884) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412365) (lf 1135026961187274842) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419347177) (lf 1153035863748902932) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403094675) (lf 981883683739484212) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 8265105214304626065460) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1022425976996937748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 7010483408616565243930) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684845197) (lf 126450682937349) (lf 12684845197) (lf 12684845197)) (node (lf 16980091053) (lf 8855446061760190873654) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564909264) (lf 14496325720) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260681) (lf 999913477223612448) (lf 3260681) (lf 3260681))) (node (node (lf 10847144904496058220550) (lf 1135033558256893957) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035945575462789254) (lf 1008926169741606990) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1080992019110232232) (lf 1153006176531857422) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490125) (lf 118759067680816) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1812045835) (lf 3441023) (lf 1153049061915164752) (lf 1812045835)) (node (lf 16174686377) (lf 8412724198492798189612) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353681) (lf 9372081019704308629600) (lf 132506252353681) (lf 132506252353681)) (node (lf 974965) (lf 7305631311597431685142) (lf 974965) (lf 974965))) (node (node (lf 3691192343) (lf 1135006071204577332) (lf 3691192343) (lf 3691192343)) (node (lf 135802505339063) (lf 8486529193584326639668) (lf 135802505339063) (lf 135802505339063)) (node (lf 103972048137830297584074776) (lf 1022413883174158368) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436586065756220) (lf 1153040262198132762) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1812127759) (lf 1026938371845161046) (lf 1812127759) (lf 1812127759)) (node (lf 4228358193) (lf 1144014369366933558) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280644) (lf 81373255860236) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408159) (lf 7969840206738331500580) (lf 3408159) (lf 3408159))) (node (node (lf 3825541157) (lf 138546787581959) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1144040757645852750) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 6936804512115580141582) (lf 1958091) (lf 1958091)) (node (lf 3490135) (lf 999903583229427768) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 108863999754296) (lf 548869)) (node (lf 11342766245) (lf 1144052852273938437) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 139646433427534) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 101164599672846) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403045515) (lf 126452897726469) (lf 2097374) (lf 10403045515)) (node (lf 3691421747) (lf 9371954890327439704108) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898621072) (lf 1080989262948466788) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 679987) (lf 1153009475603660822) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 918834388467810358) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 1035926878395613236) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687640) (lf 1022435873407041568) (lf 123159866687640) (lf 123159866687640)) (node (lf 140754468897004) (lf 7305649331493499338784) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1288063580436119566) (lf 1135024762902249558) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 4094107697) (lf 1026932871938031692) (lf 4094107697) (lf 4094107697)) (node (lf 128108474179749) (lf 6051252709085342334988) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178789) (lf 107763145932836) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3359079) (lf 104466221613116) (lf 1335443)) (node (lf 24741897609229) (lf 7527091331768779194412) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1035945570093285462) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 999917874062229518) (lf 16980484301) (lf 16980484301))) (node (node (lf 79174434898054) (lf 981879285692973100) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538930286643) (lf 819754093462863924) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973254165) (lf 1022401787203895308) (lf 5973254165) (lf 5973254165)) (node (lf 991349) (lf 999900282412793878) (lf 991349) (lf 991349))) (node (node (lf 5973155865) (lf 1135007169977434117) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974313) (lf 9298077847537477845046) (lf 101717107974313) (lf 101717107974313)) (node (lf 999919527894007962) (lf 1044959919931719728) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204310257855) (lf 7305739403486046912544) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3422871587) (lf 1144034161046044762) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 8855419052257054507084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 107761535320076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 1153035864956862502) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3506545) (lf 14899724350) (lf 319495)) (node (lf 130304007577741) (lf 8486421102795223040044) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 8855464095949909688410) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 6936804515414115024916) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 1144008871808172037) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 9298077846437966217268) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 1022418280012775438) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 999913476552523798) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 1135019265209892940) (lf 14698111123) (lf 14698111123)) (node (lf 12752142490) (lf 963870383869182006) (lf 12752142490) (lf 12752142490)) (node (lf 1585320401054597152) (lf 15235252284) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227907) (lf 1153025968949411872) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565667) (lf 125353252028516) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151012419) (lf 9298194953222417596492) (lf 56630151012419) (lf 56630151012419)) (node (lf 108807751488355205487591464) (lf 7674521152677973508110) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178821) (lf 8560136023695180660784) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253509) (lf 3219847) (lf 14899789894) (lf 1253509)) (node (lf 130854635831462) (lf 8855401020266358947884) (lf 130854635831462) (lf 130854635831462)) (node (lf 62128917192781) (lf 1026943868396666976) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 5903651740395191353366) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 1026919677798285319) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 8412697181293080428596) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 828744801452490774) (lf 5973401673) (lf 5973401673)) (node (lf 13872496543863466164312) (lf 1153018271965249562) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87971266199692) (lf 8926462030) (lf 87971266199692) (lf 87971266199692)) (node (lf 16980091053) (lf 8855464076158700388406) (lf 16980091053) (lf 16980091053)) (node (lf 1859683) (lf 1818723) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 1153040262600785952) (lf 3244301) (lf 3244301))) (node (node (lf 127005875314855) (lf 1144040758250029158) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286983) (lf 1135026961187029070) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 7674566188674247294990) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 140752387964976) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3375457) (lf 1153035866164822072) (lf 548899)) (node (lf 11879653541) (lf 6715425585324827770924) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 8486484176279750525014) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 999902480899211278) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887652990688889487364) (lf 810742499986800684) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691405331) (lf 9298185928430976794668) (lf 3691405331) (lf 3691405331)) (node (lf 745555) (lf 9372081021903331885156) (lf 745555) (lf 745555)) (node (lf 2007251) (lf 1153012774138593302) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 981884783251111990) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076626847213796245654) (lf 9298239976024551850036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 140752723378208) (lf 1794139) (lf 1794139)) (node (lf 139104597409980) (lf 8560036935707285307424) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 270361) (lf 1008926172358901850) (lf 270361) (lf 270361)) (node (lf 1441185969646010416) (lf 1144026463994495052) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074083391570215076) (lf 87970325725196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 118758262374436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3506535) (lf 999907981544439868) (lf 1089541)) (node (lf 59927477755949) (lf 8264961094718503436332) (lf 59927477755949) (lf 59927477755949)) (node (lf 12249124497688531386380) (lf 9298239994716249522262) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211047) (lf 140752387686414) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 1026915282100977708) (lf 3288473615) (lf 3288473615)) (node (lf 29140480991253) (lf 8412535051706494795828) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531287650483863572) (lf 828739303894351884) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 8389566517) (lf 1153024868766679062) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 1144014369836744758) (lf 14563877015) (lf 14563877015)) (node (lf 101717040857240) (lf 1008906378532208694) (lf 101717040857240) (lf 101717040857240)) (node (lf 140202699612375) (lf 1022421581366280248) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153061708849987774) (lf 999900283083882528) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12013854883) (lf 1080987064931844192) (lf 12013854883) (lf 12013854883)) (node (lf 6778626117) (lf 8412724216084984234060) (lf 6778626117) (lf 6778626117)) (node (lf 66528037642343) (lf 14899314700) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359031) (lf 17181229094) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3473779) (lf 8560181070686570725444) (lf 1368199)) (node (lf 1062946280693858444) (lf 9371864818334892130348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12322920481182758551622) (lf 8855473103149164445786) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510992432) (lf 1153022669609173012) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027202705) (lf 819754097153851444) (lf 14027202705) (lf 14027202705)) (node (lf 103915996881045) (lf 1008905279020580916) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 1022435872199081998) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 14899396630) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111123) (lf 1144026463994478599) (lf 14698111123) (lf 14698111123)) (node (lf 8389107757) (lf 8412697182392592056374) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490641) (lf 1022435875957178438) (lf 141302345490641) (lf 141302345490641)) (node (lf 3482023) (lf 1153029267484344352) (lf 3482023) (lf 3482023))) (node (node (lf 6641602578041397330052) (lf 1144039658604183652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 9372026965513663807564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 1153003977508569102) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211591) (lf 7969876242132420296752) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3441021) (lf 118761215164496) (lf 1384593)) (node (lf 1450033) (lf 8265123224305089069100) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1035951067651424352) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419117745) (lf 84672461881366) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3556941843) (lf 1080962875541815348) (lf 3556941843) (lf 3556941843)) (node (lf 93696104730989123407855638) (lf 9298140896832749518900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 15234940950) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496542763149099064) (lf 1153022670011826202) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 103364831641740) (lf 139646433083397) (lf 103364831641740) (lf 103364831641740)) (node (lf 1040447) (lf 8855473083357955145782) (lf 1040447) (lf 1040447)) (node (lf 1876195) (lf 2097379) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 1153049058693939232) (lf 3195157) (lf 3195157))) (node (node (lf 15503646887) (lf 1135039056419192944) (lf 15503646887) (lf 15503646887)) (node (lf 7047028805) (lf 1144037459110920270) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 6789149494732342476814) (lf 811083) (lf 811083)) (node (lf 3473749) (lf 7969840217733447778360) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 14899675192) (lf 1597573)) (node (lf 15637815465) (lf 8043591158634331406380) (lf 15637815465) (lf 15637815465)) (node (lf 6107521091) (lf 9371927891819419615318) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 999903580410855438) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758472331) (lf 819749699241558060) (lf 13758472331) (lf 13758472331)) (node (lf 12148170915) (lf 9371981911925203976236) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1144040757646000230) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1153018271696814102) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 1035927978779656246) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 9372080995515052818484) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388194831515674) (lf 15235055652) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141374) (lf 7010555469509138186272) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 794657) (lf 1035947770123173978) (lf 794657) (lf 794657)) (node (lf 1441184869865881632) (lf 8486466156383682871372) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 108203214782563847118798886) (lf 7231952416195958210572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326247) (lf 1153049058962374692) (lf 3326247) (lf 3326247)))) (node (node (node (lf 565253) (lf 3359083) (lf 14899707964) (lf 565253)) (node (lf 90673421184014633310388236) (lf 819749698234925100) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082829) (lf 9372081014206750490710) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 7305631310497920057364) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 1080958476085460997) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 9371765743541136310324) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 15234859020) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 1153025968278323222) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416458905) (lf 1035940071326973957) (lf 12416458905) (lf 12416458905)) (node (lf 12819341491) (lf 100063611830326) (lf 12819341491) (lf 12819341491)) (node (lf 139653010940122) (lf 12348842040) (lf 139653010940122) (lf 139653010940122)) (node (lf 141304359002337) (lf 7674692299359418548256) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 55528894308389) (lf 1135030260460388448) (lf 55528894308389) (lf 55528894308389)) (node (lf 918844288368394372) (lf 9298167931624653324364) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 1153002877996924942) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277117) (lf 101166881374256) (lf 3277117) (lf 3277117)))) (node (node (node (lf 598033) (lf 3375481) (lf 1153040265016705092) (lf 598033)) (node (lf 11879637135) (lf 1026915279751987244) (lf 11879637135) (lf 11879637135)) (node (lf 12322920480632667160590) (lf 1080983765390327898) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192074417) (lf 999907978860085268) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812127763) (lf 98965106835508) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 1135006070466002996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 140752723230734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 1153049058022850582) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684894363) (lf 123154362794062) (lf 12684894363) (lf 12684894363)) (node (lf 1548469) (lf 9298140897932261146678) (lf 1548469) (lf 1548469)) (node (lf 123709622460577) (lf 140752723689542) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 8560181050895361425440) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113757855876) (lf 126451891093509) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 963880284776317062) (lf 1008923970718318670) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1080992019110461608) (lf 7305604285601620901902) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375437) (lf 1153030368069730352) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646761) (lf 3359103) (lf 17181573200) (lf 1646761)) (node (lf 7583703057) (lf 981879284820557868) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353741) (lf 9372026976508780085344) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464107209818288) (lf 6125039690877872898070) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147957909) (lf 1135006070465789957) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957911) (lf 1008905280631341108) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288921) (lf 15234973722) (lf 6510288921) (lf 6510288921)) (node (lf 2072701) (lf 999913476820959258) (lf 2072701) (lf 2072701))) (node (node (lf 2214780943) (lf 1008923973201428566) (lf 2214780943) (lf 2214780943)) (node (lf 2089151) (lf 9298239977124063477814) (lf 2089151) (lf 2089151)) (node (lf 1876069) (lf 7674485122781442850828) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 101166076067876) (lf 3277079) (lf 3277079))) (node (node (lf 3825541159) (lf 1144046255808168048) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1144039658134208590) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 96766553096206) (lf 1941731) (lf 1941731)) (node (lf 3408215) (lf 1153024871048380472) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 140752388030520) (lf 1597575)) (node (lf 1342096881098178570) (lf 8855247897879028072492) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 13758980235) (lf 9371954913417183887446) (lf 13758980235) (lf 13758980235)) (node (lf 16175177901) (lf 114358739402766) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046280383705464964) (lf 94567060324396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1135001672419835948) (lf 12282388627) (lf 12282388627)) (node (lf 981902380672499858) (lf 9372081028500401651824) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1108019663920054450) (lf 7305739397988488773654) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3825410069) (lf 1080963973643681799) (lf 3825410069) (lf 3825410069)) (node (lf 3825639449) (lf 8412634131997808754742) (lf 3825639449) (lf 3825639449)) (node (lf 122060489244874) (lf 1022435873809694758) (lf 122060489244874) (lf 122060489244874)) (node (lf 141304358953151) (lf 1153018272367902752) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1335331) (lf 119855828107354) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 9371909871923351961676) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 103363488743436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522861) (lf 1153025969352065062) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1613957) (lf 3408241) (lf 1153035866567475262) (lf 1613957)) (node (lf 103915728511141) (lf 7896125292435443646508) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027697860) (lf 1008926171352268890) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1974511) (lf 90169885884436) (lf 1974511) (lf 1974511))) (node (node (lf 9731956877) (lf 94567060668460) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 8265060178308352278580) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419007622332438) (lf 1022405085873045518) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023543) (lf 999907978994302998) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 112158239719429) (lf 1269787) (lf 1269787)) (node (lf 12752224434) (lf 8265105215404137693238) (lf 12752224434) (lf 12752224434)) (node (lf 53332287299617) (lf 140752723574840) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304291885280) (lf 1153024869437767712) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 88255274414891845003001860) (lf 1035953267547095140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878649892996) (lf 1026932873280389196) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500738601) (lf 6493929531958414721038) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440961) (lf 7010609521500759752752) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1253511) (lf 3473785) (lf 999913479773749318) (lf 1253511)) (node (lf 12819161231) (lf 1144008871808450604) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434573) (lf 1144034160576233562) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856721) (lf 1153040261795479572) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161191059) (lf 981883683873701940) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930803) (lf 963869284357554228) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002144061472918) (lf 15234924564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 7305631313796454940698) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805747853) (lf 126452763508814) (lf 10805747853) (lf 10805747853)) (node (lf 2072765) (lf 1008906380142968886) (lf 2072765) (lf 2072765)) (node (lf 1013431976446263456) (lf 15235481688) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293449) (lf 1153035864554209312) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 1135033558861054054) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 1026940568519524430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992018976014504) (lf 6493974567954688507918) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3359055) (lf 1153040263674527792) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2885787659) (lf 3473791) (lf 14899937368) (lf 2885787659)) (node (lf 16174686353) (lf 8486511174787770613804) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898653896) (lf 8855473108646722584676) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 958547) (lf 7674566193072293806102) (lf 958547) (lf 958547))) (node (node (lf 3691175955) (lf 1144013269854748677) (lf 3691175955) (lf 3691175955)) (node (lf 101717107859607) (lf 8855464075059188760628) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 1022418281220735008) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436586065690684) (lf 14899429402) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 4228079639) (lf 1035945571099918422) (lf 4228079639) (lf 4228079639)) (node (lf 4228358177) (lf 9372080996614564446262) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280612) (lf 999880490532110348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440927) (lf 103365099356196) (lf 3440927) (lf 3440927))) (node (node (lf 7046766629) (lf 138547525812344) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 131949449314382) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 7010591488410552565774) (lf 1859787) (lf 1859787)) (node (lf 3277145) (lf 1153025970560024632) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 1153030368606601272) (lf 155655)) (node (lf 11879653543) (lf 1144052852743716988) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1144052852273938510) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 999900281875922958) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 131950455947269) (lf 17181769832) (lf 13624270987)) (node (lf 3557187619) (lf 8486529189186280128556) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609772716176) (lf 9372026978707803340900) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 111830139851395718072385586) (lf 6789140491931134230550) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118209782161559) (lf 918834388602028086) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 9298194940028278063156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311374549144) (lf 15235022880) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153060609204256956) (lf 90170691190816) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1288063580436086798) (lf 1144031961552699399) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 4094107681) (lf 1080976068271784012) (lf 4094107681) (lf 4094107681)) (node (lf 9003074085041039229124) (lf 6493974566855176880140) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195173) (lf 1153030367264423972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3408231) (lf 8560145037491505184828) (lf 1597587)) (node (lf 33538393350181) (lf 819749695416352812) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 9298194958719975735382) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484269) (lf 1153040261392826382) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187857) (lf 981879282806915079) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 7896026217641687826484) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287650886631492) (lf 1022407284762116108) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 8121131061) (lf 1153022669743390742) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 1135007170581987382) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974297) (lf 9371864823832450269238) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025195735) (lf 846777891659677752) (lf 123710025195735) (lf 123710025195735)) (node (lf 140203773386943) (lf 7674674284960909033504) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 87650737709102135901454371) (lf 1144034160575987719) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 981896877006602316) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 999913475881435148) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 999917875672842278) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3359091) (lf 127556100358206) (lf 581639)) (node (lf 103915460010125) (lf 8855355984270085161004) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027648652) (lf 1026940569861783642) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856913489) (lf 7231952420594004721684) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940557) (lf 1144008872278605868) (lf 14026940557) (lf 14026940557)) (node (lf 134702859493557) (lf 9371864822732938641460) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441649815) (lf 1022421578547707918) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 1153035863883120662) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 1135019265344110668) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 9298122883533751631926) (lf 1548349) (lf 1548349)) (node (lf 123710025179345) (lf 1022431477373730878) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260675) (lf 7305793446681575456800) (lf 3260675) (lf 3260675))) (node (node (lf 125906229436579) (lf 125353386246244) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 9371981929517390020684) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205353373736) (lf 7969669057857863204878) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195205) (lf 1153024870511509552) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384581) (lf 3375485) (lf 17181491270) (lf 1384581)) (node (lf 130853696225422) (lf 963864886311043116) (lf 130853696225422) (lf 130853696225422)) (node (lf 53331750395921) (lf 9298185957018279116896) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419314385) (lf 6789095455934860443670) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161240211) (lf 1035926877187244037) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 8486484157588052852788) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 1022418280549646358) (lf 8120901719) (lf 8120901719)) (node (lf 13872496543863466164280) (lf 7010591495007622332442) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 103364831690900) (lf 9060679758) (lf 103364831690900) (lf 103364831690900)) (node (lf 1564735) (lf 1026920778652483638) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 1859806) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 14899478560) (lf 3260685) (lf 3260685))) (node (node (lf 12282290339) (lf 131950321795184) (lf 12282290339) (lf 12282290339)) (node (lf 7047028807) (lf 1144034160575987790) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 87970459942926) (lf 909411) (lf 909411)) (node (lf 3375445) (lf 7010609525898806263864) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 118759604551736) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 7527082324569524437036) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 8855419057754612645974) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 1153024868229808142) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797105876965343236) (lf 819749693805658117) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11289650596080848748562) (lf 9371972904725949218860) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 6107619411) (lf 1080990362460094566) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 7674638250666331865110) (lf 2007219) (lf 2007219))) (node (node (lf 963870386017198214) (lf 981884783385329718) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651826838) (lf 9372026952319524274228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558312547387064394) (lf 1022408385884373028) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2089087) (lf 1153012774809681952) (lf 2089087) (lf 2089087))) (node (node (lf 6509830169) (lf 1026940570734198874) (lf 6509830169) (lf 6509830169)) (node (lf 1441185969646010400) (lf 8043744298613848326220) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1892455) (lf 1153009474932572172) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 1153040262869221412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106501) (lf 3211625) (lf 118759872987196) (lf 106501)) (node (lf 33538124849165) (lf 8412535047308448284716) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124496039062568972) (lf 9372026971011221946454) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523751535) (lf 1153049057485979662) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 1035922479140667397) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 8855256909476329340980) (lf 33538930286629) (lf 33538930286629)) (node (lf 1531287650886516756) (lf 1022421578413490188) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 958565) (lf 7674701301061115166742) (lf 958565) (lf 958565))) (node (node (lf 10805780629) (lf 112159246368844) (lf 10805780629) (lf 10805780629)) (node (lf 833265998702641304) (lf 1026920777310126134) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1144037465621479638) (lf 972878681226281016) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1153061708313116862) (lf 8560118000500578123808) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1017911383462019235) (lf 123154228772960) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 97926681079912863791333380) (lf 8486511192379956658252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 17181016076) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408183) (lf 6936804530807277813808) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3506547) (lf 1153030369411907652) (lf 1630343)) (node (lf 1062952877965025420) (lf 963864884029276204) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12322785372643846045710) (lf 1035947769116541018) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13577312605488510795824) (lf 7969840197942238478356) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 819754097288069172) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1026919677798498356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 15234875406) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798647) (lf 127553416003606) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111115) (lf 1144026464598868044) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 8486484158687564480566) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025113761) (lf 15235334214) (lf 123710025113761) (lf 123710025113761)) (node (lf 3514795) (lf 7969885240535582031904) (lf 3514795) (lf 3514795))) (node (node (lf 8412490009117514285188) (lf 1144039658738401380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768226848774) (lf 1135019264605880396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789388489) (lf 5903651735997144842254) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260743) (lf 107763951239216) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646737) (lf 3473789) (lf 999917878491414608) (lf 1646737)) (node (lf 3288703017) (lf 8412697176895033917484) (lf 3288703017) (lf 3288703017)) (node (lf 101553901350691461298454544) (lf 9298194964217533874272) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445818464107210014928) (lf 999883789738131478) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3556974613) (lf 1080962875676033076) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407757334) (lf 9371927873127721943092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 124809469149206) (lf 66526426882073) (lf 66526426882073)) (node (lf 1024123) (lf 999903581216161818) (lf 1024123) (lf 1024123))) (node (node (lf 2214813719) (lf 139646433083399) (lf 2214813719) (lf 2214813719)) (node (lf 8523341879) (lf 1035927977907241014) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 140753059471464) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 1153012775078117412) (lf 3227925) (lf 3227925))) (node (node (lf 8486322021408760414342) (lf 1135039055815114759) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352521) (lf 1080989262411497550) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 7305658328797149446158) (lf 614443) (lf 614443)) (node (lf 3490133) (lf 103366441533496) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 127555697705016) (lf 1138823)) (node (lf 15637881001) (lf 8264952087519248678956) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 8486511197877514797142) (lf 6107521035) (lf 6107521035)) (node (lf 16175177957) (lf 1153025967741452302) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 918828890909671468) (lf 11611021453) (lf 11611021453)) (node (lf 12148170899) (lf 1080958476622889004) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 9372081023002843512934) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 6936804516513626652694) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 1035927978913873974) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136309) (lf 7896125297933001785398) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388194831515674) (lf 1044959919126413348) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832075838) (lf 7674638256163890004000) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 15100813465) (lf 1080983764853276677) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 8855401037858544992332) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 101164465455116) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244331) (lf 101166210285606) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155205) (lf 3457387) (lf 17181409340) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 9297978762848117375020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 8412724223781565628506) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 7674566191972782178324) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 1080958477495304236) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337380) (lf 918833285265195060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788998) (lf 1044959917515800588) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549813) (lf 107762206408726) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563942553) (lf 1035940073541779532) (lf 14563942553) (lf 14563942553)) (node (lf 12819341467) (lf 1135007169977630774) (lf 12819341467) (lf 12819341467)) (node (lf 139653010940118) (lf 15235219512) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304358904033) (lf 103364830920736) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 55528894341157) (lf 1144037459580928096) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 9371954907919625748556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 5682272792713718054926) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 999900284157624368) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014184452) (lf 3408249) (lf 14899773508) (lf 79791760605869320014184452)) (node (lf 12819243151) (lf 1080958476085739564) (lf 12819243151) (lf 12819243151)) (node (lf 1712209) (lf 9298239996915272777818) (lf 1712209) (lf 1712209)) (node (lf 141303419363537) (lf 1153030366190682132) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3422773267) (lf 963869285229969460) (lf 3422773267) (lf 3422773267)) (node (lf 9002857884217955877012) (lf 1144013269854961716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1022399588717477908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 6051252716781923729434) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403094669) (lf 125353251864654) (lf 10403094669) (lf 10403094669)) (node (lf 16980091061) (lf 9371927874227233570870) (lf 16980091061) (lf 16980091061)) (node (lf 141302345441441) (lf 15235416144) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211529) (lf 1153030366995988512) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 126452763656294) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 1026938369496236110) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8855486620552901755048) (lf 84671925010446) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440973) (lf 114361021104176) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7379454317793767374980) (lf 3383707) (lf 1044957173300133968) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 9298140892434703007788) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556881) (lf 1135030259722158176) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445818464106941382832) (lf 6789122477532624715798) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 810731505810817156) (lf 1135006071070359604) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 9298167918430513791028) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 1044959918455324698) (lf 8120901705) (lf 8120901705)) (node (lf 1711436586065756268) (lf 1153035864151556122) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 4228128791) (lf 1008923973335646294) (lf 4228128791) (lf 4228128791)) (node (lf 17114325175) (lf 9372026953419035902006) (lf 17114325175) (lf 17114325175)) (node (lf 59930430971973) (lf 1152999579327774732) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326231) (lf 1153022670682914852) (lf 3326231) (lf 3326231))) (node (node (lf 7046766631) (lf 138546787581957) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 126451891093582) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 999895883829346318) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 7674701319752812838968) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3457381) (lf 1153049060304551992) (lf 1204363)) (node (lf 1417261) (lf 810742498980167724) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 8486529212276024311894) (lf 14698504387) (lf 14698504387)) (node (lf 16980484325) (lf 999913476015652878) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 963864887183458348) (lf 1171471) (lf 1171471)) (node (lf 1466531) (lf 1144008871808794668) (lf 1466531) (lf 1466531)) (node (lf 5973368901) (lf 1144052852273938552) (lf 5973368901) (lf 5973368901)) (node (lf 2007157) (lf 7674674279463350894614) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 1080963975187660854) (lf 5972893717) (lf 5972893717)) (node (lf 8120639541) (lf 8486421108292781178934) (lf 8120639541) (lf 8120639541)) (node (lf 122060489244826) (lf 15235072038) (lf 122060489244826) (lf 122060489244826)) (node (lf 141304358887647) (lf 6936804522011184791584) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2617548835) (lf 1135026961791287386) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 8265123241897275113548) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 104463000387596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244337) (lf 107763280150566) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3441009) (lf 118760007204926) (lf 1105927)) (node (lf 97318390243469) (lf 8043699245025388494892) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 9298167939321234718810) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 999889287162134548) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715087) (lf 1135001672419213317) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 8412634130898297126964) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110882003) (lf 1022407284896333838) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523817079) (lf 1153030366324899862) (lf 8523817079) (lf 8523817079))) (node (node (lf 6107127827) (lf 112159112495180) (lf 6107127827) (lf 6107127827)) (node (lf 104466222563482) (lf 8412679167994082541622) (lf 104466222563482) (lf 104466222563482)) (node (lf 193520556769360) (lf 140749837393976) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304291786976) (lf 7674701306558673305632) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 88255274414894044227608580) (lf 1035953267681312868) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630279) (lf 9371972922318135263308) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 6789077437138304417806) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506497) (lf 7674692308155511570480) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1384583) (lf 3506553) (lf 1153035867104346182) (lf 1384583)) (node (lf 16040583335) (lf 8043744281021662281772) (lf 16040583335) (lf 16040583335)) (node (lf 44535523155985) (lf 9372081016405773746266) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057856689) (lf 14899380244) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403111059) (lf 1008905281637974068) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796967) (lf 9298122882434240004148) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1044959918052671508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295513) (lf 87971265249306) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12684894357) (lf 126452897726542) (lf 12684894357) (lf 12684894357)) (node (lf 12685058221) (lf 9298167919530025418806) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564909216) (lf 124809469689944) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326217) (lf 118757993938976) (lf 3326217) (lf 3326217))) (node (node (lf 10847144912192706764806) (lf 1135033558995271782) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1646665) (lf 1035947767908483150) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 6789122473134578204686) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 14899609648) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597722763) (lf 3506559) (lf 17181638744) (lf 9597722763)) (node (lf 132503030833297) (lf 8855446056262632734764) (lf 132503030833297) (lf 132503030833297)) (node (lf 1008921229187940496) (lf 1035953266674679908) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958515) (lf 7969714098252183502870) (lf 958515) (lf 958515))) (node (node (lf 5838659603) (lf 1144013270325116980) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669463) (lf 1026919679140855860) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509721) (lf 1022421579755667488) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436585663037500) (lf 17181130778) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 4228079631) (lf 1080981567373705302) (lf 4228079631) (lf 4228079631)) (node (lf 4228325425) (lf 963882476215320652) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 1153002877862707212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490079) (lf 104464611000356) (lf 3490079) (lf 3490079))) (node (node (lf 3825606697) (lf 139646903238776) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1135039055815114830) (lf 14564270277) (lf 14564270277)) (node (lf 130857723248842) (lf 7231952417295469838350) (lf 130857723248842) (lf 130857723248842)) (node (lf 3359067) (lf 7969876246530466807864) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286739) (lf 3539291) (lf 114361557975096) (lf 286739)) (node (lf 12416524455) (lf 1144052852273938439) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 8265123247394833252438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194605) (lf 1153022669206519822) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 138547525812229) (lf 140753059430504) (lf 13624369291)) (node (lf 3557187603) (lf 8855464070661142249516) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1135032458745413732) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 6789149499130388987926) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145171) (lf 100064618463286) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 9371981916323250487348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905540248) (lf 124809469231136) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140754468896956) (lf 6789149504627947126816) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1288063580033433614) (lf 1144031962157006934) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 4094042145) (lf 112158239735884) (lf 4094042145) (lf 4094042145)) (node (lf 9003074085041039229092) (lf 6789122472035066576908) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227941) (lf 114360215797796) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3424615) (lf 1153025970828460092) (lf 1597603)) (node (lf 26941055082509) (lf 7896026213243641315372) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9371981935014948159574) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 14899331086) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 981879285827190828) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579221) (lf 8043600170231632674868) (lf 31339638579221) (lf 31339638579221)) (node (lf 1531287650886631444) (lf 1022408384273760268) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 8389566565) (lf 103364159832086) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 1135007169977434119) (lf 10805780631) (lf 10805780631)) (node (lf 833265998702641304) (lf 963870381587415094) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202833862875) (lf 846777893270290488) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153061708850118878) (lf 7969822190140798730272) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 11208532131) (lf 1144034161180262490) (lf 11208532131) (lf 11208532131)) (node (lf 6778560579) (lf 9298140910026889052236) (lf 6778560579) (lf 6778560579)) (node (lf 62129454243941) (lf 118756651761676) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 1153040263003439142) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1171591) (lf 3391859) (lf 17181425726) (lf 1171591)) (node (lf 846773498580074636) (lf 918828890037256236) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139599) (lf 9298185953719744233562) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129454063665) (lf 7969822183543728963604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 1144008871808172039) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 963869282075787316) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1022425976594284558) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 999917874599100438) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 1144026463994478597) (lf 14698111115) (lf 14698111115)) (node (lf 4094074925) (lf 9371909859828724056118) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490649) (lf 1022425980218163268) (lf 141302345490649) (lf 141302345490649)) (node (lf 3416479) (lf 107762877497376) (lf 3416479) (lf 3416479))) (node (node (lf 99517413531813) (lf 1135032459349426276) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 1080976068808933452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404901) (lf 82472901722126) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342661) (lf 104465416306736) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3391869) (lf 140752388145222) (lf 1646725)) (node (lf 130854635831438) (lf 9298122878036193493036) (lf 130854635831438) (lf 130854635831438)) (node (lf 62128917192777) (lf 9371972933313251541088) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314353) (lf 7010456384819777716246) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7748434236364146507923) (lf 1035926879268028468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 8855419039062914973748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401625) (lf 1022425977131155478) (lf 5973401625) (lf 5973401625)) (node (lf 13872496543863466033208) (lf 101165404979226) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 103364831690892) (lf 138547391594574) (lf 103364831690892) (lf 103364831690892)) (node (lf 516151) (lf 9298185933928534933558) (lf 516151) (lf 516151)) (node (lf 843875) (lf 15571116136) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 17181179936) (lf 3162383) (lf 3162383))) (node (node (lf 15503515811) (lf 131950456012912) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 123153356161102) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 999887087736193038) (lf 909387) (lf 909387)) (node (lf 3391829) (lf 7231970454783723536440) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 999917876880801848) (lf 1138821)) (node (lf 15637749925) (lf 810742496161595436) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 981902374564741206) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 7674701296663068655630) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797121270329483268) (lf 819749699107340332) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282405043) (lf 8855473077860397006892) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 9298240003512342544486) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 96767089967126) (lf 2023651) (lf 2023651))) (node (node (lf 963870385950048390) (lf 1026920779524898870) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 1135006070466347060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558312547387064346) (lf 1022425978070679588) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1720444884832141422) (lf 6789194540624220913696) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 270353) (lf 1026940570868416602) (lf 270353) (lf 270353)) (node (lf 1441185969645944864) (lf 8265105227498765598796) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 57731273252903) (lf 90169349013516) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 14899511332) (lf 3211559) (lf 3211559)))) (node (node (node (lf 172037) (lf 3309929) (lf 999917877149237308) (lf 172037)) (node (lf 90671650296583557193433100) (lf 8486322023603420708908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531337228) (lf 1135024762164019286) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584211023) (lf 1153003977911222292) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 1035922481221517356) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 819754096281436212) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1022425976460066828) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 104463671476246) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 963882479503720524) (lf 12416393365) (lf 12416393365)) (node (lf 101717040758936) (lf 1035927976699084854) (lf 101717040758936) (lf 101717040758936)) (node (lf 123160269373654) (lf 1022435875017654328) (lf 123160269373654) (lf 123160269373654)) (node (lf 1148553160883421374) (lf 1153022670414479392) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1351717) (lf 123154362990688) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 8855446073854818779212) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 5903624714399380570126) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424567) (lf 7010591507102250238000) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204817) (lf 3539315) (lf 1153035866970128452) (lf 204817)) (node (lf 1062952877763625100) (lf 981879282807193644) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920481182758551566) (lf 9298194960918998990938) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312604388730732592) (lf 103364025614356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812111379) (lf 918833288956182580) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1080962874132250676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 124809469083662) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 17181098006) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797013) (lf 117656804573262) (lf 10805797013) (lf 10805797013)) (node (lf 1423205656064065580) (lf 8855419040162426601526) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 141302345490593) (lf 124809469542470) (lf 141302345490593) (lf 141302345490593)) (node (lf 3547567) (lf 108862389141536) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 1080990363332509798) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1144026463994839116) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 6789095451536813932558) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293511) (lf 1153029268558086192) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384601) (lf 3506557) (lf 1153040265822011472) (lf 1384601)) (node (lf 3288702993) (lf 8486484153190006341676) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461164236816) (lf 1080987063925211232) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9445818464107210014896) (lf 1153006177068728342) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182836929063844724740) (lf 98964972961844) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730988573316399126) (lf 8412724202890844700724) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288969) (lf 1044959918186889238) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 1153025968546758682) (lf 1040507) (lf 1040507))) (node (node (lf 2214813711) (lf 139647037456462) (lf 2214813711) (lf 2214813711)) (node (lf 1564855) (lf 9298194941127789690934) (lf 1564855) (lf 1564855)) (node (lf 1859779) (lf 5903597691702104670220) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 6936804524210208047140) (lf 3277077) (lf 3277077))) (node (node (lf 2751782949) (lf 1135039056553410672) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 125352379449422) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 91268994875406) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539285) (lf 999902483717783608) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 17181376568) (lf 1204359)) (node (lf 8560118009301034123428) (lf 8412526040109193527340) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980291) (lf 8855446079352376918102) (lf 13758980291) (lf 13758980291)) (node (lf 16980517101) (lf 107761669537806) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758505101) (lf 918828891043889196) (lf 13758505101) (lf 13758505101)) (node (lf 1499315) (lf 9298239971626505338924) (lf 1499315) (lf 1499315)) (node (lf 14698569923) (lf 1135039055815180400) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 7010591492808599076886) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 1080963973643681797) (lf 3825410071) (lf 3825410071)) (node (lf 8120639543) (lf 8043699250522946633782) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066907) (lf 1022413883576811558) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529086) (lf 96767761055776) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15100813457) (lf 1080983766396960858) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 963882478497087564) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 999900281741705228) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375405) (lf 999900283486535718) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3285391) (lf 140752388063292) (lf 1220741)) (node (lf 90673421238057828838834188) (lf 9371765739143089799212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 8486511200076538052698) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 87970862596116) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436088337) (lf 1080958477629521964) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337364) (lf 7896125296833490157620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713788950) (lf 1022399588314824718) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443547829) (lf 7969885235038023893014) (lf 16443547829) (lf 16443547829))) (node (node (lf 14564139161) (lf 1080976069681348684) (lf 14564139161) (lf 14564139161)) (node (lf 12685041819) (lf 1144014369366589494) (lf 12685041819) (lf 12685041819)) (node (lf 139652943790294) (lf 12349038648) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304224686305) (lf 999902482107170848) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88253503491431971867082756) (lf 1144037459715145824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 8486529206778466173004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227497) (lf 5903633721598635327502) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375425) (lf 8560118009296671146032) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1106053) (lf 3424633) (lf 17181474884) (lf 1106053)) (node (lf 16040583345) (lf 94566053691436) (lf 16040583345) (lf 16040583345)) (node (lf 44535523156041) (lf 9372026973210245202010) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 999913476418306068) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 963869285364187188) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 8043744285419708792884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 1022407285298987028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 6789122479731647971354) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684845205) (lf 125353386082382) (lf 12684845205) (lf 12684845205)) (node (lf 1548461) (lf 8412724203990356328502) (lf 1548461) (lf 1548461)) (node (lf 141302345375905) (lf 140752723771472) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227913) (lf 114359947362336) (lf 3227913) (lf 3227913))) (node (node (lf 10846928731713944436742) (lf 126452897874022) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8486466154191170060422) (lf 1135024762163740750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 999883789201260558) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457357) (lf 999913478297354288) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1006739467) (lf 3408255) (lf 140752388227152) (lf 1006739467)) (node (lf 16174686381) (lf 9371927868729675431980) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 1144037459111116896) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818463007429755056) (lf 7010483406417541988374) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1237015) (lf 1135006070465789959) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 9371954894725486215220) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901657) (lf 1022408385615937568) (lf 8120901657) (lf 8120901657)) (node (lf 14020088513050675347516) (lf 999917874867535898) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228128783) (lf 1026938371710943318) (lf 4228128783) (lf 4228128783)) (node (lf 4228358201) (lf 1135007169977974838) (lf 4228358201) (lf 4228358201)) (node (lf 57731139018789) (lf 6789068428839538032652) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359007) (lf 7010609514903689986084) (lf 3359007) (lf 3359007))) (node (node (lf 3288670245) (lf 138547391594616) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1135033558256894030) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 1153018271159943182) (lf 1958115) (lf 1958115)) (node (lf 3473751) (lf 104465953177656) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335435) (lf 3506533) (lf 7674701321951836094524) (lf 1335435)) (node (lf 26941055131685) (lf 9297969755648862617644) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504331) (lf 1026938370838528086) (lf 14698504331) (lf 14698504331)) (node (lf 15906676941) (lf 1153035863346249742) (lf 15906676941) (lf 15906676941))) (node (node (lf 5301739535) (lf 963864887317676076) (lf 5301739535) (lf 5301739535)) (node (lf 1466515) (lf 9372080991117006307372) (lf 1466515) (lf 1466515)) (node (lf 5973368853) (lf 1022395190134030348) (lf 5973368853) (lf 5973368853)) (node (lf 8389599349) (lf 7969822184643240591382) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825475609) (lf 100064484589622) (lf 3825475609) (lf 3825475609)) (node (lf 8120639529) (lf 8855355989767643299894) (lf 8120639529) (lf 8120639529)) (node (lf 122060489179290) (lf 1044959919260631078) (lf 122060489179290) (lf 122060489179290)) (node (lf 141304358887615) (lf 7010591498306157215776) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2885984291) (lf 1135026961925505114) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 8412697194487219961932) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 1153025967607234572) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309873) (lf 1153030367398641702) (lf 3309873) (lf 3309873)))) (node (node (node (lf 122887) (lf 3457393) (lf 999917877283455038) (lf 122887)) (node (lf 103915728511117) (lf 8265060173910305767468) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 9371954915616207143002) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 1153012774004375572) (lf 1958119) (lf 1958119))) (node (node (lf 11879456911) (lf 1135001673023848492) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995733) (lf 8855355988668131672116) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 1022408384407977998) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 7969930271034297679894) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107127819) (lf 112158239719431) (lf 6107127819) (lf 6107127819)) (node (lf 12752224410) (lf 8486466144289054965814) (lf 12752224410) (lf 12752224410)) (node (lf 193520556769312) (lf 1022431477239513148) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304157569248) (lf 104464342564896) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 99517145063587) (lf 1080989263820882020) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630151028807) (lf 8855473095452583051340) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642281) (lf 7010438366023221690382) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522881) (lf 103365904662576) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646727) (lf 3539321) (lf 999917877820325958) (lf 1646727)) (node (lf 16040583311) (lf 8265105209906579554348) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412361) (lf 8486529217773582450784) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419347153) (lf 17181081620) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013723795) (lf 1026919677798285317) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 9371909858729212428340) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1022405086409916438) (lf 1777753) (lf 1777753)) (node (lf 66528440164409) (lf 999887088541499418) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12684894349) (lf 131950321729614) (lf 12684894349) (lf 12684894349)) (node (lf 139100905971885) (lf 9371954895824997842998) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564843680) (lf 1044959922616074328) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178765) (lf 999917875270189088) (lf 3178765) (lf 3178765))) (node (node (lf 12282306727) (lf 1144040757645852677) (lf 12282306727) (lf 12282306727)) (node (lf 4899528773) (lf 1080983764853276750) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 7010483402019495477262) (lf 893027) (lf 893027)) (node (lf 3490127) (lf 127555160834096) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10403029131) (lf 3539327) (lf 140752388292696) (lf 10403029131)) (node (lf 1080961228892078224) (lf 1008900882584829996) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823225868432) (lf 9298194966416557129828) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974931) (lf 87970996813846) (lf 974931) (lf 974931))) (node (node (lf 5838921751) (lf 1144013269854748679) (lf 5838921751) (lf 5838921751)) (node (lf 105015642841239) (lf 9371972909123995729972) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866687688) (lf 1022425977802244128) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304224719085) (lf 140752387784730) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4228046863) (lf 117656804851798) (lf 4228046863) (lf 4228046863)) (node (lf 4228325409) (lf 981896874993238092) (lf 4228325409) (lf 4228325409)) (node (lf 134705812644037) (lf 999881590043754508) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522847) (lf 1153025969217847332) (lf 3522847) (lf 3522847))) (node (node (lf 7046832169) (lf 139646433427463) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1144046255204073550) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 7305739393590442262542) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 107764488110136) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p36453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c1ab910ea2ab0a7c01451418c5a4504898515390ee45463a387ff229d450643b87470ffe2b448a08ae9229f103c850514d8c0e21cc3a88839229709c4325510d8b4e164a2b1c62d0ac615ac2b68afd16061b142d3910ca2930c0443c5147852e0d0a89cc6ef0e2a436489c51458cfe16628a0c1492281450e2b78571005145068a08ac10832181c31686ef03c644c4439875110ca424c29083450d2a17f43118b0f0d521bda8a0c6070c5a116c138864d10721d4489fc8732263166436286c922622c0a89ec6c70b3144ee42087d6a2730d948958aaea26f44d4560840b08b6181c1d58428a26b188c3845133a22a10b2898c1eb155d1c5e38b86f6a25f192c896c86710d220ea895c297067544a684d8838a24f189c2fe5125881a1bbc890512386b61c2a890c8770e8e1ffc439875110ca1bd433d850ca23718b4889c6ef0e21209e138864c8e1f15ac359861d0b0d09762b586210bf9078e12e86411622209c2f8825d04061c3c587820503c618443078a1d1582441e04c824aa20b441c43941e38be217dc12e820904061c3c58787170c822c440f186ed040a18a438888730ea2219437b834504920d2c50e47178d3a1a9c2c38afc8e1f097438786411622078e36286c91606078c557470f8e2e1c3a413c36903be2aba38bc25d03be2abc1b486ef04ba080c104910515fa159431481d50e2e21e43a4882703c218ec5818b092236164a180c859104d097612e830115d2079c3208ad11622103c889510da21a164a88dc5a50b4e441457e51139606446c889511f878a165288ec8411005446641488410fed444622a864ca21f02641274301860218fc58150d582560422180c25d06021b340f28aae860316342b3825d034e18a42fb85f103aa18ec1808afd221e16942ec859307fe209c414858b0e921d2c34588790fee166458890d515a20f14888852b15b50c061808b0f0c762c24301856704ba069c31481d50b4e1a9c2c988230ea2205c41c88650af6180c37686290be21bdc3258345044a09ac1248a1ca21f18ec5848301161e09740d385f70be2443c2c350d5a222149c2958af321aa2b6a88bc489096944462fc851aa21f4474387c64116210c062b3825d034e18a40ea83010b2616948828afd0b4e1c3a882c5f70be24462180c8230ea20c04387c63b16111666377870e8603190c2c685f70be216641808afd0b0e42bc2c543019072205c2b386290bf217c435683008b3320e440b85670c5217e42f8869d0d662bf4180c5a70c0215e41d283ab158210ec22a864884bb18a42fb81d511e2441431f863b0c822c0c5848b110ace1b148878adb0b324444180825d15d2124434d911d222e2c3a88ec69d0d8a1bbc31486030e1e21cc3a888650de9446e3a387ff2141445e3598afd0b4e445c2c9510f8c7e2c0c3208b110d8a1bbc2b38ad10c5207541e2910ea22f1904588863f16061b1488b510d8dde4432888c63f1606190458886c50dde159c31d8b0915a218a40ea911104ba2ba4248852515e61184387887310f21d443a4880b104e16541de84d909be14f212ec48b15a2103c3208b110dde18fc581825d11e2444c3a387ff0a2a04ec8548342a2271b143778629222544663598586a22b1ff443a87d2a22721dc38751118c7e2c0c3208b1104ba23c4882862903aa444c5749111090e1a64184911509b604dc19851178dde18a4886511595a2103c31f8b030c822c4436286ef0ace18a40ea83bd0b2a20943a387ff0a19444636286ef0ace4442889c6c50dde159c3148491222313741de910f8b2a4436413874910f21c3a885c50f0df644263fe910790ea2192882c63f03d9166602586db0b3207b2881c0d701e91d6641b8758a20300ec040843501350b5e01c8203034e073a166c2cd0d1a0b5a87fc2f9065d43f6248851ca1f70a4419d50f982121b6c08550f7851e0c22847c6d9211d43d61fa847ea1e712f4260869aa1e300dc0978074a1df069c0e64f53809a43ba7a2cf451ea60f7c7a44f4587ca0fac7a250ef873a0f4a876d08d07b20fcc1fa843aa1d7012c1038074899b10642fe44c9899a132434d50e98c7e0992873c04d07f201d2872cf6b0c8e3d6a871c23f04fd43860a7815305a91e164318784a1bb080c86e50df8266066286ec04b034e07b23e4c8610f9111c62388074a1b718743598704a1b31bbc364836d0e2d435e2018074a1ab122427084b4a1a721d440544818e8e21da23dc47b00da1202868c4590a8142d62b286af0c1a42d2867c3130719433614882d4a1971ff424583ab0ea21f9425250c989c214f22c2c56b0b09431e36d869aa18b106429050c38dde18d4207870f0cfe14323dfc62308321c2c34585208e9f1d3c3df50c1a136202a85fc0ff030142f6312870aa1770ebc01450b98d5618441a686f6a16f1bbc38987150cf2177437b50b5836a15f2859c8730ea2214c18e90b189e21b9a857c3ff0bb142b637787fd0ffe1d443a3886510ee1bd42ee870e8657064c278853e86530cac0378328a1571a7c30786f6a1530a5c14e81eca14f13a436090a58d4a428e18e86e6a1431bc484fc48b0a1942763db909b90ea21ca84cc61106961bea84bc8050e261d3443e50958292424e29090918d320d02847c56d0c7e07ac2d1508d873a0f6a845c6d50e5d422620583c50895174e034806f04fd17462e880730ba5) (ReplayFast.packedGroup 6 0x1bb42958adb0c36186430a8a1d15822bf420585650d4e1bd4432886b10da1d443a4874b0fb620cc40d87d7089642242f7842b077a2c0c11186d10af616942cd51e788c211645848619158145560f18b11237a14ac56d8ad111e215b42b78b0307b60f146a6511f83c62c448de88f111de19661b986410cb111368de81e316222b442938af311e223bc2ee85e70c5218bc3198b0916060dcc2b686d10e52113432cc5fd0a32107c20e9155068511362b686ed0c36186432c8661143a2b042cd8267069611641de809d0df6113443290b790ea1f6a28ac567223d078e28a87ff0e8e21dc3fe875110ca078c58786ef06d6462c85b8aaf23cb0d148f1c29706de0cea8d5d1ab0e2947863a891df90ca1e5a8eec6c50c6216628b9c1eb04c9145628a834522e5455614e9154a2e7078c58786ef23561c54439875110ca45ca8c3c5fb0d2a14828c2c3c50b2145168c391448a2b145447888ef239e2ba484bd1832141078e1ad81e3235e0d6c377918506760d941b78aaf0d92425c28ac14915d2460c09d86ef091614528c2c1e306b645f6346870a83c70d6c47885f10be617d42ff86230c2e189430e8ac11612287457e81e3212a2ba4206917d028a4614134826323b702fc05151858276078c31686ef06de2abc86c8877229a1d1c2d285a70ffe46128bec1e30c5a0cfc1a0836f0d262abc138917d21b142561ad9094a3b3174c8ebc21106614756267830ea3a70ffc03a51d188aa169433651cf8682424c14e829f22c5473638391cb8d1a0cea3acc75900a91c563778714a3930d140b251c7891a12da396c3730e59471630c866ca3871a4c19d51c18c5a166241ac8350bdd46fe31c8726a37b204c84151bb8c76098a8dcc63b0bf946de3698726a36b0f14833516f8dda1b1c38951618d320a7414f91610a45204e4098ae922de46ce0a491a98a3a1a641a1516f90262ba40a4836522de4624588516f8dde204c57491a9161e147c28e84190d322b4456083412322183c1a2916ea3631d1c43351a98a3e14742fa868b2245442e22d864c902746a4588910b02761bc440991b106ae0d0419f868d053a0a5c14f8365155e462c85e88f111de2c3c8908ac10132450439c861b08e61102890c6f1081a183c89051b1a3522c443788813143a46c4560840d0c2646d458791b3068a1bec43287510ffa42828dac40d0de21cdc584862d0e2a120484f517d90e61d4441c864b0b4a169c8be51b3869640ca8d8d1a92362188c30c8738a36328748d48b11221604ec37891ab23622c3c308834b22de1c528d8c35b235f1c2c8d6c68d068146ae31a8ad0a353442c8d3c13b231146968a085fca3130dcc3209188a3471bcc39c5179a2f21fd28d0c3730c820cec349872ea33f0d5c8bdc62722f5461628a8b03091a167436b8adaa2f70264126510ba30a2c3c409917b0e6a2c2430186f106e6190439786930da60cec56d8345091a442a8cec8750ff945ee8c28b0f230e1bc458891450ffa1d4443287150bba45ea8a2c6f10a22143c2f39144a30b1bc440987330e6e2c44584862d0e2a21dc3a387ff23091c561b58714a3370dc419451938dde1c52409c81306b6464c57481490a3a147c34591978bea1c2a8c9c81315e61bc48c98ac1081a465484f881315e61ff43ff87510e8e202c43b91971612118c8ccc1930a81465e3988b1106d646445685195881a1bc41ad90db15fa182c84f83ab0ffa1d443e9842908b22b428c9c81306b6188c385868d0682204c1ad862309161c2c34686f10276143c3ff874710ee0cec1b28ad123220dcc58851918c6a1c52409c8132105463e1c7918d90ce21a43dc51898e5e410e3498342902746244099042a3171b2438951878dda21cc43b87510e8e21943ff91869027462439d873f06ce18e48458aae8e9b1d34409518986e61cea8c3c5110a1e178433d86f4a30b14448c1c40f15a1460606e810e8a07138425b44ff89fe01c4281517f86e61cba8bec59d160545ee35486f48f2f1bec37a834b0d4e287412e8afc89b71e5c11a44d589b61a4426a517990b221e28bbc6ef0dea45d688287118dde1b1431887108b2b159c2ca51738d521be28b8c60f0dfb1aa437e516fa20a1bea8b6c7310e5145ae1b98728a2d30dd439451678412080c2c351658ea220cc2f750a98ad61a3414b90a921ba08242c348058e9a20128afc60f22731bbc89286f5218721943a887fd10e6430a892c40f0c6a1bbc33c867b0b321204286456390d21ffa0f1c8ef0ac6069c10181cb06ae457c587860303c6158c16b81a711de080c0e5825d0c5a23c489c8297053e2abc3649141158244945749163883e4582892c6030c5a44942cc513988121bbc47888ef068244e40a5912115d1052e043814b22c31074014515f8ac60b5c0d388ef0406072c8aec62122b70d648acc6b30e15450620d8417005144fe2cc848189021ffa898c69b01cb021c1d080e50051158e568862d0dde450450e91591582116c302840b0ac62ba489f875110722194326826b0e2e2c3c89085990cf21bd238bc3590c4a09222b1d159158218148a08a1d0c5a078c0ea85630e2e09742fe8afd0c4a2c3c35390950dde0d1437b8867090244c238bc1d50ac64564560860515a2116c8a08a1d0c5a1bbc2fa913110e61d4441c88650c9219342d2826b04920d141ac8717161d45668a08a1d22af)) (q (ReplayFast.packedGroup 6 0x1d0a3b6c8510ed91ea63e087a88f371f043cd477f8f821dfa3fcc8150ff11fb640a87ec8fb320543ec477d902a1df2417c8411069206e420883e9013216442b47a590b21e923f4c8590fd11f1e42c881a8f6b1ed43e347d18f6a20c23e2c7b50fa11e86404882e8f3f20243cf479190121e423c5c8090f151e5643187c48e8321843a0478d90c21e32342c84f0d091e0642686848ebb212c342475b908a1a12146c7a10519086e3ca821a834b1e040d240558eba01523aac75b00a91d4e3aa80548e8b1d4c02a400d8e8a00323a1c743001949a61d5860b0d5a10b4044824f24cf06bc2be510d8c56159c88647ff90ee21a43ff8512a3231bbc8c846f58dda1bd2855c6ed2155144637885108a1b1bc4286450f8de2143a289c6f10a2515ee2b2857a8afb15942be524d809a4932925c047249538ce2b78e32a1ab012486a51db808e476a90cc56d243148ce30c9232873f01341cf472d8c821cb287cc04921f1459e2b59166a20700dc881518180924602932c635227943be10190ee83db012c0f643d7809a0f5a1edc04d07b50f5602683d487a701341e943d9809a0f62846c04d2119073601c81cc835b15c40d643a38ade0e8a2d1c56d0b45042e024810a821f0124087410d80920432051c0470145026e01a809a81eb00dc07a4109809204222c3c56b0b0d16862b685a08b3f15b42cf459d8ada16722cdc56d0b35072e01c81ca83a700e40e941cf8072073a0e8c03903a10ed601d83b4876700ec1d943b980760ee21dbc03b076d0eee01d83baa1731bb485c45898ad616222c5c56b0b15493e023924ea4871bb49215239807248e2913c61b244d1d063a0800c88db0f84236526382de37da930c0850bf9497e02a80ef0ed61d5292ece2d02de3c0292dc493092a00a292ccf3b1fe60e247e25257804a007421052558742108400e849aa4a705ac0b2807f013549463188592a49f0304925524d873a0f52925c085014549261b78266a48f011c0258264a48b18340da8230a4871bc43778c5ca483013426a523f88161164227523da0360e247b4523b86ae05441264e3387ee0ff41d14daf9c6a36bc2248e32a473017400c81cea46f0124025830e9dbb3b7473f81791bc9219e84d88168bdf17bc43352358d4e182437bc6ed0ded1e664208798a46700d401d84730889427684e838c8df31bb437c523186e2486a917c48d0a1d1f7642087dca45b0dac8bac6ed22ea1bda915c1d504c548a60da860d0aca1abc1a38283062615ec40ec2b50f4f207442087a6a44f00d401c827704954896141831305d1488e0f78d1ea41b483402a522184aa0d0a90fc055241a023a90ec63b06de09a290dc6390e51486631b859c8ffb1ff443a880b0a79485e88a8428a42b210440e52138c6216423abc8510eae0152236c46d23f347e402a51fb80aa47ec0db521190362164435477190c21dc2423c869108e1a123b5c8630ed5483e02a808b241b1d843aa520b88f201d2904c2eb10f21ebe42c87aea40f1abc424c85910921a123b3c8610ecd446636584b522321642902c7e10ec3218c3b05203826a031c03a5201812a09328ffc98f131a01d28fec055037247ee3c28754a3f31d5c42887e28f0f21443c351f7a13a0e2a8fac13700e947ce31d8266a3e3045c09184b6a3df428435485e10de90e7e248839f07a547b6187830701ba04a408551eba30e17f28dec0c9033201c4241519586ae0cfa8c1c1531e7d45ae14f829d2281434e320916a8faf1b4431e87288e8f150437dd0d30ff911363a3844d15d21bec58787d70c462bcc8ca8ac08df747ac1a2844d15d21bc42ff86fb10ca219c43a88690ffa20348c191bca3cf031c0cc51bd889a2ba437881e3162246f4286848d15b614a45688af323ce46628f5c1e316221d1c2f883732387470c39451e9900212ec3fac8590fe94786270907c8fbf20543ef51df819601d28aac3ab20ad20a642088288e8f1d1c0f18b10a26f2194439c87510e6166288ec80d0a7d354e325826b04c5204e246850c8fb7032c242879780e609fa3a3c5f50fb62c3c376844d15d2204c2ff85f115a2103c3a38af30a522b6c2468797221214323a3c44d15d22b4420785f50fb62c3c37688130e4217fc2f891e70e8e354c28847478bea1f6c58786ed0bfe04ec19f83450e8e1bea6a9d1e10ff91f6e2268ae903c62c448de87db15e614a439987d71aa6427e32085fc9aa72b6c56888f10ada15bc58183db078a354a3ebc61d15fa189450e86171612078c5888ad1081e1ccc378835b226e1f5c88e909e8fb7113457486f103c62c448de835b0fb6188c30b8ac11612103423191950e420cfc09d85110ea31ff40c98751101615023edc35b03c62c448de911f0e421c743ed511f86b61c22419d1cb0e091f6e2fe869706751d2e8a185fc889b11345878749a37a23c447787490a320d6c8e74749889a425458745ef90d22032226c44d22aa447c0f18b11237a149c5798ad123ce17fc2fa85f10dda17bc58487491582187c57e86a70dea1d1e4338747101a46623a4c1e3162246f42958adb15a2149c579840b0e961d443ed844b21120ef458186d10e911d2e37691de8e931bb42d1859b03aa16943248839107620fc3a887470e961eac3ed88671022113c37a854102e619e433e817705de423c55745ef83c62c448de852715e62b448f385ff0be2) (q (ReplayFast.packedGroup 6 0x2d04412929916e51fce3f98b4e9fa71aa494643b1854620fc7e98b4f25124afc30f83b10832146c21d868b08064ba27e9cb6b16622d64151883f0fe62d041e2906707ee138483f47b58f6a01523f9c2a316d64a8495e8b7485471fcc41f80711fa604345a082a316e62dac598863316e24a645a7852716ea477443d8879105220248545299878a18cc36585670fbe213c2d4929d16c5484e27284b48fe72d647e98b4105462dcc41f8b6b16620f145b884e909fe24643f9906125564a627e9c2a316e62dac90985290a4a2dd45a791dd10ee158c7e950e788b20eac82742a38546439c5a08b3116e22dac94fc3c50d96245c48d84e509124b3c25a8b4f0fea149c43c926516e9439e151929f16d50a8e909883f05462cc2858c84f0dc621663f888528fe701cc038806d21ce101483042a396d62d041e2863316e22d64274869f0d7e1bb42b3848925de13fc25a88590bfe183c30892990fe61fe42d28b1f14620ec42c491b1108e21740e490b10df20a8c55652f39012169437152f19ec63d542598e82a5df13843548489096a1bd4976d1b10fe54bae89a90db163e46d45b152e98c3e0ec42c252e7908e21da972c311059d4ad64028780a5570fcc951c61d255546d61d59250a30b46c442a483f96d62dc435f92b5230a20fc1889289236a4a845ba91dd10f221dc4048563253a2dcc34f86e709be2cc48a78b4f0922146c2ae855908324a8a971c12902114b8609b8508a57f2c7c5ac8b3108f6116483b5185907e4afc8c252cb88aa112a95fcb6b16e24a7c5a08b3107b20f1496584e520c14a7e2948525257e2cc28c2c83f16b246145ba8b6b23ba21e440486c506222dc496f8b63253e42c634f90b0a5bf1a842d486e4a5bb0d141a48aad25b70524959c291068146168c292b2a23b4ac488e518596b220fc1888b6b16e21afc27886a3230a4b6637392d79012200296ac35306814b4e41b8a310c4e1be437a8345069218245568b630132072412752d184220c9a412c91712364b3a3efc40f091a209441585630fbe1fe4289845302f212ea967c3c50c66103c24686f10d96159c35490a1100620043ee88290fea2124229844b109e165425a809f07de07d40d184e7259b1d543c881d6a59704dc28252c9891a139485092c7896a1fd440052c5a5761442784cf090b1e3d8291ed23d1fc54b0e2d490e38c16438a928d25110c54b060e482cea54f21dc2b18862907f4a9c95a883f00de46d427e8b710bb242268449086a54f4ad441f806900de2dac5988b710bb24b045a083d9078a401483486e120c204d40958f551d7a05cc0b692a6a5832dac2948525257f2dd45a792bda2a6477295dd1090ded4ae630886f6a56f08040f98844a56b484c959cb4116b22dc42748b6b16620f641e284ff20c14ac62b191b110a14abe1d584e109121ab425252ad82021dc43a2521396b22dac5b8921316b22dd48ee887d06571d3419552ab8d661612909d2a12317064c2789295230920fe41f90829c33453c598483fa4262dac2b3883f0a4a149c5a08b7516620f6431891dd078a21ec8028829109e2dc4370850520c120fe5b58b4f1c322dd431891dd10f621e44148809231604345a0883f16e642a694e8b7116d62d8c2e886a10b5242a241fcb6b23ba21dc8d8856310f21b142b3883ea3172dac70c918b16e93f4e4318b1f1de30d6c89a4e19a4262dac2948b3107b204345a083c51d7a401470c8373207138660bf817b06fa38647788fd32553020c8ed52a79c323bc4952c08301454a8e064847e907f123437686a910920a04850883f0bc204ec37b834506814a8632091b6a36b2cc45b58b4107b246d294fcb73253b1acc94dc61d0e054a665b88b6b16c617442d49080a52f064c7b352958df614fa949c57925231294947c7ed103d4a3630786f4a317462c8ee5213a4262dc2945d1090df1212e22c884aa5132dc45b58b630ba216a484352878d3e4a1630792792507442437a528189e214f28c5c8770ac6462a93fc16f0a8149f63a6853ca4f7188c3815279891a49de206850ca4eb37a40ba8dcaa30b14ac8c25273a33a49c6405926f832614fa936c20b03a5175610985d4a4d7103c2865251894a48be3f48800a43f0374084518b96e2462c909cb590a1213c483e51ef8d4613c437151ed881a14428c5c525230b2cc48a78b4ea233135426984950211443e29290ed8922146a871c3ab0af142a636585910dc612cc769509984261762844d01b0dc241fa43ac7410e8921a627286e290c71034850446d808a11b2430c02d243d21662b3911890af48dc8f648518dda47ba427c6cb2309213602690ec909718cc84448458ace4942420c567242520fe377922e90271bc440948378dda426241ac04b215120c6313910e90471bbc8c548198186438a2bcc5650af103be01780ee8b23159c2c841b9806206e20ddc031037506de01881b6875b00cc1d6408b805a022a046c02d0119023e016808e8203010408040a1807e02820ecc04303b1076e02181da83af010c0eb41bd806206f20eec04303b90f2602283c8879701141e543c7808a0f1a1e6c04507991c4e37787128b27159c2c947e790d21f9a40ac86910311d6e43a875a834b21d40d247f190ea208a3e6c8750fe11eae43a87aa8eef21d43bb400d906e00323c4c8370f111d9641b87648f8320dc3e6474390a2) (ReplayFast.packedGroup 6 0x1c4a9b0c56d26bf1b5c34d535d8d6e16129adc5eb0a194d6603e8028a6af1b243618c98a6ab18d486c535381fe4d4627284b6a69f1394252534d8d9e1b0c614534b8c1e4aea8a2c0ff078a12ea856d0ad22894d260928108a68f07242c353458dae16729a1c5670d9a21229a0c29106794cfe207840d17094cf635586f8a677202437353398eb6219299bc07300de1422281c4890a054c3e34f928ca38f03fc8e351c381fe1b3c27091c6a26303fc36791c6a12b04ac08646858f521a12598c5a50b0d1c7e2f891c2878319048e1418d8e3e1c6c89885fc81c7038c1e0818d169e42549878b310e154c3e1ad80e2831b0634071930f16b20f040c98b7109e241ec7b29335826a1424999c06d0331448e35a9122a65f04cc197531b839220c296ec74d10b9386603484849ac70a4416840e38782038c5988e1896830dac8c84b318d16052428e491b86ae0d02071cb731c324c6c1e080e316ea246c5a086a925ba0dac37c910522dd246e354891d1232124487e93010a362cc458f85fb0c6a183c37a88652136166435d869b053a052a48bc4190292147a07ecec702e6388a071d2dd0d521bb437c886b10121fd43f48b710782245c48d8d6301c63d940c7818b26622d0424486c109ca12dc15384a7094a12d437380fd01de0f7c18f932ea663052487e40e3878235940c68b710aaa41ec2728b41092243f4369869b09ae038c98cc1270211484e2449212a47f18d48c88459263248fa997c76b0ea54c760e486210b1538665b98b4f0d52386458f92d38c1e4a0c4314e198d524b4c432919d1c314c6e39f818ca53f442443147f38bc21bd21e0d31d07821fcc5b885251682149c5ba8b3124ca21e440487f50d8e246427284890d461b9c37184b506220c742d283bd078a2ab45b586b506c21c2c2f8861d0c4a4c6c2cf869321de0b3a1e0c3c116e5117e0a491ce87831fcc98e8b710d3e14945a0852716ea2cc49328877236221e440487f50fd221ec3ee86c70c6a4a7c5b5845f07822d8c30486f4a65b106497a531da63a1cf40c6532b90f21c4a994c14921894c9e312932586c61c2a991c48909494c8636384e1263f1c4c860853ea63b2d643f9818d0e321c742958b3116e22d0427481930a7e203c3fa880926371b0435184890dc612d42d283bd078a166c5b5531982ee150298bc2910d354c5635484e10df217bc29f531382760d02987c733261d0a9e3f488091092129c15386e6a6230fbc1008825a3f211aa3f9c18d169e1fcc412930f96ea2dc435e8b31223318d488c48258e6614a438c871d16e22dcc5a08b31104a103c9558b6aa61b21dc985d1b10de94c2630486a70de9448e3119122a60f4a5493c5305838209220c6c18d21054c0e35e92bfa57e218a8f8c48b23e14c0620c851aa5ff1aa436384e125fb42cc29f52fb87360eca97cc6d10c7a1c9a97ac62701321102979c61106961bda95fc80510fa45e294dc6b1109147c635487d3a56242b428688770fa545e61b58712a2a745e425b50b3901a202c8d8909b21471bd42ee8598905b426c28687d38bce16623cac3ab0c161ab424484a50fd61f9490a87cd0af212d4151c5a5077a166a0c8c8050a1d06361518b3122a64afc5ba863503221a740c68b730d6a2dc455686bd0b3221e4404879516b214945a084e521451e5631a86bd216616620c6c58d031a2d64292845e895305241a0445f8d3a2d04932887910121fd4363868709122dc427286e325e612d20c6c69d0c6a245c48d8b710d7a166443c887710fa20248d8874d0dea18240c64191a2a64bec8a9819116624afc5ba863516e21af42cc8877236221e440487f50fd221ec3ee82a30d3e117c5b1860925f1117e5b8852516822cc41e0c5730d3e163448b891b09ca122437186e7096a12dc2d283e523e208041de83c101fa170441687a10ed61e543aa809f25de1a4422f8b1f08161174227445f8ae6247448c84230832187c1d685210b0a161c25483af01de42e40a381431462070c014419196624afc5ba863516e20a8c5ac85350dae06445b9927b163e4a6c3e98b62832318d435e859910fa1d3443c88090b1a4bd448b891b0ae6063634f84f10dc614fc29e86e7031a064422f82010eaa1e842e052fb96e61c0c84ac5f521294be696e86f6a5ef441437b52f596c61a9c3048635216f1bd4432909b0e291f4e305845908161ab41d584290faa1f4c3e390b70af2112c979c5a5077a4bbe31f859aa5d71fb443752cf86520c7480852bfa57e454a964c39707a54afe5b8852716b214ac5a084e909fe41f295ec74d24dd4a6630584e10d5a12241d584a5085244ec3f5515396620a8c5a7840f22a62d0429b86d10c7a4a645b892bd16e21a7424684e506b64baa94cc2a322a614dc31e86d1169e2d04598840f16e24a6495ed2ab16e51e063fc8780a5571a7c36092c909ca42841de880125e6166a94ccb7122a62d045a7929b16c649ec58f92898d42123427291b4a31718f436883f7080a166a104c2090bb5454e3f98b31169e14a45ba863516e21af488cd1530b3142a60b68eb2907f3d6c7aa84491bd11fce5ac85330a5e462c5b843b181ba43e2151cb3107620a8c41f8b6b0fe62d041e2906707ee42a23f9c7f307620a8c41f8071092213ec944851b0ab217d41fd83f5080616143439118a1530fd42ac47f396622d3c5b58b710fe6)))) (q (q (ReplayFast.packedGroup 6 0x535e2008508a9ab206c40151fb8ada47ec1d58bc72447169c5e051fb8b6616a41d58bbe9a2b47ec9118d14a9a70acc9e954d18cce1742a67c039006a093aa66c56b0ae250029f1c32927c60cba8fdc1fb03ea34326a7c19d23f5348e9ea8710996302bc05b8cb09a3f0b1c6a74d179a2e348c0f88d1e9a2f07fc0fa8d1699b333642598cd4a99701c40398330a8531804a1454c995f616a458054c7862e2aa26a7c56b0ae2353a634d4c718be16cc63454c78b5216ac63054c58d1e1a542b6856f07aa13626b0cd6d1ac21b8469d54c3880a175aa60c31d157952fe6828d550a76356a949c60b07564a4aa5ec48d0a1d52ee2b5856f076d1e863d08754a9730b7c66f54af806e52baa5bc3fb076d52d616b8262a967031423e4d5d8f1a1d126a7c20d039d33b66a78d5d096633b2a58c2770cdd52be06c807f228552b620186692957032c2414143828e050c01454a98c5a1af488953478d6e4d1aa53c397076d52961fb8504a947081c0f65103824a440aa50c1a703954fce24693f2a93f0a7419d549d8b16083c2c2549b8c4e093aa1cc6a12871195e33186570bf9526620c851ea2c31a648b05497891a144aa4ac36910460c5c99dd33b10f1524e1b8908aa9231b24889487390e6214aa47c6090b524b92a46c4f12239522e42986e6a6974d2c93c4677a5ee166233ac6770be219d2a44c61908e619b2427c567109d049e093810a8a2f1a6428b8342a90f442428954858dea442493554838ffa49aaa40c6fb250151fe37a947da30a1b8a93fc461081e18bc30186f510da219443787dd233a1d34227927f0a2106e60fd81b88e5f14ac39750b18c5e159c2d590b0a2c3148c20f9160a8f746c437b54798a2e473aa3bc5b30dc54bb697684b6a8eb21e440486e2a8e7426c8ee54718a4a43f2a37c7310e0950ee306831d036a50eaa36c5a70c56452a980c525260151aea1b86e290b31b8c42c8590a8d3122c34254678f4a202442482b7093e1b9aa32c6e528c7202441e54618dae166a8a5c6072295517e21484550cd951762e386370cd9516e31c91b6a8b31b842525457a7aa444a342d3fd05061a12a2ad2151005514e21687d98fb2207aa28c5270e4d513e10781d2a89b0ffc1dd544b85061d6aa24c73724f5511e402886f0df95116147869aa88709c41c554298c5a1af42d99429222542fe1b690bea5cb21ec43c9215101215ec37281af25c950b6135942ca85f50bc43d54418a4a134a41dc1c90c42092240ac815107550fe9fc8878a87b16cca1dc57b286e1b92a1cc5b30af150de40a8854a86b03240cc5433a136444aa18c29501e20b42a17c81b0c9550b60d78248a4cf0e94933542b8292124486253478c424d1aa14d1290c91509e07080df0d35111631f8262887b11142fa843ca84b0a741a054238b1e0762a10c6210b0d507e01680b30e89507616380f4a83718542eb479f8d6e162a3bac7c50ee91e0e31e872e8b6b1d543cf82748b5b14ec83f41b9808600c40ce85ad03b21e343c187450b6a06e29ecc07327b1506600381d6a66704d40cc51fd826a4ccc8fe43d987f20f62a0bc5f10bf211028fec1350a0d421e32390868b5b00c42d685a723f944be301912ea82b180c355941386921bdaa08c2d901fe4f14764540f8db218fc0f5859ca81b17d4124540b8c4a10de35a870a861b10cc21b85fc860b0c343498304a7f702ec9fd42fd8352073a179c2fd05e61a6aa04c583076d501e3c68782814301dc050457f8afe0edaa02c07d0176028aa01c6970d1e0c2aa00c20b039d44be89786f4a7ff08340e653fd85060c4c15a51d38076474a004c75900aa1dcc3e2810100120f1a9fdc07d01354fe640486e4a7ef1fe442e53f589c2318a9f9c6c109d212d29f8c6a10d7a1b9442d8853242a426c2bc93ef8bba444a9f6c6f10dde316a9f5c6c30d822d129f4c75b10a54f9e9088578a7cb04bc1618330a7c704bc16a4d4b9a96346c2c78d5ea7c30bdc08645c58eaa1e842e253df80d601a41984fd59e2e3f6429d8fd4a7bb1a8c3588b10a7b71b14388914910814f66038832ea7af1b1438892df27ab202443c53d3833a06da9e8c23d03994f3e1db843aa79b18243088a60a797064c8c990c10a814e7e8d6939ea7930a5c86341b1850a06c415d53ab852e4eaa9e3c489094d4f16093810c9bbf05e46ef53c38f4a0ada9e0c35b07814e861b393a0a77f0a0c9a153bd852e0c229ddc1d50d961452821c3732086434a9dcc69f0df14ede2449352a76b1aa495c53b3852e0dc41a153b1852e0dc419e53af89c214fa9d6c60b26e14eae1b78342a75315943568848a74f103421653a595e231840da8a7ca7471af438953a181fe1b3c9cb43c186e60f029cfc62506b21c129cec6d121a54e6e06e810aa73319fc2f3850ca72f0c4c9cac28305d54e4e1ab833aa7231c34299538f90fa21bc8c987130bba19e437a51698daa45a29c6c6250e094e2e14b869aa7131af49b153878d6a43329c2c1b50d5e15ea9c1c36d10454e061418848a6ff1aa437c51cb8d6a1c1238fd1cb0e3e1c129bec6d50c8245a29bdc6bf10914de62fe937783ca45029bac1b505694dce3048611150d45fe320917ea6e30eac2be536f83920b529b6c35325654dae35486f4a6d30d4c87d534186a64d02867c349219d4d9e18b86e6a6cb122c28752c18d6e4b029b1c6f5220a) (ReplayFast.packedGroup 6 0x2fdc96c86a32b82153c2a3852906a60ca4aec8343053e043caeb55dbab962152aecd1812baf0d9c5588b45063a139474f81751e4d5706ae995d106ca1e0c8bf86bb06a65704aeac36716dd574e1b38b72ab8318ac2d595c122cd57461b38a34a5b30d9c5bb4bf78c820a5c36a9493275614a4293813b004a215c0ea83532b9e32446278bf7160a3094351848b081e0c7427286c125b2144aae7d5cf18aa325c5fe8c2b0d7e573631995ccab9f18acae786a30b561afc2c98301105220f442d914b0dc6139453355cf98b2300461786cb2b9b0f143ef8594ab971bc42458846a2cf55d437290af863a2ac284cc6210f0619048bf86872132098c86e91670b0e42bc2c550998c4208ec2c3858b07fe4262ae4c62b16ee28d45a286a30b56181c272864b2b8f518c37155c5865e0b4aae1c0bf04fd42c635190b0ab83518c8a555bfa2c20d0a85dc1c5217552762c5949d039545be1b5916ea9df0da4a7755bd8c7e1b5c2ce85a32b7708541fc85daab73186c33955b79efe08b46cf550ba42a206c2bd82250c9500960f5950b061e0c1c01295b58252042aad9c1eb0db2503c18385a506221b92ad8d46322c556be29492a09ea707940d6439fa81e423c1fc839f1ea61482ad6c6090d4e15ea8b1c5b32ae90a5634c829522c6148aad5c6bd0d3e1ee43db91b121364fbc37b55a9ab52050c28e851f0932107c01441e983d206b2ad4c497083a146aabac6c32ae9569e01c8065006e018c19782ccab4b4f8c16755a38522079cad0c1c10359567e34a85fca4cf0a4448d447588e6026421e9267106111c623a8470ab3b50bc35e83832b31566e30d8248ab3316ccacbd43f295145b630b916d0d0e1c12a17c62d0c0252a42d9942eab2b18b41a3827129e5354e31f940f03d616946a955938c3617f2a85d08f2a16503aac8c6f72b1f44149c1530189224c02ac6c29706815006313949b28020932ac5c40d25895196a32864aab13183435785b32b0650dc9c248338c4a20caac3d3d52951561697b9112a41711dc9055583862a1b0c372400180820002986c603261955de3019576a92b1af4a4a543b8d5e50ea9a9c6cf26a54c8e3549322aa7f180ca9f506d8d7a41b29dbc6cf276d49462459250a36b1ab48da54ef8c5a5242004c119001145f61b1917ca9a7046ca77542383de534a98dc1f528454b7e1a9931a8ad31afc96f41a58ad20692ac0c3fd0a09456e30f915aaac3030cab040d3841e034a21bc361086d55fe1aa90fa85f3049417c54fb8a8a53ea9e9c1ef27a550e63009438a83b04bca0e484f8c66213aa2ec61528b915fe1ff857ea73f0d649cf40a1814e02829e8c20b27a14f8609493e0a56f1b1495b53738c064dca422c6c5108921063628840a2db18e48b6481984222062918c6d52461529e1f994a68f071b443c1531d8d6e4c72926c3f5249943be01c90eeaafb05cc702557b86e244aa986d30d2921553e14a954eaaf345048b58141068155de97b9490aaeb0c5c372557384ee467aab8c73121b555be13b824caadb0d8c38451cb86be472aab5d5090b3555a62409112aacf1b642d15565880a14228ead08f03d647528fac21123e9558e31f859eaac3082c11e827eaabf211c3d682e8aa430ecca9083b6aabb0fb405c8744aab7100428255198c461c2a069c3ff2a31002625980d30201000e36b85a08003002400180010ee60402aacc04102321d5a9aec1cb26ba0732aabc07300da18ec13f555581824a92aa9c61b0ce1435e10990d6aaa3021c2fe554f852600a2aa6c0270399552e307840d08515526369921aaa8f0d2418e9235230a4b7aaa2c91b0bfa550e0a28141228555062058428aa7f09c4979912d0c9954f61fa83d4a2b318748ac517da72618948be553b8a3e14842488534aa73070c0d6553790da48542be5535817a4a92a99d4e727361482a98c4910a56146aa97d383217e1df443e50b18d96139485851d38c32084c33491d3087541b634f86769c47388c836844920bd54b631b859aaa57426c93250f9a1f2539c34d5529899e042a3fdc12905ee042227cc7590ff613e2a93c6150b0d548e03b9522aa4b01bc0358198aa47029c04655218c3e161a0cec19d03ad547e01983e70eb10fde1fb8074aa3b15340cc478185061e02a8dc0c101451dd60808775079554662c185d6aa2f04dc1975515826e540aa89c3ff076d544605e80a2aa1f04dca86c4050a09542e1fc83d2aa130e5c1f983b2aa0f02cc213808caa0b0fdc1e942f981ae042a178c2f905e21a6aa81c21506615406008801700e90af616482bd0d3553fe034806d0a1153f610a85d6810302042fe54f7898653daa7dc4010256130c28054f9816e02b46ee540987fe5022a50c203294153de095939aa9eb1a7c37b54f38d920da418991f72225502e1af940aa9e30e6c1dc425984b217f2219c0c50866020404d54ef819e0ac4077423980d201c4241861908f908be11785e3047153b609584c302154b360ce804325991e463c881daa9d7009c01183b700e203d2a74c027039d539e26580e102151f0606e90d4837707bc0ce81ba80071f043ac8003078d539695a8512a9c7120c23e861908854b261f992c8a1af032c86b54e18d6a1acc0e754df896633baa6ec0832285520e2459482a9b7011c13452e789164b9a664c0a919914c9631286892649536602f805b0a11)) (q (ReplayFast.packedGroup 6 0x577604c816aabb30d4487d55c9ab9209ac1b9864126d2099caec82970daa4eac8458529254a01a49ef939b061157661b993692b7b1cccade55d582da3a5aae4c7332b920dcc32093692baa174c8ec95d9215e0a5c36a908b061214a49cd55d986e64da48ec8ff6abab0dcc7e355d18916573e2078512a21718bc88555c98e660dcc9d593412b7b0ca48578ff6aa1701ac034832ea15f42bc587831316ed42be18b90aea9c30dcc19f5091a122147285dc6b7217510e62d98c90886b10d421c85fca34b0dcc1a142e185c2469439c543d835e07249f6cfdf19153efe7df8fb3070a3c5a7efc6ad07563f7c8f653579dce3a840b68f28a5b3485489d9268a34b502c8d252b58c0250f28d2d3250c4a0d648f1832904124564385917d0d1a0d040a48141028a469407a815500de093c12694e104ae009ca7585fd084210f42a59012a34b0d648d280992b7a05aa8d2c3590c4a45f48ac9325234a095c2fe82e52bea151c80951a586b21894385868d06823fb491d8fb3070e3ca27d7cfe51f5e0e1c78f47ab85d61eac42951678c0216cca1c88150c9543fe3ad881685c30b8439c4fdfa8aa15f27e6c7fb021203cc1684f21873217f274cc5f11bfb17e421d42e587320ee2170c1e12b923f342e9835b23c63e7413591a52b9e0b846428c9916ea0c5c17282912afe1ad412a95190e162f2c2f983ab21fe0b446fe814f01b23c8408481731d313e76108832e85cb32142e98b0d23ae0d1c0da926d1edd0b867e6826b06b6478c8d285d322ce55fc35a825704a2546438585f321fe052409d814102124b642b286ad1fbe316c9f68bcf16f2122c1d5840d1d6a3e7428982e505c24ad27efc6ad0c0e57742d993571fbe2c94a859162a6af1ab49ab902907562c9296ccc8918922ef45b486a30916103436183170a26200440495750dce169496c84e50b3a1b5c610516784d6478c8d2814923c608242e991d727ba05040848fed1d423fdc1a3825115fe2c445768ab31f2a122c361916305c2459aae7d5c903c23f341ad91e30ba60d04148829f23ae03d410481652b7b153c80951a5951a2a6454e8a370d5a18042d9916310b6206c325862f14b53f7e35686010b66122c1d5840d2bb215e27e6d5d102760d6c0a48141028a573c8d2957f0d6a546438585f30bfe43fc7ef8c8518ae2f2c24583ab081a40a47e68513045244ca7efc2712b7a3f7c5e783ab1f9943fe14883b929e20eec013931700e201cc0e690ff059d3f7eade86ad2baa09c42d98fdf289a3f341d5950b22c6576aaeec6ad17520eaca1c921510b6458c8f18b54aa17216ca85862f171556f61388c49177a122c20685131002201c404874f23c632243518b690d860c5caba86e71f660e4496c84e50ff6308474795bd02e6096c6f955dba3c62c929abc31722c60e2c3a7885ea34b04ecae793dd234a2c346428c57068e06d42b286f10916478c5ba93570d09469609d95cf04e2576c1a38aff162223f448085b32286577431195190d0e1a348f1832904123edc2e895fb0c7e4692aeecaff158a0eac7e6944d1fbd576e09d95d52b9f2a3454c8a9d14ee122cae786b52a32292c1d5840d28725766a2a8512ab9f2a3435695cf144157461ad92b306b65764ae88347161a09c48f1832904123ecaae7d1e3151a1594ae78a9cabb30d6ca1281d12ba257545868c85193206d418e95d31edd57561388fbeaba7478c19455d1a7ba2a3446488c514422a742b291cf14ee478cae7ca372b9e1b0c14195daab9f2a3454c8a9d22c628daae4d60522b21ce2753c16b0186494a704ce091e6a05cc75350bb8c3e161485d8586a7d30714014501587320eca612caed063a316a5fbc6c109ca1b9a4f8c5a5035e161a104d5f116220c4c5bc41e1984a078439995dc83c330941b281e106761a3485e95de83c330945fb95dd06ca55fc89583292bca579caf881e10ba24b6480a41e186ca55fc89595e713e20cec3469519067e0a7c34c86930502527c31f93e9028a0f440f0859b0b4613ec10453e9abce57c419493dd06ca57cc9f485552bee099c9fd816b2b6304c407a52d98b6657f24f8d5f913e10f4602683d10051459eaff8852984b2fdc1ad960506ae0d948b382970daa0d4c9d5917f029214a401295cf18fe32446478a91160a30942d986c12875459e1b2835306524b64ae895d32c121a8c2b285b32b62153c2a385290a4e57649f583432876459c14095db15d556c6ae8827125b21a8c1b2878322fe575435d86d328da56c4ae4560986ce2d9ab03c20b2b8558161ad8738ac0718042d3946d102a4e12b00c12b021511160f58444abef174cafb8504abf357e4462559fab3e146aaffcd371a661d6aafec5ab190157ee31f81e7035a513c2ce55f9939623f4ac4892aabef01b43cb55f5a01a39242518ffe83c318fc2d1859b09b207842ed8071021157ce1b38b46a7d3122436084e50dce34c469693e897ef57b45fb55f1863a0c5c55955ef819609faaf6c35b22b10cde34c83370a4157ae13191db04d157a6a5085970b0d435686a84dcabcf0d9c5bc55e586ce2dd2a6dc04b29b5578e2ec8586abc3527403983ff0396161a5fbcbf72bb9577e1b2836722562deaaeec73923421ce41b2854f0a8e14a489590fb25b20ca4aec833e97ef0d5c5fb55d78a4e46caae7c85703aa573aae0d14b28c655d25fbc3650e72) (q (ReplayFast.packedGroup 6 0x404ab31c13b0d860c5c16c86a90c061bd4432848b24ce0ca448d82812bfd598630186f510ca4674287565fa33a218ab2ec13b05224692a21c34b2885596e35486032cb31bd4b2bc865233a4d92b2ac34b04e2594e1b3838aaca30d24b27c2832c6159361b99194ac970d5c8d056498276499ab08c5672c213d4e14c8f52ac8f116caa05645a51e15f2322c3ab0d5a15942068605242a44ec41790e30c8a10a2b21c09925ea10f412584172811590607484a6ac7f0dfc78b563d874a022421e563b8c1a15e28bdc35d22f558e613b917a8fb31f649d35637864a03cc0828138ac6b07542c956338fd212aab18cd3328cd58be2b38633105d58b6248869a85370a6c01448698d4621a2ae3d5c7229558ae36c85a097ef1a8c5fb534f89124d3ab07c6a32c1d5876317961cac530eaca1c5627876e10f2b12c1eb060d588e36c81eb061556eea0795bb211d588683584271b4d3ce61c183891e7121a63608868ac3f01c403785daa56b115421d481d8c0e06d42d992b50af61a0440e561d88b6192240ac62f0b6618041d5845b28722054324561b81d205a2b0cc20704c1585e9fd8162ac2b174c7ce56138b4a55d2b08c6cb10913c860ea8311060d071e04c8f21038d583e2b386bf2b95568614995a0abef18f4368859cabbf139425354e581b203d2a33c6a328cd06e6361957503724892a34c251035950f61e287df109d4fb696f8cf09e430d740ca80f32bb9071e31394172936533c0e3847099e315ac310931d1e4233c29f5d40502cd4dbe0f381aca6a31a8c1d59163286e50e28b3c641292544ce0ea859ca1e31e7c50385869b2b1b049a84cf1a63a4d1c503c3ff0765280e2d9914a8f5705cc1c842c98d6e4dba0f0c3ab22cd02ee0f087350e6e327435180bb04d609dc330866704f22a7c1648b13063a0d1c3d593ab16f60ca41b386c305060e2c3dd87b70f4a202415b86e7093e57fa3d5cb1302762a7c1a3831d0c7628245028141028a05248a18c5d0bfa1eac5e891ed1002201c404874f07160d9c5bd940f192a15a464584212b92009c9ae85888f572824502863b22823014ae888070e9e0e2c1b283672bd607945bd42c985224b5409d829103c21cdc39a80bb04ee19ac333866104d618ec64e86a3141228145018a070c8614e41a99369028205140a491e32bbe09448a18c5d16f617f424583170d8610242898801100e1fa4404874f0dce55d41c884f509ee06240c782c90f56108c8038f9508de07d48fc47ab891604ec54f8bd12bfa184cafb80e90956133680384271b290b2664e86a306a6478c5bd86c30812122c289880110121b9c2728c3309be2824502914326d209441488f9d025e1334abc855b035a07141648c8b099215a4ab18c94899b2814753422b8c32133205dc1e10e6a1cdc64e86a304562c4c18e80bb18ba05249d5947116f630cc9f583670506139407f87ab0dcd02ee0f087370e6a32741158b1321e244cca1e8a9f0c761a8c378848b27da51a49d58b7b0d860a0c05d84730ce216949149583191621542e388470ace325205dc1e10e6e1cd464e863b063a1a8ca1e8a9f27da4eac5bd82830d860d9c2458bd1081a33c469a94e5017603a415b95ff0f4553960c4838d2bfe1eda05dc1631e52020404d80bb02de380a678c6f119e25392a34c6a3287a2a7c9f6848b0de20c7431d8a09140a05040a291430bfa51a419a826704c6493c0ea86710b4a58345bd844503ca32548a086bf17a21b9496bd2d710c5583618e83670d860a0c694955ea8d318ec5048145140a05048a185fd081204ec24586f10d46478c6928b7b2702200428953ed8bfe186430a8bd1191606d41d593ed0afa04ec41093ab0f524ff45bd543d863a1a8c5048a0506ae566c8f1845f1a4e34940d78b7b18ba1b0ca3451338c760ca49ef93ab254a4922878cc9d162618ec5048a05068a0d1c8f1845f2bbe2a7c5bd8c5d0c36467c361824d17a250144318265100207543d792248457078439a8737193a2824502829106a60d048f1845f2bbe04ec5bd8c5d062e50f454f822b226643c47f65133891617fc30c861527da2f44645840d0756144c401880722761d3c2168227071508ae0f087370e6a2824502835308be3174a1e8a9f193a478c5bd831705220d0409d822b226643c47d95133891617fc30c861527da2f44645822d081a0eac89985128457078439b8735141228141a9845f18ba50f454f8c9d23c62dec18b8291068204ec1158387044a08a49f690f12c1a05446ca560d83c21cd439b8c9d06a6478c5bd83171412281422f8c5d05220d0409d8d8702aa57dcb07809717a143c60f0863b0e6a1cdc504835305220d040a28a050282450c2fe91e32a165834197932f00e243c4b07c1e10c761cd439b8a0906a60a441a08a0508be3174a1e91e316f604ec64e86a32c1e19c42d2957510aa158cae88c04ac1f11cc929560d8c76081c9258264a7db186430a93ed17a150f61a98291068204ec8cf959b107650f29c0c6c32701582e36b9218ac1334943424df39e2e37cc0b98e8eac0b102c21655fd8186026aafcc155049d57de16682d1035e1adc9f6543d99162f44305943cab7b139461942e18c2620ba0f0c1e105c20dccade55f381ba1feaae4c399084156f6ae495f12b925764ade55f1852e4e4aaf3c3851c173aa40b98e0aabcb3cacabed57d1d45) (ReplayFast.packedGroup 6 0x143e025804d0b45009605d80250a1e1aa49458a9525e621948ce837325da575c629528b8d52279c4f2835708be314c9458865233a4bb68a78bfaa5171be437a93090692183c6418b0923674b7c5e351a781f6455e43586f890a34a2c8a7450f804a02ec42883732bae143a694c31717ed143e1b98d2926d24dfc438874f10ca467443588092132455c24591a7062e143a8d3c48b234e0d9c287c0e3275604ec28751a78c820e2c13582671fee0ca49ef92a52755455e5738c0d228f0c745fb50998da614a48bf4d29868a43ec1a4834b1435214601280bb06e621442938c0a90a342648a395d905b20ca418b95d906ae4e4c1408d2910d62142694c6c3062e1bb469483491a4a03ea694c6a90dda2b9c24583671a522122428c7bb100221441a4965290a321445735099a132451e1ab912b01c5426684c826b2bb20b6418b8329228d03ee36180faa28f57641ab919f157e0d9c1a48fe4a1331aa430786f510d621948ce95d90dda0d5c9c9919522560a0409d80e3065247b418b86c315ce0d9c1a48d2928cd302e1ab91a695cb1aa496940fb8506519a012c0bb004a28bc07d471d8292499a07dc0fb0622180c1b9936b10d621943fa919d15ca1c745a886d5052e459c18483070a5203dc0f58be1181e31341e284890d9612ea38ec48b0e392c9eb1f8fc695cb180c9b58865233a0c4c572848b229e143cb2e8ad095cb4da45744917a40a11a207dca2f01f5224e1ab845e81f71aa407d889314e64bcca21886d06ca20a440d836716a21b5414b8be10c5e452c2d291670a52303c9d5940f10ae4eec6264893912642645a8489385b20dccaec8ae906520d241ab81bd86ce3f9207dc6030d52122c37a8865233a03ec0de871d8a1e453c09d93ab166506f635486030dea21948ce914f2ca2295a07dc6a90c061bd4432919d091603ec1b9850f229e04ec8a38b3281f71aa430186f510ca467424582d901f6189c0de87210e3a1434aec8409065234d42fe41bd81f61aa430186f510d61e940de834927fa06bc8ab41bd8d52180c37a886b09161bb41b995d90f062c0c9a18281272503ee35486030dea21948ce8863229e2e1a012c0bb164e03ec0de8317063a180c35491b3004a21b44494025837a245c4148311063a0c5c8d98ae50e421c64294959f052e0c2418380f703aa57c401286a914de302c97984890d82139497655f18c5616ac35f8592ab3f4da455351b3a366245e2938916a3670dccaec95f1154d2c7690a9628837b180c0de936b10da28bc58e4e3d86a6117a58ec81b062e0c443018ae50e421c6438e8529163a0a5c18493ab273601a42e98b29a54a099a58ecb1714522ca4138910a95cb206c57283730f06459c5a64ae58c5616ac8a59167145106f60de8a2f8a4e0dcc8d941bd8c064dac436881b10520c740de83732bb228bc55c854f159259b48854a2fabb21e0c57241bd8c0618ac2d586bf0b26192c0ea826b0c820dcc13141b986e2576207dcb27017603ec30186a9037206f439087190a52149c58e8a2f29ea4bcc1a291e314512c7629385290e321c8435495d9163a28be4358809145d2c7630194f5282a0d14abd8aa6912753d49798892837b245c3548b1d10d620245fb96632cd606f20dcc6a903721c8429485271c7a567cb28c3672885567e52e93b727ee2fdaa21d2f3231a510a71ec2d92bb22cfe1948b3986ce3fda0dccb3906ce06e20ded661181506e636186030d5206f443588710f4a1ebc404874f0dce510c27b91a1068a0e2c13981b9122e0d4c5094b3986ce189c10e86c30d522c7443588710f4a1ebc404874f17ee1b9c27b965b071609cc0dc8b3908321904acf4b39a34245fc1a886d315ad2c7630181bdacb653d207dcb27017603ec30181bd0e421c642948527163a21548d8936a963b1aa4517cbf72cc62ce46058297004906f630186a9163a4dac435887110121d3c5fb9663037a0d943c191672cc22cfa0ded443145e0dc43c181bc91270d14abd8a29111e224c22f4b1d8c061aa49b5886b1012598c71e91672cd62c7271ec60326d621b490a96290d5221ac40496632cd638f2b25c6210b1138f671e9099852e0dc49c94e3d96c242648d041b9850606e415a442f82e637d207dcb270176180c07d87210a52149c21795d926d621ac43888090e9e2fdcb2a8a5c885f1b0c16c86ed06520b0c435880917ee594456b42c38c064daa07dcb270d8602ec30186a92c961bd4435887110121d3c5fb966322c655d437385bd0b7e13dcb3886030dea21c43a7886b0f5e21b489d836701f506f68d98a6e81f7180ca2191a1068a0e341c582d904e6191c21781d9008205b43ac87550ede1e2c07d967306520b0415082c3037a03bc71e56739ff20cd477441d985d60bb414480431aba0762b38c367288628f451d966f829251c2b30c6d322fd42661b99098acb70d148d051a782924242217c033005a10ba593d66101761aa430186f510ca46742458b272cb6469c390854f0a8e14342f3966d225e1b8481e837f1eb959b61be83891e7d28be517966b8da245fa593c0bb0d52180c37a8865233a21ac404848b17ee143c09d91890a52453c9d58b26acd300bc01984aaaccf063c1c856638b561afc372566181761aa430186f510d62024245831717ee5984b3191a70d52180c37a88710e9e21948ce8529229e595452656658652))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc253928f0af5318624584f106b61a8c6308a231636181c2d986eb10b6215490a87e70af64e1425381af154203a49c34c6189e21a8c3618c398dce2ebe95e885c903b0d1c40e44ad86b62ebc51f8b19095a45645d54b4f8ad63182577d3e921e112b62d992292d2e2aea05dc73f06b602ec8ac84f106b61a8c5778c39169e29c462186c3062e184c1d586e710b6215490a87e726e212b40d781b501d24e1c5734c3988c64e9418b8c38a74b18145148b4b04e258a42d987c7107a193a61cc46309e21a8c36186e724fa2172577c4f12d1902ee39f835b22b230e405d873f06b61a8c378848b15de2d6436183172ca60ca49d2960915e1594e1ad969695df1bc435196970652531c5778a2b16ae20745544aef9a4a4d4453c8aef04e203ec3dd965298c34c5c1488493068243c40a281c524b530e639f835b22b21cfc1ad969b14fa30e46308613068e0eac5788291068204ec8f68fdf100608b489d93a6ad375a5cb4c935114f20d1c577569994560d1c554569785225a561b9833aa5231a8c1d592912c515a4e1b98fe4ad23217c3a7968f83260d9c1c6568da4de5a2e37d8862a98f0c74a635689901e49bab40d65f102d59ee22d8ff4a6cf1b0c9b351b5891646d2970d4cb25c1596e0c984f1252957fe39f821986e645f205dcc3516924d4461c4025804a086405d88c58c32106431d8900817702ec01288c50e6a08643548bcf0c1e1bd443289fd1402052422f947106a630c4588848927562de410483290d9e0a0caff564389324312b1fc4732659577e24495deac630f1425a4d9589123652960c28f2581575eaf581e50295567e239861928b3106422048c58432009431d88c5253f1864605c419120305248f548c58176009439a821912021aa4462937b10d6252440486ed02924eaca38832904122fdc56f967b168d25260a4936c9203009431d82190e6a02ec354861b244e09dc60592470ce24a7c2d289490c1e1bd443587a510125164acf8901063a1b9434082b5035e0d5c124559fa48e0d7422f5459868a117a605c54b18154dee97990ab149523161a2834b118a575a480c8fd1202224a4a4c949129a224a94fc63b0c3209dcb2186709efb438c1d594589b3b171ca074cf18ace4dea612c4e510d2268eacf84a4934316a45e244578fd21aa4376856521c60eac42486dd0949086601287350176086422b89a11346269c30c84730c76478c1b793ab02b205040a2844126ee57aa4d0cc5b0d521bb45aa86c3062e2684576832906920a0c609963114ee21ac9794c1386ae3fb24d0c6a9050e29dc1a592f310d621c4404874f16aa1864239965b0c76507222bc21901761aa422b91e50df24eac432919d10eb04ec9b24457804a02ec30c873508ae21d435486f910ca467419482091a6a18ec2fe8409214121d61a296392c7d115e05d86a9004a1cd422b86f910ca46741a98d430522122c30c83410276144c20491b888af48cc9b6834b050e28dc54e88c90c321aa409d8141028a450c31d85fd081214444008805101221bcaba93090b4a42ec546428786a658e210cc0250e6a02ec678968104322ea49d58ac506921aa437c8865233a04ecb414219ad0233c405d80250e6a1aa4376860f0dea21b443588710e9e4a7c576834927560a5c6ce8365272629dc4048c5b184a2fdc60986db15da26944d088290fba051431d91e302b2054c7be83930316063c0bb81752d1247546288be52bd6159c35f840b0c66113c0ea86e528ce20bc2ca84570b620a1c1428219078621d2b44d0131fba3b2cb43c12923ad3df61b2826b0702098c6c594a1044e3c126cecc25071609acb428a770c76478c1b793ab04c60564a508d9d044e3df2b42c35723c55a0eae88b8aad0333c4969c35323c54a7e57280ba99e3009439a8cf1253e0d9c592529f8176009439a968125a633c494f965aad0333c4b3ec36526d133c6012873519e2082405d86a90dda4b4c37c886b10ca21c43d7919d0e9e0e34b3e8bcf17522c9456286c301f60a0c2f582eb2cff05b4288567d8176009439a82090d521be4432919d065259f44318b54acfb02ec35486f910d6009439a86ed253e316c576967b9a6603ea94fc0bb0d524a7c37c52d38d520d2457692d31589366ea84858499e302ec01287350d5233c437c8865233a366cb3ccba92ceb453c5c5541d862e55d41c585a504d619c26cdc0bb0d52009439a8cf10df221c43a78865233a21ac40483530522569c3218341027605040a291ed18b626844d28b55062e1b0caba838d07161b9c0c48121031e07fc27a87570f3a59d453b8fed2a16494c04d941d1b36089c7bd5675843a09d2678c3530522569c05d80250e6a0d2cb3a8ba9129a292c31d861b24ce5514678813b08122ef42889677a2124c22b3ac0bb06a60a4401287350d52183c37a886d10ca485489d919d06820d2c1a995a7027605040a291ed134e29dc8a1863b0c36564c678840924d2312214ac2950bf61a6aa16d42d07150a561498294ace707ac62852c186ba4b02b38d54f0d3558462449610acd72c9c7d9566186860cfc14e829f066e17e420f841d2bd6012c014565d806a00dc0b1565b86ce2d52b2ac3ab2a8158fe1a4834b1441575e464845eab3f16941d28584a8870c4ca2153bb8236129a012c0bb0de6009439c5343881620ba976c1791c4d4a2e371849d2871) (ReplayFast.packedGroup 6 0x5a6281bc5650e953b2657b83471506306e778919f04ee1cf2540c8dd06b625cc4d494c706520cdc4da4a5f81f6455a4dac5331fdd23764d48a81136a0d1460b8627299e23744d9845e91bb0d141a488dd08bd26d660d8a8112e626a419494c7066e1cec4da86a31fe63b241b48ffb066a43142488a5e9d93306c540897313520ca4a6383370e7626d459d849106d63fec19a90c498372a044b989a90652531c19b873b136a50ac60d4a8192e626a45408aa9298e0cdc39d8329206e1af469c8d3d0d463b2461e8af509164e048abc87922f13b264d48a81206e1af41a491f115c12aa6554834916b92a0681b836b12e626a4a638329066e1cec7f98357206e1af469c8d3d0d463b248ab8a15234e2a028abd0370d7a25cc4d48329298e0cdc39d8d391a7a455c57a80fb2655455e35e897313520ca4a6383370e7634e469e86a325e63054435863501f62b2a764cec9169140de4b989a90652531c19b873b1a7234f43518af716be31e461f86c305060d24245884922ad26d625784e509fe40424d4c35325b6448c4da937906d225cc1a995a7206e557cb6596cd233e4b7c143935b04d626aca1789a8ad9b26d435e91f115015b2e4b990372abe26d435e834b05220d4c1a0813b22f221dc2b195d117d1557e1a995a7131630f49ad834b14d540de1a983370e7614cc81b537992e62d244b989b50d7a448c76449b5866e26d44db835322461cec63c935b15060d2c81a535b8c4e57648cf82572a89410631a9112a06321242b1935a8e97122c18b86bd0dde1a8cae5955f10aa07543a595749d9347c45ae4c19ab9621dc8bc48278c0e209a5e9c3bd211d25ceb4d9379066e25cc1b5873b09fe306c27296cd12eb05249d54973866e4de414b897312ea0cdc3518a5f09ca1af439d84ff0d461c4c83f887910ee14c440491b102922fdc48d831d142a4bcc57a4a5f8d7a2b6460c831d069256ac1c5826b233e297c60a863517a525d639d84ff183631e457b84e5063a0d24820901120624f7c86f82f7066a3d8c764816d1df125ce19b873b26f25b3c35e84ff2d9625cc4ba8c191c7a47c460356cf866e1cec27f89b7136a306c2728e3d2d9b14c483f56cb89ca14d483f56c998324bcc52f56c7883254eaa19d43310c95b0e8d886f8a6f350ac9bc56bf8e7a3bc29bcd69b26f15ace388960f10ed564e2409364a6f30cdc39d836f2756478c09d8345208e4de41b58c78a6f34ee4432919d06d64d9461f4c17982e2bd41a38a80982f0d241a58a14982b18441a5958496b318ecac949019ece405c1c48fe0866f0cdcb5689012d662d6460b8c150f7f0d6c0a487be982f13fca6383290e7e34f469c901109ca2b6459d96bf18312d66b5984ff2d5a2404a638329066e1a8c5788b59182e12242728d3126f1240660a8419066e5b0c311864112015b161ad845ead871cfc9be56b3ad663052b5dc14926815ace20c95309c4b38940b98ec8982b1c3419b80bb2d5a5acc60a94c706525aeab60caf527022d72b5dc3c106e60d6c7fd836716b93056a6383290e1a02ec3518d392d76180c37a886b1012598c5fb96b5273a3052b5fc6c3050650541a496bda8ce21aab5dc6ed298e2bc45ac834901f621ac9dc55498e1a5522b5cd283229d5ace38683372a9302ec9be51bf86a655ea19bc639253e0cda3c0d18704551d2e2d29218866f55243a583370c325accb5687810e061a1c8df478189161bc427f86a315ea306418e923109ca1b041948b5d1a5a1e048e356b78a5e41fab5ac6d321a55ace88f8c3cad634a741db51b78a5646dab06c6d50e5146fe29791beaa930cdc695c3732a910cde398874b136226cc69584190292117c19b94990e420d0a695c7310e9630f424586f12d5a1a8c69553799a5a571a695c37315ea0c744d989b10c3218e49bc8b5d06520d9cb068d2b03aa17f420d95eaa6f34eac0a281412bd6450c9bc56318b8e19c23a5c639253e1d2a605c48909ca1b04b18474b8e965ab435196b10df22cfc432919d229e302ab58c345069258e450a4c0baae6294259fd57314d51d2e30c863918161a8c97996ad0e960dcc35192f310ca4674b5894c7167d5ac65a4914f16551d2e432919d06ea1b5430c8639052e4eac91b813b028a0504af5936503ca26248a0874a9efb1a8c7be8568ad5f4bcc37a860f147d3cfe7088eaf02e63cfab56c2912d570d4cb4a554586ba0a44aa28831038255e2b54c3fb07755a9e074813b02c95a968c29366ad47122c2b191b123da144c3f98bb2966306bc3598b30ad4340f41c08fd8a52b4a548a7569fa52a4d9205dc0250e7e582405d55c7ab8e4d9aa40c4612902453a95ac40925695a76b4d873e903b0c7440e569b86b6478ab04c62306b61c2caffc68d2d29571e429944b8d86512a05dc02501754fa614780f3064a0b429d2c63d0b354e1e406856326c94af631293250bf94a461fe83ba9023206c408528f8c5616ac35f95c6a45313c435196290b664a4490a867f10b61b8a05dd5ff017543c62788c398d4630e258fc4590ffa218a05dc73f06b6478c05d44ad807600e42c540bb8e7e0d6c05d84ad22b22c7a630c19306ce0e4258fc4f10d46318458f8c398d860c5c61c4c6186b6318451e8b17173e1b0c2d9943b2d2e2ae2630c4f106b61a8c2458c6106220c7418b8aa114462c6c35a82911ac6181c2d982cf01d2)) (q (ReplayFast.packedGroup 6 0x2112554c5a92709165631885948fe7158c8d887f30a2126ce38f8800936316cc62f471f8d82139424487f5101212d41518868866f072caf095e281f703ec38f8c65066e0d645d6433795e230dca638c650e760ca469d80fb0e3e0cdc351814906ae349c7f98aa90d8626c423d900b13520d245d98be908b631c24d4c9a9157526c619f8365053e509430d8ad9069226cc4d891b895b32aec57a8ad915ed349e0a4891a98cb03ec38f81492c990a6e14c829a96bf1cf43844b2b8c4218ec13b86730cde09342e694b295e303ec38e871e95b3183c9b14acbaa6217e48db49b1883a107ca67802893532bc422d8aca81f72b641ad89a915b20d1439d8c3718ca0ca4a638d391a7a26c45ae8af518f20da436180fb10f241045f449b1935230dc63283290e76531c69e8d390e3e052477589b106d61af4a638ad9068a0cdc35195ab071a05b45958a3f1456183cac84b2ba5e6305443586350f5e2b2c9ca8b2a9363531c56c8345066e1a8c5af937b13622bda633c635182931961a98ad893531c7c0a48ad906a630dc4d484ff298e0ca438f8c6506e65982632c03b006e57d261bc9750e3d30d6398929c95df12b45774c19aa164f6423e4bab80c2018c0cc965c95b31c7c56c8bab175b12a4346902297572b6438f8149067e42443908707173b1a342544ad98e3e2b644a48c1696331244295852295b3478c38f8ad90e764b6c19494c71fe52b664d484ff23c61a8cb568329298e34946938feb09ca2cecb6489b115b126a638f8149131314ac8c448dd8e1a4d6a41ac039006e0b523a5c6410e5f1b4c397471f8e3e1af43a592bf11ba26a44c4474b8e9604ec38f86bd066e30623a5c98911ba0d6438f86bd067e0d943a58c6d0e9623744c4835906821c7c386939f0e7a0cdc351868d06b21894a2f883518691d2e46e898906b20cfc1b283410d260a04346871f0e1a4e7c39e8c670c4a0cdc5ce8b192d662eb43a590370aca2eaa60ccc651739262646e835b13121c7c35e92bf186e319ca63832913121c7c35e83370d4628fc55d8b19068e0a0c6928c1898cf5a6c46e4c3793121c7c35e8c67186d31b6953871298cf04ec632d59322f130f61aa935a986f23745ecc35525652d261aa91e293530d6438f870d20461a3419d836506821894384873d0d0e4564a059325066e2e745708c35063a0eac9f885a50b52051461b86370b3617f41ce84209313237438f870d066e1a8c5ce8a6b0c260d6c8ac9023186a1ad45708347036a4dc441091e30f524ff45a448dd8e3e1c3439d88dd187e3b2246ec3531352262438f870d0e7635a435e86a311ba2e049468af5063a574c80b48dd85220cdc38f870d0e7640d44d486bd0d46478c46e834102764cac38949a993121c7c386873b1ad21bbc3518c3d0c1e26a46038ae1063a2f6461fc36f06d6411a603c353206926a635e834906962b8453595d906ca4d8a4c4d1a70e3f26a41ad871f131230fc37889a9068a1a8c39d8c791ad24a344358865233a47b409d835315ee0c7407d93ab16bd26264d4835b13520d5c38f89a906a60d1435189890652531c6998d3717b2122c4318801100a5b04437928c97b31a8c61e8ae116924a344d8c0fb10d526269d983710d461c7c4d48353131204ec8f6880510de0cdcb578af5063a4b5cb648145052e1b5491b81411362450c40087e910064854b518855091619049be916723aa57ac05d8c6d29421afc7be86e518ce31924c4c371052e1b5491b83370d46262461e8ae1251a552418e886d10d618e4414880929262fdc8d28c07028205148ea914317b257ac61b863303aa528435f95470b2630d4633c5a50c2a46e4ae4858893531c7c4d48fb32336319c61f50378c6e557a41ac69304ee18ec126955f280a20d41324c67a0461a3457b831d09160cdc3519159206e319c1a383ab0c162a0c48d813b23da3f7c40082b32c65466e8cd89a89f673ecc4d4935b8d6a408a96bd2d717ed408e9ad87069f67594c4d4c9a92ad6408c8f18329298e405c7f680bb182e0de413b8fb2aad71cec63c8af7069240d2811d57b0652531c80b8ff70e42404a5c0c48b0de221ac4328849233a0a0498991ec93531c7c35189a92d2e1cec63c90350c1e0d2c37a8a8310ca499c8ce813b23d926a61489695187d1c7e38f835b066e0d143518bb30df221948ce8b9d229e2e0238fc337176a408c1b2956b13521c7aab5c337204655ac55d831d17660d24ae98fecaad70d9487d5023866e2ed4ab58abb063a408c8cdc9a90781408e55d8bb30692408c8cd8fecaad70cdcb4b8bb4a27f44fc4314867a952219cb14555f8b8e55ac2c2545f8c160eac30b863b04ee4af4204940d049a06bc044945326e14de6138942ea6b71cf430b870aa6575a8c43b51a7866e1af45d991f1173940de5da91591fda319ca6583ab077640a2764d4c718370ca480b4a818c160eac20686390c2e218c401921522762a048714b3fa89a0eec1fd866c95031694a2f4a7b900a218a4d4c731017523761bc837b06ee3f847b3901704224cba3dfce5f20fa128c82b433791ba1efc19b497390f2208a19bc8dd066e5afc54091a7068e0cdc4b989a911ba306c1418ec9068a188c38591590d0e2cfcb1c83692d6629e481b8a7aa34f23743118a81068a1c2c4d48ae1066e3b2435e868d06822b2c09d917922af1204ae84c1b9836) (q (ReplayFast.packedGroup 6 0x1adc9698b69062e2fc435b86b52dbe1a2c344868706a640d480b834b057a20c45465721a3da44247e956258d1a1a1cb12571f8cba17f2b8ec865233a38f4624914f17e5071e0e3954499031a343458c80a8ff0e0c3254c819a4e4ca45204c41acae4daa5c0c0990c4e544a27ac63928a10cae30c91b8850f4da4143832b01f62fc435b869d1701075e35f81d70b6a16bc27a86e297030dbc1b98b691902159c18b86c3004a25249b68353189204ec3f988552aea598c2d28c850c7652245c08bbc850f2fc435b869d0d7a4da41b2836f129247c435e8c41169618c43888c15062e21e443b8a6d101246c4b318fd318860a1c5cf432b86565c74969869d17e213c4a3f86bf0d6e5c7c318859925fa21e443b880923621b9c1c286f8ae3f32145b4963310aa46c47e992f3177a0a1c546571d8d6e3204b8dc6bd09e24c7ab8cc4f103264472b8bc4c309fd57fe1a29694865757fc195886eabff2fc434e86f9068a57faa3fc6bf0c0616aca3f5715880252aa5f8c6b50d6e2fc4b568c8a83af57c42d581d70f1a4f22b89c68721a52fc635a86b7190e1af4b898c4722f221dc2b1936d027657445f857138d6e1ad44e389c91c7954aea958852a87f1af4a1f8ec8ae231c3401247a18b56169c6434223844610b22e1c7a10b855c3e1528ec8a63f064c1b5931ea8ab218ca2a90e2ae1b49cc8a752fd8d5213c435e92fca1a3064c86855af804a56bab85c31d2e114486890938f0e26201433f9276a403186c900570986d642749d15707818e09fab82c01d02155c0e2248ec4ae0311cc21e56ff9c5605cc76856fd863a1a9437256fb89d24292b7cc27122155bde22c90c8adeb1b1c8e056f38d7a1662b78c2830d62211ab77d193227b4ac443b4fdb8c5a1c527e7c6a30c0644f44344d4f83de353a720cfdb1c82128c7e749f18d4a1e9440493fd13e255dab76c29f06855bae1c08ffaadd3030c13f56e78c3219c433784730e755b9624584a4adc729a49808a76adc316942c456df804a1cea5c0cb811fa543c6b6f90f101f55b7e16c8329062e009480b56dd868e3fcab6dc1932db311542a156d782764db2b6ac48d24d55b4ead6921126114746274853d23a21b8ab64c6192d9120ee13b835d10755b46206882eabbf1c3ca50859c955318345544d3d8ad634f2254c35b09514eb630a95dea70b1b1c82050e38d5a4eb22cac6c50b290a6635690e283d30a640f451978c1a4e128b6c73122d920ce1ac8832a1270d6c0a483410d1a465c849548f8d4e523a972c6a125c90a9e35282a6a59b00c496656cf8b4a16a42cd8c94ad9b103421555418c3218ec04c8277049610f406995529663182caa046e98f4a202415a8b310dd155b6312956ca74b1b449d2551388e6110421e9417082e544ca4456cb8c765222b64c4730ce5474e30c866d23a619caaa4c47326f615640ca9548ad8311cc9bd85591bfa480ab5fc5ab0b522bea4d9c6d11365560e1b09582984b1fa44048c24ad335a6498444ad8c3a12b2aa0c3ab2a8150de034847c9efb16a47be943723dd5a662d49698aa831164aa054638b6651dca3196a2ad5f268c40056a38c5e11843245699a30a47ba4d1c61d0d6613c435187e91012268ab4bc3a50b4a4a8aa2dc73528b5268e4d191eea8b714a4a2d510b8c0a442ab30d66114e15a46b489632acc3472c573565da4221bd2b27c2772aa5593630b87370e11590e13b8670a963186c31d94b0ac6713c43519366ac63118432655e988c6181432655e38c0a2922170c63505c157862308bc8abbf18dcb1842ef8086010417753438c1e4d0aac9c5f90885560e35a8706aaef1a94ac1556b83aa4fc453154778d4251daaafc46108c62e0aaaec463156955262828dfd8c3211cc20283fd1bfa5222225c637089554c607f8c10a39718948e5550b87e21d5aa49c31705d551ae31d8264a8c316ac427545f89e203eaa19c5f50bf219ba9f8c6d70c7e16729f7c2c702d54f2632586492aba1b8a9e1c0d92b614e5631b859ea6f711cc2af497386da25ca9b8c0930836110299cc61f22824ce4014535f8b56210299cc3af087530963518c24a6570c549ca4aef8c2a1adc577503190121a8c2b290308a47122c291530d81d20b32818d0311091366e2b68d9aa61718fca3051c78c6e1b5c2e3859a975b1b0c27291c68bbf18dc5d641cf81ea01bc0e745238a46177c2f294330de925ce9db87f512e54bbe3169576a26718f43689132a5b7043c8c09642a5af1a8caef52c38d860c54b27528b8c061bd291bc56526724c22917c6872bd1112e30a85c7089547569e1886a8b0b1614a8492ee9b3712449af444b9b36167a151c40b0c920a8c22550378c2e1acc81b51a7a84e043a8cdd44b291544f69858854975b18545d650918c5a4c32818c6a30b664a2a7d9c5b328d650e2170c40b05c13df635192c28a471bb4423884910ee21ac2914ec98d7a47026b6c481227935a6378859910f240c443b4d3d8ada17446b64c258912309269dc6370db21c7a69bc7312461319624893c8854b16cc30086bd0d4621ec43c8be9242a20242bd82a50dc9317e42488010a1930de253922f0a192fa62d985650d7a1bbc351887b10f24854404928b10911c1635a83610e092eb62e3866e8f0318ec3c04af58c2a1612291d3ef0de9051e0a3841f0a452bc60f295ea95b318d42cc4abb8b52) (ReplayFast.packedGroup 6 0x52cc28483ab1b423f2c1138f808f2b032c115847c896b0ef4343863703ae1ad417081b90d3a30cc3608489096a1e543fa87cd0f06203c429861923a150e634386b503720b840eb85a9192a4de42d98c9b0c6e1adca5380250b4a52248aa8bd08f2b13943608794a6f316a42d98c9b192a18dcb6753438d6e06e4304930910da44ecb2a84230756075c35a96df20ae529c1dc83bb20ca00840368449014638a23c1c1d70d6a1e0cb568bd08f074db43c181d7268604ec3c181b92cee075cb41534382922ea23c1c1b90f060dcc9848865233a4de49b2478386e618f417081b90d0e1e0c984886b10de1c7c3a696bb26854de609d9340a6872e3429480fb2647517c93741e187561af431685b32872078440b92152136216c889837d0dc9086e35e937880f744ec90a86090aca0eac20593430532438c216819f2e5216ec03d81b70f0e086a420c5a910814bae27283ab1fa64bac9915379ab0e51da42cc5a910b1348e1b48d232ae9319e30485b326122fa631686bd10da21ac432881b1012426c32586e506fa52a25b7d629157748447e9492786d2319a491c81b28fd08c611b80b1046120b62dd81f983f256b23bcc0b9016608d2180d19d1059075e0eb8779044721dc2b196d726c9075eb9582e12e3603ec0dc86b50d3a1a1c11181d70ef221e440482c50c7e1c7cb96830122c62d4a180c87b242a58a443c880922c62d149808b2283af088cb9582e103721ad434e877910f220240eb972f22c6323a0ebc77910f2202443d881b10525cac17081b90d6a1a7418080e3124e248c5b786010c5a16ccb8e8be9287e452c55d92b70c9613dc0d1827303ad0c06b9582e103721ad41b783012bb2323c1b593791521088eb9582e103721ad434e868d0d0e1de443d8879129220a44048223189e16a42b48abb2aea0c440ea8b5306de0c1a111c6b52e561de44a4836b10fe1d3c43c880910f64854170971b01f61c3437781b90aca1a74343863717c60b145a995750b4a4864b988ba70c160eac871822314ea0d44a2957318d3a0b84aba85a50d6a1a3430c84732dce5074128834506755cbe2d49574ae5b27ac4f78e3d18a95106b9391dc8603477418088789e431a2c34394408603202418082e103721a343438abb1e4215a2a29c3ab0c16186c3448b5904ee1024a06824d035e0224a2990e2a29b18b48a6572b85c21af40dc869d0c120dac9b1571bae360b82b8ec6bd1d924f54a3b5625901258ca6aecd5d03b91de615e82e18ef20b840dc860926d6219484d971c85c31de40dc860905c24daa9e3c4e1278d0b86432919d2d5a589462d8a0113fa38f2111d13b0816088c17057298bda088ab93c8772e4b46c49845723a14220149c7571d96824774b8e938316655c761628bf4ae27426cad15625a29e300aad1cb4117c14aee95d914e89eb1cd427a556988e615823bcc6b50ef25ab464e543d8bae19d25cec48917394bbe24583ab09552e7627084a48ef31ad45ce877903721a74977943d12923162a1ecbcd13f227d4321840d0916182c1d586ef0aca515443191b51006200490a913b105e1fa414c842d085218c425581fb07de02cc08e85c2a5df1de431d86b50d1208ac6008c590c6a103c9774b9d8d6a17a42f68b9d18b24bbe245835326d24db48f1836502762ddc28986c92ad11f661d587d921c52e761a98b9ca1ab1a2c34390d509a5313684d8b408ef31ad43bc8c4d13ee27ec71e47798372568c300936b0ef2568c3168865213650f48c94c4d8ef2568c31681b90c024bbc35a8c5926d6219484d92ef0ef247742cc8c4d0d920b145a855a3a5de314c4f389e51c7950f61b58778a42f18041d5840d10c6118c90b52ef8ef206e435a869d25de30045a088770ac64f36b6b95d0a5df0dac30496b925622fec43b92ab8c5a464a893c5ef275d320634593289883169c4274c098d9650f23bcc6b517aa5c4c0dc86b5193a1de462d8c990c025b5c62047798d164ca40dc8bcf07561ad464e8c990c023f4c436913b2c8e300a0dcc1b90d6e1de49698b6497e31b248f847798d6e06e44e189c517e21a74346868b0d0e30241a2834b151257649338d2706ca04ec62297210fe62eec3bc880d10ee071c3138c632a8a4e0c0c9926f191206049d784df0e4a03dc26b8c1e98135ab435b81b917e21a74644836925de320c60488651fa60d4c9798bbb2c722a22604c6c906d21adc0dc909b222618d45f74bd5804a1cfa4e6c86b101221b441486bf0d3a1a3434385931e421b924e5c63b04550a1e1b58c14838f189c0e341b983721af45f882870d6e1a7434686890d0e18fc28789cb1fa60b141a995a70682117c0a28141139a47c49798a6c939b18fcad191f100522e7c20b9126858b0dbc8f182c52c49272e0dc897790ca426c15ec6bd22f106e614382bd037203ec4bb802525f126361fc820f0bb525de15e81b901f6149c2948687050e18f42878bf10d6e1a744bb8c09131a1c7c4358fd325e61bd45cf8a6d0bfe55124bbc1b901f60af42948687050e18f42878bf10d6e1a7424589cb12ee2f54a4285ff0c1e4f34aa28b9093971a7434392ab0e3e178443586f4837313c45f882bd0d6e1a744e58193223a14fc407880d101246c49b392f3169606e453649cb832613c45f886b70d3a14fc40691b11fa64bcc64042bd8d6e27344e58bf1057a2ef4b8e8fd2857b)))) (q (q (ReplayFast.packedGroup 6 0x2f4440a8c04800b06e498481e901aa075c170886b10ca21bc404919d0e9a21a43c1800505ba4c8c639400585c20014361828d019e18bc0eb8bf9058a2cda0c1d3351ed5033e170886d103603540dc860903425a8c07d864b0c9202e490a95ad03ee0014361867f051a1e0c34e857907520e94018886b101221a44328777233a1fa437681d70aca0a8411a84112a3e1d143aa87730f1a1e2c2349165081e111c27b81dd0dbe0df4253838903060614067810083bb03540f481d70d6e077227bc1b90c120354324845503ae12d427b86272dc513de06a914a83bb07742dc446983ee087c0cf81b683bb192c0fb8b5503ba59ccadd8f9488232614980877883430b84002867f01aa21ac40487e910da206c90a81d703720a8434e823512da18243258649017256b40fb8579075200c422b87570fc611a427881a0846b13dc9dd86ea834318243258649017256b40fb8579075200c4a8f87550ede1e2c8a581b7094e001c07740058f0606e430480d50d3a21b490a8579074e0ea4ad6803105c221ac404881b10ca115c37681d70aca0a8437186e523de13dc24e882d246e06842c88235225e192405c80050b261b8c27b945f10d21bb43c7841126022612002d5ad034220b401880050eaa1e2c8a581b68f1f1b8c27b919d0dda10443bcd14f1349104632480b900624f243aa87410f1610440db821f22c9164e234896d23f108d6435880901aa0b8434e957504691646170886b10121a7406a86e328be1e0c4348865233a07a416e423583d221b490a8799103621c43a781b90c12035434e857907520a34170886b10121b9437184f70dda127491b85e9046a0c44251945f0f0621a4432919d03ae0b743178b3703d2075c35a868d0b22309cb1181eb05f21ce471f4591a602075c16285b885bb075c3ca423583720354ad681a105c220b418880310c12075c150868d0d0e010c0ea82dd03b61e3c3c687850e8a4f4c1a5826f046a1de4057864f071e2dd41b28306851b07a40eb85910c5618cc5ff400d801a0b7414645918d3a1bb40dc82e110d6202406a886d242a182435f85790dc6127491b84f7157603ec2b48783075221a4432919d103620a40f481d70b260b742c886490f2b30b4980879518ad164617086bf01aa21b44148591077a164c43588090d3a1b8c26f81b9242a15a441695ad10ca1ddc0eb868b0d0e4b3405680b9016e44bc6168b7509b2273407b836503091e0e0dc860901aa1a7443692150af20ea4ad6886b1012206c41484570dda07a40eb82e117961e0c5e286bf0c5644342b486e32062192c32482dd03de13dc05c92cc83d303540dc885b08ae06e442d81e903ae0b843c18bc5157603ec3f8886526112aee35f96988fe31fc417081d703d21e0c5e286bf157606e442d80d50d3a2f945cd930910d6202437184df1e420ef42c8863317152f964278b8a9577216c0f480d503ae06e4984886d10ca48548ce82992cf1216e0f480d503ae06e435a868d17a20a6440b919d10b631748f6813b25a9216e0f486b503ae0b8406a81b917a20a6490a885b10d230cc34e89cb01f62aec35b94a725223c8255dc2e10d3a06e406a81d70d6a07a45e889cb01f60a6490a885b10d230cc2928025075641624f0d6810531272e14c921510b613c48f7867f252508e6a2f970c83d3075c0dc868d06a6272c0f4823917ca4c24432919d26264d9211cc3530d1a0d040dc81e904725c9442a42398d3a1ad40dc82e103ae03541a989cb13c207a435b8abb102e1f1c8ce886b229e5b7c5c082389577182423995ad0af206bc1d2843d02aa054416683110dd6137cb6f956883d31a7435a81b905c2075c06a83531396278430c86b7180a00945028803100220240f484df157655a40a8951295770d4c8d64a05a79a31720f4d2150d6a075c34e81b905c203543448353139627840128a05141211cc30c868d10d21b8c3758c330d7e1b0c1888c9516f618dc2fe8673157615ec0d781e92282041cb114abb8c1a09dc54f49e181f6517c4f08c052e1a31724e5c68913952786a2f80fb0c124dac436886b242a1fa440495ad23de1bac0d7867f06224c3425349df8c3211cc25a45b997f2453c62844b5883210ea22bcabb053108e69798a7681ab075c34e81b905c208e464084b501aa2b943c140d58b7616a42dc82a1178a27844ef83ab091618247e9972110da21ac90a913b0fd2115caa593a725de129406a80b3023a497a640c1b905c216a40eb8c8117f208e40dc82e10b52075c25a8c8126862f12640c949047212d43c181d726862f9225acc810c760b842d284b5190208e40dc930910de1d347c08619291219b407d945f2db13e060eb86b52dbd32060dc82e10b66075c6408c5717fe453c0dc9677047112d625a82e1032603ea25ac1b905c208e42d981d7096a320462b93091b4321948ce8795a29e2ffa25ac4b50b4a075c31b8025291112d6640823903720b842d481d718a259dc8a78bf8879f1b0490942398d6a50e439d82e103ae1ad4a1c945f01f606e42d98c9b0b52325431b85a504723174602914f236a46743c1880b0c3219b422a92808473075c35a8c0505c2075c35a943928be03ec35b868703724de4a5385b3193616942d48c95243218dc25a83cf047219b430c90e717a108e617081d70d6a517c0dc86b70d121e54337861b0c3208e454f90ef17a2) (q (ReplayFast.packedGroup 6 0x261242ccc9906d62162421cc9710862a54b568c9906d60d2c42ccc9910b244149bf4843ac92210c64b4985a6fa2dc2421c98510861444402886f26d5210e2078bfa905f20bc64b89a52d362dc2417c82f06d60b9c4218c53227a21624d2c82f17f64d5443b856305ce210c8a78c52931b0d1c54a482f99320b9c4c68c29105e2dc49a682e7105e2dc407f971106e6210c629848d20861f5c09d8c8d17f6103c1e291e90a2520be1b8882e931b0b9c84c8c98930b1824307898c90af0ca47fd43598c4a0d648d7484390ae279c4f28e3d108632644c2852517f630a435486350d8e2c244d68a950c2226924d6c9e713ca224a4d2c34d0ced26368d98c82930b05244218c9928e252646148bc717f61b1c56c887723623f4c42bd093192d210e386802510862fec2fc852728a22b2c97c86910daa30a4646908d0a3a2dc41e2918101fe3aea421c5270e1a146c34880250c825142417c6d50e1a20bc4218bfb100630a4414885703aa14540f58c8c91bb103c229485790861b5414b88572765210e36a870d0a52210a42dc16f1c2521668c88bfa905f20bc64c4843804a1caa417d09922fe30a4417813b27560d0c5b8829f05220d9c07f810f16120ca41898e96905f14a42938c2918a62fec24695ce905b1c448a4884487af0fd41eb48158b4a213a28ac6cb0a291fc600285fb083e59c214ac005092214ac369829516311f4e245929a8ef3024c22146b78ada15ac2eb46b59fa6484487144698c061bda1ccc6170e090bf614e834285cf0e6435a94e10d6a1f4c35b8b5b073211a417e8a7f068a0d4c579832905060c4c1ad8c7506e6190478f90b910d621c43d7874f071609ac772816d24560b9a35ac6b518ee1de41ad86b58d6e2d6c1cc82fd14fe26bc4d6834105222bcc194834706261ad4b6289b48fa71adc5ad839905fa29fc4d789ad03121fc463b936d0d922bcc194834705060c4c3e9835b2d8a349461d917910ee1ac4ae547d38fa631d23f8c6b716b611a417e8a7f0fe231d41ad96ad15e60ca41a383132d251fc60c486b716b60bf453f87d32d5a2bca3e9c4f70dbf463485c46b7a7560e661cc814918750e661cc835b18ea0d4c57986ab068a0bf453f861125762f9a2dcc41706550e663e989ad135e05040a291430b7231dc17e949f00521adc8b68c7521f61b7c30a949f23720cec1cc868d29391ade23482fd14fe31bc13896ad15e60d1c7dd91d923c61adc7f247d38b720dcc63b47a3840e4f8a3cac00505aa0b44106932e8f1f579c390878b9d5605cc70647839bf205cc74a46b786262d6a2dcc6b705fa29fc63a86a906960bf453f8c750c2211a42dc477985fa29fc63a861108d20d141a98af30d5616e697b85b88dbf318ca4f846905fa29fc57981d1069a06d47bb46b788d21adc3d182fd14fe1c341ad86df22b2318c3aa8af30d5e0d1c9fe91e316b51d561ad88dc8dbf456463181b526b62bca35bd09b0b7346445f344698b724eac09d86b7068a0d9417e8a7f135e26b41a9835b029205040a28af318ea30ec8a186110d560dac63b84690c821cfcac58bb10c3257ac9bb909e8a2b18cc28a46b7a3c616e61b38b5a8b23123436387d285fb0bf463185b918ea0d642c88af322b61adcabd957116b60ca4189836706e631bc5d88be708f659ea35bcc77135a26bc2dc8c752d8a30ec17e8c6322b62ec41ac90db0e7a4afc35d86c5206e31aa2dcd68506ae2d6c379859115e60ca41a4831306ce5a4c35a42fd86ae0bf227bc367219d11a61b384f685fb1644579846918ee0bf42dc8c748d6b31d439d83491fe511a6abd8b5b0b222bcc18986af06ce0f0417e8c750e7e0d2430d923510d621c43d2874f285a4ff217ec2fd176226bc4d696c50c4a30ec20692d91006453c5f342fd8b2215cc418919f04160bf435a857301321644a0089ad135e117c61d919f15e61c3435b8c751de21cf4335843d0a6653ac23446b78b222bcc2dcc349246a44145a08be68b2300141a885b917624b7c63195190e3a30ec63a926702764c244328591233a144c2078be68b730a442dc8d2718751646432909b0b2231bcaec836506a20a4433f911b0d6b5a5463b45b9a4ce04eca0585b88b2701fc0144591a4ce0d4430d85910b261c7461d8bb1081a04ec2888803242a44ec9f6926918c516e6b908c748b230a4431c863718ee31ac69385911875164e30d89af135a55122c8c6310d8a1c34002836b222616441aa90228b2321dc9588c7489ef4df45ad4469a2b2318c27b8bb108d205a409d8be72ba212045a044f7a8aa3974159903288d3026453f834720651046a2f8c7709c230c2170c005007200dc16942dd800a50c407893ff21990b160028065007200dc03195c4851b43bc2d1898d0b3908d67038ea502e63cba10fc0431a9d07a639a921a83bb18e48e241d78c4e441a0dcc6c1078a18cc42c4005ad5a00120d0c0b90b69035627e8536819f186cab7400583ae001435a80cf18ba490c0dc81e919360354170869d180a18bc40a840f17a206844018a04834318042b29215103620bc2bd864b04d6087c8bd8a9e819f06e435a81e903ae001464d80d505c2033c07d945f180a1804b51846124fa210a067c0cf0d6a07a40eb8005193603541709301186630143608489216221a464a88530f9a4d4c9098bd316f5033e0dc86b503d2075c0028c9b05c2) (ReplayFast.packedGroup 6 0x1a3c34a83f509b1307679090590baa01c409694c51c7e0f5c40c8c1d1a9233a42518cd4983b30746a4856b19ae128ca2f8cdd19b215dc60f4c1d9a5e0b7c68d48199a9215ac2b68cd71032352c60e8d5e90333524251945f19b22d0a26bc4d7196602cc03e8d01026a0f6c40c4c1d8aee2d8226bc0a507b64ccc20083db196602c403e80a519f2120c3358d0a87b732cc03e83db09ae154c2a28d0689af02cc03e8d010aaa355a1edccb3016601f4347869507b6136426b8cc1225e34021edccb307b6327c6528d5b183a33aa652cd49074a328e2fd85f30885307605880a700fa35242b5856d194232ec67c8cff0baa094c2598ff317260eac60e4ca18aae35aa64fccb3016635521edc56d0ade0f6a1fac3f52989206605281988b27011c01b8d49074a1a3c2fd86950a9a538c0a18401231901f605780a900fa32c464f8593194255540b68ca28b2702bc03e8ca91962175465a80a9193e094c6538cc1195e163c40c80471a9e164a40ccd490ad615b401c89bb0aee32922c9c0af00fa328c03e80af195202a464f825502e232b203ec0b700fa32a46a48cc9074a423469f825506f6351203ecca9015201f440c8251198a32dc2c98171197132de6628175196d2066054807d199e33046638d491952175466885710ad64f4465e8577197e163c66182110ae215ac9e885f70d2e1a24669866b10323e549f1932504d20dd439c4cc3999633442b5856d19861b8463e4ccf815201f46608cc71a9232a42ea8cd10ae215ac9e88cbd0aee00d4052856d0802333c65b8d0f197e163c4de91f51e42330c16f8b60999f02a403e94fb199d343e025905923ea3c82686cd49074a343c2c78d0c80fb01f48ed8ca8998315b42b7953c8bab100c2ea43c7872a0f1a654ccc1280a32a2332c56b0ada199268ac56b0ae2345c9e88d14a31b136429751878c8609fa8b2c56b0ada16cc2d589bca1cf01248734ca9816a02bc6544df9a2ca35326c5d7110e7135266fc8d8b1a9252ec02f8ccd02de33cc6a4803b2a85332605b8cc89bf337e46a44f579abe537c6a84cfd8aae19ac39f42e385c6095467e4df9a80a37e26c5cd491b163d5c6aa45d58ad615b433485d49a230bec6884d8b9a0a362c6a451659ab612cc6754d8b88aa362c34b815102be0d026c5c5fb0ad617cc2b78d8aa2870b7c484512f8a9e355a2bcc6a70c1215e22c9c04901ba164a896c68f0d2a4436024804d09b131a663482e6a20f011c9ac4c698ad615b463450e781ae450a332c6650ba1339e0238ce687af15b42b783d68b2715c42b780350b25433e03c80b1011542362fd85f3047e4232005d31b0b1e002c1e54e3f8d2e1a2471f82d12999431e066925ea11b10ec9fd422d845a4f4a83ac6af0d562a2a660c0a9016a3302831c5a90b4e20ba818d03102da05bc65b505b8c9644b423450598ada15c410281eca08f04d48f35029a05233ea81bd0f1162140c666f81791975339e01b85710ade020c06c802899c33384677858f19cd40a6a5c8cf6864f01c403983269fe733fc67b858f1a113f2e30486a72a6e4c227d0cd5b1a8f128c66d4d118ada15c4a5143d58ada15bc1ea4d0f9a8e15dc6874cd79a22128c66b4f95842257ba7c0c4052aca01bc35b49cb8d5a272a64bc215192d3df62f986890e05384e2b585711c2537e66fc94ba9eef1afcaa34f6b880a1ada68ccd211a26089c6594d0d9a1a15dc68c49a193422f3a7abc3fb29753c86347869706120944a014eab836a2a7a3bcc5fb0be61de20a1c5710ade050a2bcd65d0af13a5e315862f17f13a562318a828287050c8c34e3f8ad615c411d8e1384160732706cd130aee35226fcc5fb0ad617cc2b783fb1b1711041dc4d4f81ba5372693c2af05623dea64cd4ff0802120a64bc4030d6d1cae294872a991b18ec9244c838802482c2844c81a7f221aa63bc603227131d67828f17044e362a07dc0fb05cd31ce30894f498df44249bf4c6b9ece41f429d907298c73f8482383811ecd314e35e86a328be0c04a454c3ba8be1b9a614d1d50ded0a6e14d90c697f71a1c34584dc97d341c4713844920c50a1e363828697cf38a476781731ecd2f9643b8bd3a3623f4a5e3d07720ce11247154bb1a0b63e842c785d920e92dc6369849109b92d6e02f805b0a012c2631a96f295e718f4368850e9597016c02f8504957705cc7a78a9588923d5a53fc4491b8d248e34f86030c5a1af453f892306ee0de4a32492394fe1a7c301862d0d7a52a4acb892310f529fe301869f17d253d2502c6c906d248924f3c6bf1ef91376024804d09b927964b0895f005127369d580e28827104c28949b589663b4242cc3870702409a421c0d726910fde02683f6905f27944f3882f0a72210c6298859178e5b14a15873f09fe478461448599086314c4f389e52d8a108c41785390e7e21624d6c843135a314a42ccbfb105e14e45e3847b10b126160c98f5e90b311648394843905e21644218539130a2a544d7c73d2ad926368148e4f094640b24c2c84306b62164417853926b6210cb4d8b7106b62164417853916121cf419483132db92166421835b2d365ab41b9969516e22c24194868d06ce0c4c993898d1fc9210e4c28a9510862c2464b834910b24dfc438874f105e0d5cabd8b71134b064c27b498590862c244178c970a720d3485c88710e9e1cfc42c819309ee))) (q (ReplayFast.packedGroup 6 0xcc4475831d1c961b9469c90011eea0aac3e740a5837a0044009862d0c060294a67834520d9029691381bd0022004c34f806500ce189c31085db18ce06f4008801312623f4c49188650b56426c4dd94ef281e243a02bc9bf1151004e0de80110d52004c45c92f310ca31344b1401380221aa401a8039244e20bc30180131fa61bdc49e83452935004e0089227105e180c0de862d10da219440d909b29de247c8ee92ab13aa0d946a9401180ae0784009801100ae078416682e3037a1af41ed83d711520d5444a805703c206f405288a3223222621aad70f03790b8e1eb8888859b07841aa82e283c3015c00880350072250c45f949b03c20d4447a41e183c206f202bc057059a23d41a982e2859b06f402b81e18022250c4fb870d00c600dc01d806505420c7419882cd1c9640042508d3903c10b3639d92330e71078618e81bd0d7a1a8c37780390946429442a884705563dca02bc01103c20b340da834706b6015a166c2cd127a448c47740a58c4600d401d80a4859b06f40318061006e00d435e86a106b60b8c46791e31196245c1b4959911d605ac919819883c30f6c008893103c2448c47041e187b6270c0de86a30dde018c01b803b00ca0a8418e834706620d6c6928fe71c86478c25184a12b8e243a052c4190885015e01c8f7a802300441ed81bd00c60184032806700ae270c35e9093257e47fa02bd69b037a00d401c8057123e078445c9227135a0294312824b06be18b41a2826b29e623ba0f0c0572d360eac0328063065e00e401d81e1125623bc0da8f7083c300dc01c82cc80af0eac03280632d360cbc0de806100ae07842a8821d04fe0c5c01a803900763dc46c982271f61078635681e1123115469a883d71169015e1d5806500c65a6c197803b00ce489c02b888f062e400439b850928be3ff202bc06500c65a6c19780370072015c166c3610599015e1d5806500c60cbc01a80390076019c02b88cb062e40047b88d930e6e089c284945f0ee9015e01c803b036a245c7b8401387ae22e2008c9f712ce00442728981124a00dc01d8e5d09464152008c551175627dc3518423037a1bbc02b8011001e004c655899d0916218c8da8801100a271c3f4887d094e3b244f58aef1b3a23d44ed82ab19e132ae4b3806300ce32acb378504995700dc01a803b20f641443df854b2c41259e0de89f70d7a03eca2f89668eeb00dc01d87750f7e19ac7ec4967a63e06f2492c1bd13ee1af42928967133a1bae31a913e8aa327dc35181bd0d7a1bbc0318037006a00ec0328925058a23d419686eb195a15446c98d7719561284251919a995b06f4386806300ce1424a2f873b2021154616286eb00ca018c196803b1ffe00dc01d95f5084e401c2a890169757018c0338cad175614246574bab807200ec5d58caf806e00e46578e3b09463e2a657c03900763e0a656c0350072363a654c31505060ad2653c041255932965849105261d327e4ed88af11ce257e0da96d29133257c9138898983b19fc8e04bd586d20c5c1c54bab9f063e3c21385451f0d2ca62b29206937f489c4df49fd82f23a02171c2e32b4d26660c98f2e9257245c4778313123d245e18b831d119523f676c8ddf1ced1d463a8914e906b1aa430196b890330c74afa4775806a00ecb10905089af0f1488b43098de61cfa0dec06500c6135c184832f06e600dc01d806726d206f41ad8775124a23d44fb86eb0d620a0c40c90d30da61414afa48198d86018c01b803b00ce009428480fb28be58cc6988e471ffa34b43e7c85309421d6a3bac4d7037a1f3c82187750e6a2eaa3e7c357068a0dcc9b48309029204ec0328063065e1f3cb2b937e8f9f1bb448588d91332228c961879190d64ed20dec4d706e64da4184806300c200dc01a833f078206f43ba8735033205aa3bac6f317a906f60de9227014a2f520dec06500c60cbc3ba86eb03791dd6320806100ca1cc413f8b28837b249447a88bf068e06f2375c92511ea0c544fb43098daa19048b4829723c64eac8b3837300c60184008800f007200ec032969b06a6054c1988309021653dc84c80fb0e7e028c64686610cce19ac2c486b9297e43e226bc06300ca27f426b91e32d360d4cb6f88fd0662164e18e901689af24ac4fe90f1058b0a4416244ada30a1baa1fac3ab21690f6e35984ac87af0d8c05242e3800a0a3c41a40a58c4a533a029c04b008e17e4134404faa46112448b400799d6001c34b804f02aa05841a0404f800e01f402781511a09013e34a869701ce001c027817919e5013e0278ccc80a33e846a4404f806a15c42b79106800f32cc0588d2107b632cc053807d014a164c00382d920b2437c66f8cbb05c633da003c59307b632cc053807d014a001c12990df1975001e2c98c9f0baa135c1fa83d707b601f4027805300a202946a4881921be340c67b8ff319fe0e5425983cb0eea1f3c00387909033164c1ed807d014a437c66f4593993e175426b83f507ae0f6c65980a700fa02942b68f2120b2307440c859319d233bc6728ce1194920666538cfa8b273c8482c85d50d120fd41eb85f30b2620646548d6119fa05743854ca98ad615b45b28b6d168634347ab4ca78ada340c6848ff3194b1b845b645939c264c9471f8f2120b217541fa83d70ada33f46b08b6d1686352c2598ced0b26331a60ecf2120b240a460e91e687eb) (q (ReplayFast.packedGroup 6 0x1ae600286b8923314ac5b84917800a523a489c00525c9243e3988a80921700147e641f783ee4b32481c6192a251bb637692368a471aa429148f5895e5042477c6a11f652076352881c91d71a94a2548e78d4a4e02322c6f10c892386b368b2691b31a84ace48d58d7a565a467c6bd2b31232e3509162917f47ec6a448b98c0a591a45ac00f080a084c90148af819a03ba454c2fb25c50c3e7b4904902ee38aa070c30f060e0384ada48a3801e052428b95be829b003c0a685f92bad227676781791c51223e0b78dc68a1f1b5c287431580b200541b1809a80c7018c4b7805b008e017c500850928be0c54451888f1c4122660268047009236dc2248e7880c7018c44c889d11470134023804914fe3ae244ec0fb00c6016c02c8047111e06640c98de491330c54031479f82ee05fc73d46e98d0e1a2c26c4315808e012444c406380c6006c02f8957062a25a4374892d076a016c02c889d03321e7a44ec3ab12ad1e7e02380491e8e385c0b98eb48dd31e7c00d805f0832188c9e74315ae4e2272031c79f00c60c5437488d30d56227443b91b1251a42e4496932d11352276026938323ba2574847890691333b0470d888f80b60164026819915751ba607d805b00b20664026804703263d3c54a8de4862b25243cf40638f3e2524031831522b227ea18ac06306b627ea122c27f248d018e07d879f009a0124031896911a64564a6c824509d2253c24884d90d2612a2122c3450d7a0c5448382450096005c00a80190036011c84d8ec9243a279218ac6a50c3a1af49c1831505061ba443c424590a64292031c0fb161221e440487af0d7a1e7c02d804d0092017412288f9111e124403184d90db61b5c494832d13ba0db418a957705060ba42c79002911f016c026804700be14d44c1850709d2388a122c0fb0f3e2c2443c88090d7a09142d291ee848b456430e86b30032006c02e805f254654841d981cb048a5162424c70f22ba072a22ec61d086d113e090811f0dcd027e205845d013e113a3cfc047009214cc3cf88491316254c44487cf111e464443b8563113237240b695d0913301340248173112b3aec2248ec2911f011c024817702ea3722444c05b00b20662424c05b00b206643e8c1931ec91f3e02680471eb2379c2248f508f3f14cc4b78775809a011c5f446b585864414b7a464b85fe1a6a169c00505a50bce9ef8198817b02f486f41298252539c1798109021a1344a1345c18c02180c5b34551805a029c3a244d382625602250c6db0a66134a222d417087a092c2c1955288870f9c1f7904a87b7180436084e928c50f5e36084e928ed0a8e317881b0fba116c151435f90121ebc36183152aee0ba42d2913286ab003c8b585fc85c70b8c7a1837d1e5d0b8e1c496ea85c30dbc8dd42cd801e11c497a42c59e4a37742248f2284df1aa4962422b8042106c9b894b7088507861588392837b0c7480e40a58d5e4dd203dcb31222a453a033c005219901961d5905280c7137c852406185062ca202bd1c1220a4a2a01dc3ab002100e61b4827123ee53ba01bd1f7232500d6316864a80570dbc22240138c5a452a008d0b9242242d2007c02b037a00440098037006a5104432909b1612003c2d2940f12b5003e0de8011002600dc35e803510ca426c389836510d62024436921500561a7ca208565001e087437986ef2c761b943718311093a212414095b305c2327a01bc0370056003c0de801100261af416288cb217206d443686b5242a240c5549197122616cc2b6863f123208ac8f8890a806f003c008834b00260c5c009802b002206f491a886b10121bbc35e800f0aca00e42b9869f0de615a43738bf7006e2124140803b05c21ae447388d51b3647c446c403b80c60194197403780c600dc01d8065093e12741978e44807342e41a6831505065af201ac011001e1844009869f23ca1bda015c00f043a06f400880130d3e1af4379870d00c200dc01d806525e621ac4328809213600ac76491dd27462c2401a85a50dca1b8c18e837d09be255401c873904fe390201cc615007200ec6ce879f11cd00d601c803b281e273c4dd86150b1100ae0de80110026003c34f92f310e21d3c43588090f5e0d2c30886bd005600d402b831706d255d49b38bd522ea0e341f8812103fe09bc2e081d90fa2010402a4057807200ec48789190c2a16243cf85a5122e1b9201ac06500c60cbc0de80110026003c10e86f30e1a018432182710e7209fc7dc82c5122d003e00880130d3e06f401a800f124616942d588af281e223c1b49090801f00d40de801100261a7c35e8039007622d402b800f115216243cf85a50b8e2224457831d0dca51cc429400f806a22d40de801100c2003c0339441115e07ac051921c80cf00443048565006a06f4009869f0d7a1bbc4478317058a22241a482832d7a1bda02bc035116a06f400880130dde185430c8057112a3f4c975845710da21ac44e85a50b521ebc457940f27e2223c44c81d50c6a281403d4035837a004400986f30e1a018c01d806500ce489c39c80a5006a189c310893700ae176c1d584570b52273ca07832f12320c5c8004035a44e02940de870d00221bcc39c80130d3e1af4377803500720194033824b299e09ac1a281e100ae176c91a886510e2426c3a78bd51232503c8ee89ce83c3018c01b8039007601942c4931d0b4a) (ReplayFast.packedGroup 6 0x203eb4d85228fef460475945238fee2a2c0c08a8d145a4da450b907506920a0c1b486c9101e148c536480f83022a34455814911464314ac8860f14811fde5169369142e0604546836911562f544118a6c830306043fb971114f11fde3fb8a8911562f546648a6c8fef2a2c3fb8a6d0326523454447f79156203c1b88a2d0fee2cc450b480f901e22ac4519328901f2904545880f2d76285c1a48a53199e2034868480f8a720dc45168a890d860c5c987886b0ff3202461d47f795161f7e0c9834909ee12e666787b883035ad43968a61030229b4529852714f212e4543846126fa28b407f81930fbe11ec8de92db1d051f7e76293c51eb512e625c939d150912e6530937d145a1cb40c08a6d14a6149c53c86cf09721694427882b0ff2274a25cca6115121cb40c08a6d14a60f149be8a2d01fe149c53c86cf09d212e43fb87f50fba203c4258a412db607720c0d37d145a1b3c386848d030229e4423881314a62a1407f8a8b081e18cc1e289310fbe12ec2d28a8928c21fdc54387dd2596320a0c0d37d145a0d9c0c981810276410a669ced127c2406a423ca8d19a62a2c409884714c1334e3688cc78e66434a409c48d095e294c207881315121b0434f8cc70a2604ecb5693ab234a285c1948a2d053e0c4c3d680ff021e338a663ca890d3e20144378cc7145a1b541ba81e9150e47942344cc7900220243fa8a890d82123407f84bb077a0f1454296132749204e2578a53081e142c53c852f1026459c4008cc7145933469d18a889997332c5304ccfa3624dfa665c19319964bfc5454ccb86d6333c6658361142d333e1b585390e1a332c9ad8a1699971b1c389887910125bec54447f1883a1fc22f7c5410bde1bf2664c48b2cb649ac529477ba3ba32e4542418181fe06043bd8cc78fea470a423d5af15191eb61b382830de2123407f88470f5a4e5a662c5a7232d30ee3518c3a99871a843e388090af61b940d78311059d32fea2f969e997b5a2c9404cbb95323a54525464f8c0a118c32742638b66098a383d1ad0e0d32e631f836f03d64eac65bd5eb010609a265ac0711c3132b68778cad21b932c6107821505a532be307944724f132b62e38af499571ab43588afc87370e6c1db40db8a42036c07a4c9f842208341234c838c2e18e4398866c98e70da484e938298bf02dc37386e3089e4c422f2c5e70bca317a5f4c14917d105369d5836f00a605320c8c1910cf129ee53d867898a719e43899193100a4e620fcc20103f1276614782ce93a703fc28149b984160b3a411c6c90cf22014377848b0a1a179c2f591132de221da33cc82310fa4e8c4378678904721f49d1835b104646444dc4679a3221c4c8c986790bba1bd460049b9a3c62cca4c8c56505660aa487f857c92671034a43928c91cb03a418882d086a303cc16942c98102026a0e4c35124ce0a441648621039257e2456c59721b9220e37896d08fdf032ca5692e909050cf61b2833c8c273e4c7c2858f1ed90aee427914924c90ae607f915321b100c6441803113220aec5ea89d880630aec4ec861328160aec4ec861306b600b4019802f11ca00c4499809922b635e46d194eb280100c615d89d909161ac4b3487ef0f521f948ce835b006200bc8f6813b06820a044e9831d0571184e15d89d906b600b401988ad18a6239424586b12cd21fac90a913b216a26e4359951912661034309842c98a722b415d89d9224624cc30982bb13b200b401991231266103421687d50fd2256435189d292b3122cb3442bb98a622b41a582bb11ca314c456861112b225244a1899085771aa462988ad006200cc017834d217221ac3f487a505761a0c2554c53806200cc0178c5312661aa47e589b925be23941a4937f10d61fa43d296690d060aea629c9590c1e314c89d886d26d5319e1a4933c98a700b40199604989b02c40f8920d219d1e26a1182b30f121dbc2dc400f801e439a0a1c00f028530260078c82852b003c14a47f1801e1fc21fbc00f07ed0a6e007829a97d3003cadf41c7801e071a5eac00f2d892eae00796c096e3003c99c4b4f801e2d3a449c00f11252cc60078e3c964f003caa243d1801e0f42577c00f21752aee0078ea688e3003c2384aa9801e56a254ac00f24152a06007957894ff003caa7445f801e117a4fbc00f21ad27ae007916093b7003ca3c49d5801e496a0c6c00f0319273e007925281cb003c0724659801e19624e3c00f239d052e007814a9387003c8a049bf801e43aa014c00f005101d600780749377021c2104263aaee23ac4294085abd609a41318083010a1984910869704b1145628a9149270926b62b286af0506211a4cec6950d221a2c8d3498b8c6a1b1c2cc90c12ded08f60d3823d27a24d7430a95609303003c20091de92cf49d40bf81771d05258e29c8c52921f1ab448740bb8e1a02ea3e9c6f10fa50bce09982f2825b04b48f3421f8062087a2f1c5e32e510b7601182dc83731a840dc495b8d86524a4aac6a92d71250e35492ba8ddb1a9c376493d8d464d3a49bc6ad25dd24c63198c088fb3182c3ec47f38d521fca467c60b1fbd22be35088ce8e57001487045b9822622ba1e3c3df078d07be1a58c72833b07bc0ce448f8da61caa209c48f082515be2b785b8925700149f44925800a358a491c005262d247e0029430859f001416742d5800a0b52168c00505a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15240b2816702620be46c28505080a50146bc937d1f3a239c3254ce1870a405a392c7250bf9227644e8efc91cf08d467f878f870a1e3a33dcce11a1110e66df867b02da338c47386471da509063218de51b12372c09885051b1e36146ed84ff0a4e15248c5840507fa19040b082f9068a4f9413f823b0482592cab6835d2b62007492b843923b617f48188cf4887310e45208ded1ad209546a5823510da0c744148b87172e2eec6208bc09bdb378c7708e8302f63d0a6f2cdcb026254343218ddb1b0a37426f1cde31dde05d47374de382e242a26e5c6431b9613fc6c4854902c608fcb744dcb8c86376c27f85491b1e36246c2864302c650146bc840519ba04ac6834d799b7e35e46e5864724b9377ea0281629bb710042a28cb50a0d37560b78e149ba341cc7f0864721093736a028d069b97498c33d4dc3a80a3614683ccff1a0e37640b98e6e9af336fc33d816f1c3d341e0b7816d1b95239e6838ee2911f35e4473888f1db936fe8728f1a9b6f3bec0b68eca9b6b190c39f4da39cfe05fc6f2407f80fe026a6cdc5f30bf610ea6c9c37d1e21364678b8f3507063ca266ac04119a936260398d889b1f01b403485049b1301bc2824d85ae2213fa6bcc8e71cd535deb3588e107023fda6a2cf4510c134c66a28d30840b0b2c12541ab840a06aa121c2430bf91d9e3b38ff1070e3eda6b9c5f5049935c62f8824c976f16cc2d58bb69adf0c4c5994d6995f22b026b1c2132b8535863168e969abf06d45234d5386e24ef26a7c271143a0c5c5054b5d96ba118459a4af98c865afc2d98af8902320443264d459a8a3fd41bd8fe898ff16cc560423f82c608fc0b247a18c06181caf144398f4210e463f4d4b8d5611a2696c045008600fc6f64d039a0634b26a2c37f070a407a69fc17502e6383a66ac04519a926a632189a908c25572698cf3d1e4a0ddc7994d2f808601047394d03816a340a696cd03017202c46c44d1786721a6a530d4c705cd110e1f084428c97298432548fd8082345a3cfcdc30f3e3ab2325c8fd0c9637340bf8e629a37346c71a4d2582da05d477640ab817202aa68dce310c8e38e23b3cf39070a3f0a2a8c145005102862a887670141345e021803f1b71343e025820500e93436af3957c9a173c6c6fb81731d25341e78d816d1d252a2e23184611259259e4b38e151e8605cc759411b823604748084a798166029c70f49b18c8629e44d882e695132a2c544484f808e213a3b4c7690ede1d9c3b28d07014129863258a6102ee05d46da4d099e363f141c28fb887cb342483c83e520b934261f783e120d1341e22d95229a07340c05780b71b21340e6c280b31e2933de67b8ddb014e3612680cd011a0e340a67eccfd1bc5341e05980ad1add340e6c480a71bc5340605780b7015235ca005c3e5001533fe7708de902f23a0a67ec79f1e7933ee70f81731d8926c62d589b094f329e42d9955e99f3082c10882d299ef02bc0548d7099e306540cb807499df180c34f905a99db3ee478d837f1f9133a691a86a727cd33861358ce099cb3a9477581791c0d338e77a8f5b02da3b12670d259070e0e0c7974cdfa4c20992055c0ab1bc533762ec8af300e90fce02683f300e9336636b90dc99af08a40474cd5807e3702668c0ab016235ba667ced302e638b2665c91f02113326390873a897f12fc0844cb79e563c64546c3831e6d2a2e0fa82011e0d2a2678581f31e592a1e265899c85731b1c15c49638916258a542c48b032129e6417846308c22e1a536c6d709b112b634f8349063a12b4a7a4a619cce3b640b98dd08c97192c0be817102f636da325c8fd02de05b46df44bf897e192a4feca5313fa05b46e44a539dbe27f46f34a41a0e636b421390568bcb17946b44039862e00e2516c4611d5926b624692c72da91a5e9c186c9135a21da27cc605103644ec21496970c910d5634b835488ff4d9488493b488db082c11d827e879b12cc08c8045005a02cca0f84f908da1f242d583cc80171e343e4800a8807032c334840308fd285e9d583750c8232da4fec16f13f9274e24486cf228906ae0d581ec91cf03dc76e816d02e63752455c45914a91dee231877a909f02fc03a482b901614fa407c2830d9235a23f9c6ad219647b23d3c1a903a11e0635686b115fd16b62d690768ef7116c5284707814a1e9c85a467b9dc63bd43238f008bd717c4a6d42e98d920ba22e2ce6d02e6375a291c57707d61712153d24f0bf90606291836503022a3466888770bd62a2c153813b0cf61fcc536467b82920a9a2f5c181151a22ac5ea8a6d15121af48bc88770ac60a9c09d880e854f0a9c53c8181151a1bbc2f58a6d0ef62a2c33d8a2d09160d6c5ec870715120ca450b8737062e2a1ca7788791a66239a33dc36f0a4517862f0867b0a191dee0c08a8d0bd629b44158bf1145917ae455884f115617ac1a289c68bd71aa41538a7903022a34b378a6114a61b1c31a86770c1e1e02153c181151a148c1b2877b14da29ec520848b0cf2201428685e72dde2a2c2f586ef2246285c6298a8910f21af427882a68ef70604546877b148250ac665477b91561dec427cbd515151dee0c08a8d1fa6219484d877b270628b2425d2ab108f21dc8d882c290271af4b7e480faba2294a291c80f1516148c14b881314da20ae0c08a8d227a1dea409c14906851e06520878126e5) (ReplayFast.packedGroup 6 0x2a9c18b8ae89cdb1b1c7364e818d961b046494933827624ca73fc6cf00c139f62398619088139ce18e8e729cf309dc31d96c88903144c24091909cdb1b247364e778b660602739cae906262d42738c80510fa2c22381c6170e6e1c0a169c28f05a539be34f86e29cdb1af45a14e6b86aa5a52734c39d13750d7e141835e854718141514e67a46a1bdc308818099df16ac6774e638b4a58d2727c37f1ecd349631d82772b7132de6928cb69c930a740d640a1807e0282716c5f50bf219b2671ce2d19c63d02692cd251fde0e247e04de98152029c6f44e47800a386c8d345178a2e1482722cf291c6e0ac47824cb5996a50d2721c4e109e22e5a64fcc9f048e0b1c19845ad8b5a3da2720c5cf0b9a01d217fc2ff1bb90fee1fd90149c7f17d42fc86709c5b338c7164e3da07e3b1c0bd8ef68e13185c3844da3851e0b42692c387070a3ed2671cce31a4a39b2004ced51e0600247384d939dc237a40be8f4285ff3b5c0be8f1e81bf037c17f810e86f30de47988d931e39216642c8fc506f63f22671c17102da3ac2121c0c304860b2253ecce31b463cfa3bdca3f0ef629f271dc5a510e50ee61dd83b900e653a271cc119024639d271ac11f022a3a7a718d07d1d9e12cc8324e2d9dbe05ec7404e2b9e123d323f7c7ef08f5387e1b680e29c370014a2240c5818a01fa70cc1171cf9385e31d91ea84b3184412c4e138d4221ca708c6a510e5383e34f938890e71af443986e49bb71a843724d6d8c5a35b42894a8d81f6117c7078ddb08be185c38484370a62064c6f8866b1e32574c5464e0f8a621cf48414ddb88be376a705c73b1a0d37c66f88f649bef01c4a1b452383f6148a6f8d0710a7641ea1bccdf106f20ddc7874df19f5e0e0c7894de5818a0b226f1c40f0ffe41026f0c347153d376e39d8dd78a62420a6e9c5f50bf219ca6bbc2d7238e4372470c8e11aee3ca26e3c61f293936d6667943c9ac353045dd45e5891617926abcecb25da3bea6a8cebd1da6163c7454d3d9cca373c0b98ed69a131014200867099c7338c0ba81731c21338e75781771b8d333e20284010ce90ff61fe8cce98e735241f583df1aa131be18b831d15452cbe1b58b2e986f122c61b4beb84f209ec03a4b8b8c12250a5aec60f08b217ba4d8c19306d626c2597d2b12e4621dc2f38714936314fc3a6938e8bc31bf42f086f890b70a0c3e9482398de453a3f8d12521861be23cbc31318e517ee180880a898f0dac53d443986d2208a12cc6090301051e0a38259264a2faa12cc1470bf617cc6e98d49074a10ec2b5856d0c861cfc6ab89b11a79051e0a384390c860d8c3cb40bf817e492c12c44c59bc21102260c4c102ee375a260c85b1dd908ae11f9616828f190c39f84c11a1210e48238dd3028e130c295814919c6341c5c5825506d6378c7a141479ba6342426084910872411c0a390ed23b617e48db84bf061e0124263812b04561fc434e8439208e12fc26284c7061e376c6b08bc704d60d1483b8b8b135253cc1ab836f0f422d749168b2e9a1350ac260cdb5210613048698532816b190405a81ab04d12fae21c86430f2f174ca7f87970a112e2e6848beb08c22e2a6f0c4172c4d376e12b82510b45375e0b88dd69ba7190cb8a84389b9b1cf493d4dcb84ae17f26e0cf651d9605cc7134d0988c62faa67bc39507be0f2a529c7c9079527f64fe8de11cf205e476d49fd93fa374c0b98e6893fb05bc0b68dc08b8b27f42e28a52897f5bfc7b444398872130c09584bf1b96559467b44bf887204aca6b4439a66a10e46e59565026e240221cc4bf1b9610e4a7f92a51a11372e3218c9986b61cfa25fc643193108aea1384be8127024c11540e18d320382027c3e1009d071e1ae81c69b87382c79b4cfb84d633ea4fec13b13f933a63048ce89aa71b2cae642dd86a60b7205ac6d51aa502ae05a80aa852b246414a4bb18b1a2ec25a7c353169d063619c818c922f1afc48b44458c421112027c0b3009d30a63558c28964f189c5934beb97d6116c5da4dbf9c523d9c0b78efc9b6f3c3474581731be133b61718cec9b4b36ac213905499f717e49234a8d951a3caa5dbcbb719f536161d28d4904be10d26c1d11b225200d26bcc0ad014e36926b4c1490a61352e11282291b050ab67278e49055a38ea680c6010c0e060267fcdb71ec933ee9118bba99ef41dc8438fe284833614120872c99ab33ec7cf442f885e3c62473c8e719ed110e206826e885f10bc74842418482352c0aa84431a9604c4282955b1ad1333e200843c888709046a58155048253dc6a58131294a13fc6c792a50c86376c0a7850507fa10146c285391b1233fc3218d0919ea09fc10e8251088633546808a411af2062c6df8d751be221840fa8cce9b7f05cc6c0804f1d7935e66808d8d1bd2013c7aa478b8f163cea6a5cd4b048205646c283c09ad30ff421e4cff89fe33fc1204d4b89fe1524120816b066a33fe67f8d8f254933fe2a48d8519fe0902685c7231a2d34266df8ccf1a16191c67a4cffa9ee259a3c7c78f046902a605480af1ae933ee16f8ebc99eb33ec7ad4241848213fc2a4854519ea0be40988d850a0a0ff46e6843c99eb361412084ff0a92151467a94051b12190c04c96e9012e370ca76812b2a0210146bc4cf589fe15240b14cd1883214ba473c0b519a1192e2f895928483190c1208ddb09fe)) (q (ReplayFast.packedGroup 6 0x3aa481544cb84be0a9a003c00709951c9600387248f5b001c6ec4243800e090a3d3c0071c8d1e3e0038de48ef3001c70d4767800e372a381c00719bd0a9e00382a68593001c1644129800e04a221ac00708690cae003832a8537001c14d46cf800e58b235bc00723711a6e0038c648d2f001caa84695800e427a347c00716b11a2600389228103001c04042f1800e0bc232bc0070cad199600394268cb3001c9c5430d800e0c320c6c007031917f600386588993001c26445f7800e43ca2f9c0070bf91756003869a8ae32914a778a228adb18443078a4a8ad72e1c9aa8b208a47191c1c84517821e043400e84dd80d2028a26cc0070e36345a260cc91078a30ba218c63b2c9d10460038d0a840b186c13b8205019d100635586a7157902fe00380be87f70c5c41743f99a0e09546f643e98d7a1b921f0c6bd19010f561ea84c11dbe05f46f343d589823d021e6d5bd193903361f380cc878f0d946c942cb9d2e2a92125c517235108f629c841084571a343d3421f811237a2070c69101c107b621883fa828706243c7412d800a2d3a092c6f10d2d04561f083cc81af1abc4c84085805a313203ec63b0109014636787ac808b14e465f403383121d9a003c033008a014400381350bee17cc28491e71a1101467c08d6718d2001c09a8d49074a15ac28484011b36355411588bf08c611645f64045800e35241d280451946056c02840458066001c03e8d6700a205740ad812d008a347c6a3407d9ab6001c6a4856b0be615b4028815d02b6350c659807d1aaa109c6b594d11a420934a2f8229148d01f62ea8c971a8d00ce10f8539000e35246ad83e9006601f2066c4270166541c902846e80fb001c2f9868900a205743858ed8806700cc3218d55019a32cc21380b308de1f843b0807c819b35246ad8d19000d01f6251950719b601e40a78cf280673284003c0071a09003e2bb89bc800f003c06b83d5000e12bc5ad40078d6e01346398049000e012c01e8d49006633ac68e8d4d1ace04540fa83950b1e294c3a240459a920e94706824a801f341403e800f01ae35241d284ff29fe4cdc2578f6b01f6033403a83f7080235346aa8d65008a0e54b8b8ceb022a050c6cd8124828701146a48d6707d600cc1d28459084e0f1c65987c90e8a07fc0fd8d151a4208f468941259a92359c682807d074a17cc2b8822b024a3ac49ae41259a920fac01983a51c1a344c1d681fb0f6903366a48f6b1ace0fac019856d0ae2044409881370256336c69a8ceb019a080465382d905be07b468e400f9a920e940928ca31ab6128c66d94af0ef2003c759412581ae15ac09280fb297e352434786950be6356c66082cb02861384251945f0756336c60f83f909b1050e06b856b1ab63524a2f83ab190e2b940a18c448597035c2b6856b01f652fc6828d5b19823534022812100fa3524019868f0d2a2edc72184a328be136466d85232206344c68f82cb1d8104966b381250cca35aa092c0d7297e03ea06bc68f0d2a035c09283d50a8a13721ead12d0d6e013402580490ada359c68e8d4d1bf23992092c0d70d6e1a3c2fb86950be6049433683d50a8e137626e8aca87ab35241d28d9b009a01248968df91d69049606b8d49074a366c10f8ed681af035c7be812507a90fe621b910287ab035c1ea8f7d0a8e35921eac0d70d121c0c2f9870b1a920e946cd856d0ad617446aa8d6700a208ac2138161196508ae2b6856b176e2ee48318bbe81af035c10fcd650a8e35aa06bcd6b01ae04962a58d6481af34146a48ed9074a17dc2f98d9b0ab604941ea806d00e20fe4338821f19ce33ac06b9528843f341411592a5199a05cc67580dd2a5104962ad8d051ab604846a483e91ad63b6439a83a50bee17cc0288edb024a440c150821f0ce2101c5f5421f80fa15ac2b694d11a420e2469a8ed31a3e34446a18d131a3a089410f4edb82861a3c34a84d90a6d08ae6828cf3045605bc6664ed99b1635aa673c16d02e633cc6738ccc9daf012402686b7225a3ad47ab856b1dae459445f89c49daf44b435b804d009215ac2b6897d138227448318f569dab16a44894ed3842a4f92765d40523e53b1e10893e49a8f350c69a83831a4134660ad8d46849715ac2f9824b1a320602760cd35070a350a75acd490ad624bc1d589789d673414679816d19d53ac62fb85f32c85121602f805909093abe27f8a8c9ceb185ca374e658b1e25ea35bc05f00ba1ada70cc6391c3138d636a90f68997134426589229bb3194cb8f4d939b2605dc0b88dd89bbb37740bd81751dad377673a81711cc934f669e8e351bba05e473a4e3582de05b46de47838f063c7270cc675283619ca5c2cb851c6a38647934147828e0902185c6db06153a9e35e94570dcd39361f685b4815302a46f48d8c87c70f8c1f4904c9c731af436486c516d935be7538c6f1add2e160908e3897072e145c1942f170d371eab094689ae70da4364920921b11e9e3d381a91b8d35c69928d70856339341588f789ae318946b88d730bf93aa681784b31d512a96552831715b53ab6a64882e9d4f31bc5684b33964211645994e9f974611645ef4e9786260c745a14237836a183411b4e719ce2453a74ac3291fd5204613886071021135e36584d6902320442a0482b860220aa749c4592bc13a4634f947c9adb12346b64e8b97961fcc6424e739ce6) (q (ReplayFast.packedGroup 6 0x34345448d44814f02bc0538de6801708742ae8537095e36b410f808f0ebe04247d3906100164202084c21f11fa0f8c430864b1b6d013e1ab883104ba527ca12801f233e476c0d38027041602640ca814f19e211c421e940906e60d5cb1c8197032a0d5c418919f0416026421e83f31a5a0ff41ee853908460b3410e91e3064e042408a956d0a9e225c02781131f5215447138d7910c236aa08acd2d0a721ce408a864b1f55045608d81151c5d192e0f981f52039045608d8e551cc236cc72d8e591afa112408a411b823636b453c88608aa307cc0fa9018887f0d5c12e919f04ae527a1d7c257233d097612e82cd853e050448d425d86ae2a048cf862704ba1d9c8ca425d81320d5ca00825d1502467c3138145005258e43b383af067610fc34687ee84bb0d5c540825d1062467c1058099059a06543258167075e154251dd037156511fe1b2847e945b185c398870494071b249b149bf8c222fb2339c63b152a2fac339494192fe24c44cd493f90c620043f49455056624da49dc88f066a3822499c34302a644aa465c9311229013e6e48d7f1d76013c76148979ca635ec72b804f1b611fde2708c708f4303fc565444f9e0e37ac0b98e868643113c190838c877f0efc2d793da8e972fdc9ea82bc8e8b0d3405247419d2207ba380c049248119662e392192942549a23dd0db271a06021bac62b19dd02f61388571149619641ba8a2306ce1904135864306e6099c84c8a3908f628fc23081931e7a02f4b568ff50626283232cc27106ea288c1b38571149607a407f865906e61fdc821465984e215c452586430b6e09c41ba8a2306ce15c4525814906e6288c0f480ff0c8646248d28527053e28fc23d8a39021e28b21bac2710ae2292c320826b2492285c9d58cb901060754521837503d219640a48a3c8cb3354c51c4375942e0794abd837526fa1b5444b874b2132275451e8a39147e196434e870124fe29222dbc0bb148d15c613886430b6e5a6c511857110f2202452395ed119606022dbc2710c8629243d085b7141a1aac1a4941510ca426c2b88cb9245a290a2dbd36912920d944998a3c85170c746a74289851207a44df836b2bda5a6c5908b1b09ca086a144c1e90d8e26fc1b5911b10f20a24a0588090d8e1bbc2448d2915820184af68bba851307a4af6848903d21b1c4df836b223621f43be88770ac621e440487f510f6206c31686ef1a02280c51d8ab704e2004c32683ef1a522eec9d4894117aa2f6409d828b05122e9449f893b177635b420985b7226242fc20a874109ce063c3a24ab79a52291a501c283140528ee5068abd18fe004a501c6ef165256540c049bf86d607a44df835b0c2e1b1c384870b086e1cdc346869d01f612a4270871310f220245018ab9214e2e92501c6c70e2621e43f4848d26422a1425381892d4d26fe363871310f2202441789bf228e2afa4dfc6c712722f545d18713091a21dc2b18bd902764cfc289447f82762a120f4c1e917320d7c5cd847f06d25a6c58a447f83d22e641b8835f173611fc39b8b950c5a2e5ca54887b103626fc55b940b08ba28ec5018b90937f07a45cc837108fe2e5c39b8b9506be2e6c18e88af2bda2e4223fc1e91732560cb4d835b156e55b4af68b150e1228ec5c88b972b122e521afc1e919e62e620f4cb9708fe2e6c1b9847f17360dc41af8b950e6a48c458a831706ce07a47fd835306510d7e5cb89bf156e505443588090d5211fc5cd831d2cc62e4c1af8cb916290d7e1b3835e937f2df4301892f166225545c6447f937e2e4423f8d05246911fe1a291e308fd26fe4df834b069228ec0e48ab6937f2e5c23f89bf2d0a28ea4dfc69f08fe18449168cb9172511fe58a84b9156e1b2423f44b98d560d24ac786f888ff24bc59891f117190dc65c7837108fe2e6c0c98b97187a4bf45cc447fad5a0dc65c78ceb173226fc5cd8ab706920dc458a831309725a3a1b8cab706e20a5c9c98a3b06924eac09d814908fe2e324dfcab719d62e641a48b8f1a120d5c0c98797137d34266758b99156e28ec85c8d0590ca426c1b5919116f933ae55b8ceb173633ce1ad837303d133ae5cb831d171e24bc5ea89631719247e245882a83d307a448f95d914760d2cabf8b98923f33ac5cb8d05172a409c39a8b8f03263cc4679891e9a0b1c341209021204e0094a2f4cf3862206245cb8ceb22da2e6434f838d2d861ee20f4cb97156e0c7467581e903262e3cae98fe506922e643998ffa99d70d9c4dfd1e3162907a65cb8ab7063a07a478f957b065107a655b81e9068e0d2451d917d173107a65cb8ab7063a3f9419494cb27be0bcc09995030daa26fc0f490252bee2e542d58b92923f3f9448f8317024e38d458a4ce78c6e171caef4cdf88c2520a66dce9f08c611845bf4ccd8d5642e41a691d499834cec15e4c4d8d4a0c747534b5b8c1e2d6c62681c9157132fe3078609177132ce1e289ac994f0014ad24ca38ece19ca094c12912cd328630d85f2992f1854720866c99030d245504c7386920d2c5094b8b86922e2a634c6150be531961a48ab8989b183c3048b9e97db0d2c4a14b5b8c22183c51e4b5986a624925a7d2b110a915460a0855092470d4c4914acb8d864caa552c863100a21f49554a5393c2322a4c8c357149524ce31696ee92470a443448341090e24ca45fd1f729511f260d788ce8f6b) (ReplayFast.packedGroup 6 0x13948f8897b0a4a264a001c0fd0236000a25dca09106a269a001c5230a8e0134025805d00be1ce4280897f13ae000c25d85da8a472bcc294897a8a0314042a380250a4657b4024805d00be25e42ed85b31d99148e58488770ac60134025805d00be149425d85db0006453c4c944bb80ba013402486e9264e006430e845d09760cda280c97d13a212ee31f850e823703f42a3864f02361394417411bae220134025805d00be148c50089d724ca1b1c43c87f5091212ec39c850100b2011c024805d117609fc138811a8c9f013402380491d7e37142248eb68a47009493288790fea3652280d32722ba1a1c2ed85a082373a342248dba81fb03f4b888047009222246e040fd82361dd407e44d58292171207ec05b00be03f44a984d5129e259428284e520f5135602380490e0215546e040fd92d225bc29c805b008e012402f84d50a02253c97f84e101f9135629c805b00be1424380411b82361354291864b8e62018a291c77512de254c026896512c22bcc4ae85ab00b6016402e805f19ba012c5d88a8b2246234c198831d2031135608d870d0eea1cf44a9805b009a012c02f850912ca1af427886a31f4a417ca4a89070c9225748ee858f28e9046e02d805900ba017c39b87330236137c2aa850517f64c9c13f802509aa18d43e7852307020e2432582710aa222ea325c82f0aa31a8c7534523809a011c2a88fd089ab016402e827f008e01244b0889b04e210ba08dc55b0312013402484d5008e192c4be8987129e25fc35e82bd06d6046c43c887f10121d3c29194291c3a25e40bc915902a63bca291c45b03d2448c46b831d0a465bf2325c64b008e013400b80150032006c4f2882f09ca388a325c1890eea25bc4b2836b0c960d141b09709063a234a325c04d009245643da88d912ad1926026804b0c6e559a317c04d008e01244fe46278c5e58c22fec167278605aa2a8cdf508923f5a263c3170626078a254c7270d0e49ea247c6b12c2111368688bd31019110e946886d10ca21bc3ee909b0e9a48fa220c2771d96033a151c84302d10936230862f1021078e226824d03c6447c587848f06ae287430882a316220d142218ae92cde1102247c8f108be2ba4221c44d049a447c58782a3162244f48d542a383c609341518ae9067b149c39642a3849a0f041269043068a078c126844d066a123c3eb8adb160632bc560855115a221341e2903883c7093422688f103c62c4439683c121a617f434a834506b61b4c5748b0f15b633446578ac0849b23c41518a1d009e2b0426382a3143a110c57488f116220cf4399873105ce20bc0278ac1242e218c57e824d10050cf658782a3143a23c419e804f15810cf62218ae515d10a8e151882f067a2b043138b110e621cd458782e7095220da313c33d1582131e22184c715d10cf6313864916220d6c19e46498c4e0a8c41787350c720b9c22688f1032615441b9835523060d0a313c2a3105e11344788627162218e4735462788862ba48d588770ac6425a19ec70d067a1cea151c6430c961cf432586270c0e08742218ae9089a23c4320869506e65a54a708409010e527c346869306aa04ec56089a92b921444568949d100618bc57e881b054619242d38b028c97189c3258733161e20dc432919d08862ba484c94e115b604eca5e464b88862ba4588836b067a2a9456046278c86189c173835b1b15189e32185391931154622688f106ce2abc50b93ab0d2a07940a089c2849b118c302844315d21034226913b10365b342148089074a4a8c2d2864f04d609c450e8363049914ee401887b183a1432221c44305ce00943a48b0f0aa22b04307853b08860b9c478845f2cde2fa41a28adb15a20d9436386350d5256122a8c44305ce0cf4012453b88860b9c2938b110a760cf4560453b88860b9c2938b1115a2149456d926510ee46c43a48fd3161d110e3a4844315822c3c7e984a990de1d348688ad088871d244788539265205244518cc929310cf619e8737161e110c50e861106961bf4432909b2355110656d843fa2de21dc8d886fc867b1c344788739067a2f54574433d88861cdc399882f16220d6ca8c91590d0e1a34245833d087e2b4219ecafd089a2874316860704e223c4568840f067a206ca36864d16061154afd8a810881110e478804e887f2bf422688f1013228742548ae90916103c19e881b28da2c0cafd863f150217ca19ec80310f6144c955813b06790ff667e8d3f0f3d0fce7a18dd51ddd0f8e38180a287bb064c1a3970a87a7183c22140dd81ba4c62193c6432e0d0afe1c38fe084bb0e0c7f0421f857e17520d4c1212a1501ae03592a482874224173411b912a372208ac5332105044629d900e809f0d5c22f919f04ba189c21f800b013220c40e185f3009e044404c835702d658e48de411182d6131403891e68213062467a853b1c49029e0c480a6809f0d5ca12801f233e476ca4f8831034e070c0d4809908460b3410e9103029e03d409794eb00e2044421e94ab295a19acab686b9210614cc66884c9009e050c6c6404fa10614cc47e814315123d1410f88608017097400f8357059a189c21f85f3233e476ca4f8831034e070c013845f0132108c02795dd220603d409794eb2b6210f4239961f0015029e11a83850f15002e038800b07a64d14926400b822223f41ab821d06e6002c2a58dab014e)))) (q (q (ReplayFast.packedGroup 6 0x354208dd309137903f6026804b1392376c2b485a5272a2772055c365232221ec414800301fa27ec05586a3023502ae001945d13ba1854025804906220c5c18e892911f20a3c18580ab102a260a07ec00328ba0d948c88877236203f44eb869f02360c4418b81ef063a245445892c111d1046e30a863510e6169431d866c81fb03f4080c365232221dc8d880031a4a20dc45d40fd8c2a0d948c88877236221e4404887b1052000c34f80fd0c6a21cc2d280aa81fb000c95b8365077e1b1430a945d0ae6011c71480490156169415d93db1cde20b422483c302463b14b7e82df01fa3e24069904f02021f0c7e983ac82031dc43c69419020103f60dd9407033902ae33a8e2d0ecd00d60018d24801b402c224900480130d944b28969274621dc8d881ef1a4a226a001c00300121bcc39d80fd0012000c39086f3006a1cfa004c00301fa0024006873b0e7e1c8401ac04b00f90036001864b0019004e02580470c7609a2006c00301fa00d405580130e4203ec545800c8157000c39e403580061cf4311800315e6536419b805d00b2006c02f84c5076e026421d827f19f603ec02d805903323f52009c05b00b2005c00d805d00be26ac39e8af319ba274428480130c46448c19b833111da03d41db8818802724e400d805f0766279c95189c08013002407e80030e7a1c84173882f001a11844b2400d80b60164023804903320ff2004c9fb0e62018c001c035001a000c417873713f5000e01a800d0156004c001802523ba21e43fa801900ba0024188831702361cdc1b0940b08ba24740e689d88237012c0248929051e0c2c6058982815725a439b89608013000c01291dd10f2202436280090d461b92004c00301fa153c02d805d02360cbc2d2800301fa00948ee887f0e9e153c2a3804706d6068c00480ab2ccd068e026804b0092062c7158119113239ea004c02506d60b6429c80fd0a8e153c0018035001a068c2d885af0236169415091dd10fe1d3c43d87dd0c620134025803d008e01243ab87590f3a1f8c3b78773058a16e422881731c565c241c88daf04ea0b1c6a5822502aa0022228c47508a2114c205846e88eb012c023858f1bdd0b16025804700920b142c78e89089236e2162c04d00923ae208dc04d0096011c02482c5089e046c2c78e9a8347221c39b88848027003401a80fd000600948ee887910121b142a7805b009a011c02e801312d223e4198831d2dfa1404162811b809a012c0238049089e05cc2c78dfe8027163400c805d0e6e23b418e856902362702006c03501fa000c01291dd10f2202443d881b10521b142a384750b5600340d1801305765bf44694013809a0124b7e88d700261ba4993888a834716ac8ee8879101221ec414804b009225a447c94610d4a55dc4c1943f12520c4418586db0d324432006c5ab23ba21ec41495f126be21dc2b1803d0542166444389690d4642c41e1943f130614944cf95d12c1e04fc09e81a30019166632180590096011c02e940b086e09fc291c5f104c911d64b289fb08ea502c22e88bb28da271223ac6430b1a006402e81e308ea271408dc61d023511d602680491882580c4bf88bb0dd24c9a19bc4370032017408dc6b3066d00d607e8003004a477443b854f006a046c4a78525256211d208dc003004a477443b91b11fa600d4001802523ba21dc8d8811b12ca24b499681ef1135046e25780fd004a1c3429b4035804a03f40018035227a477201ad1dd10ee46c42a78035023611d429281ef113e4cb47e9892e88eb046c8ee8877236207bc453835708ea07241488917131d11d602d80470092017419888db06920c743c1411b933614944bf4035878a00d44cd81490c5d00d61e291dd10f21fd41e74003800600d40128737009a012c4ae8649272a16944b28969120e1a7c9c193d52ae900d6001895d15e625bc08d8965002e005400c801b13ca1af4026804b1d9221e4404803512d2188c89188d32dfa16942d9962b0b42255c483868722b20d144f840359d9221ec40d801900ba25a44968605006a16942d9895708ba212201ac04b008e00d413590e882372bcc8d1400381fa000c291971113ae278c584887b10ee48548d8859f0b32176439c89dd0d3e4bcc458811b11d24d1c1ae89bd0c123f4c23a893482372c2443c88090d7a046c85245d98032017439b89d10b6626f430e86b308ba0cde8ae83368b332c2443c880910f6206c35e96fd11d216644ee8737224610dc4e889350bfe58722cccb0910f2202435e85988b3f2c2443c88090d7a017402f85a50bb21cdc4ee8599823639ba291c04d00962bcc291859f0b4a166439b86490c6e171c2d186930bb61aec012869f0c6a2c24439887910ee0c7418b91b11222233491a8609068a330a2edca091252272431a83171c2516662cf8af300ba017c2cc87388b3f013402595628a472bcc026804b1402148c4fd8737105e176cb1585a10b3e248434385f1264e10dc45d864fab2a078a2edc05d00be1666af685da8a472bcc37987390c9218dc490850f01fe25fa001c0fd0a8e013402580030e6e1cd42918649272a18dc2d285c70a1e168c35d80250c6a166443c88770fea20248d8864f13f64c244e2464f8c9e0c5caba867d1ae5193e6ca89088a47193c4f189d702362772280c05b009a011c024805d05420c741988e9d1d3611246de411b8d7a) (ReplayFast.packedGroup 6 0x4c1402c94050baa3364132418dabb2215a001c18d0005002e1ad93b08007000c005404f8006013a130c0030ce509160018c968443000c75741f980062a320f9c00317d507760018cf0838f000c1aa41bb800626020d1c003116906760018c088333000c14d418d8006071a0a5c003175504b600191d28247000c5b8411b800604b208bc003112504460018b268213000c5774101800611c207ec003155103960018a94815b000c54040ab800629fa04dc00308bd01d600189f680c7000c4f5405f8006276a02ec00313a9016e001818c80b3000c07240538006271a026c0030295012e00189c28053000c0144049800601d2023d6a11eb900f61a596d30301006e1868df080330444804400fa4f2118c3fe400d8c7217ca004c5fb0a79000e004800d0006011c024800f1139005e31a96ee801f011c02485570a961712004c00d00b6000ca1a8047009217140048019001a016c001943527220024386805b002e003c07a816502c65b1c18a4019801a0024386804700922224705400f801e000a009c7f910f1003eac19123086e197c242400d801a000c02d80592a3a0524006800f0006011c024854b17cd003e9c88008801b011c0248dc10006016c02c81990aae420a004c00d004a004c004400d8026003400740158292341a006c00d0006154c2a68701130e01340248015136a419a00ac00d000615342a9907e801f011c0248be6801300240018a01134e26dc22a945f290625ba006c0470006016c024943517cd0026001805900be120c462847c8007004c03180030012004c0298015001a00f44a6801b009a011c4b78bc7001e116c292905d0032261a01ec003002600240068053007a005200dc94d15ca269a00ac015001a011c714804d009603f4ab689450c0a006c13590e904c227744b483650e22116c43d905d10360674b0e401b8c5a01344b4910b1072426c86c91dd1252423c4ee4015801a016400a801b00ba017c13f809b015a3f84138857111824a741da8a4080a7000c0048013001a016400d805d00be014c080827f1fc209c405596b11181040600180090026003402980fd008e38a4ab6932d133e25a40078b4102f2455a07ec0ad2ada2822029c0030012004c00686f300a625bc056932d097502b602c805d04fe23241388fe08157016402e843d1d320264122405380060024009800d007b1aa43168603216d006605684b30a9241ba006c00d13de013400c804700ba38a4ac1956d253a23b445b81cb138206d47c28f8908922582006c017002a006400d800d007a2792006c96113e620bc35e805312fa003c0238e29009a0dac07f800d06de2472029c04d008e2f1c29291f1132d00f644480ac80270dcc02985eb0d2900260048012801f011c714804d00925c0c75e400da076112481c40098006017402f8009001a003c579803d12d2320c94e85d6807b0024006800f0006011c0268bc70e46434a007ca09001e25ba006c009001a25bc5008003008e0d9402580ad031218ec6928265119209ac0f7834b231d0036001800d1232017402f8af31c3202ac4a7896500b601340238049007a241c36a84f523ce141c4a9810925e102ae02d804d008e2f1c29391e70159003602e800300be2bcc70c805b001a516c8f380ab015b011c026883f1c52012467a817308923af2055c96512a25c644a9400d800602ac0068965007a4df4483403d80b6012402e82d9062e03fc1978ea4801b000c055803d03ba1694579800d1282275a006caf30b4a00349be88cb121900360238e2900b6013402e82d9065e0032055c0471c52016c026805d12fe253c9be832f1212003618b800c807b017402f8af31c32011c714804d0096005400d8049084200f44bf894f06be25c44bd869f08164a34432919d0a221eb40bc8d50807b2bcc0268049007a24b449a83c51d7a03fc9be8904807b005400d842115e60134024803d12a2264c1e28ebd01fe4df4486403d8c724a1c94286a718d2271201ac6a90b210026001800900630d6c384400f8006185c382929d008e38a4026800f08924192007c0310036017c1db9239209e003c7c44031808e38a402d804d00ba017c32486370a1e0cb4282800d015a41ba007c04d20ba011c714804b00ba017c2eb9079033a003a004c003008e38a41b2804b0092017402f8009232221ec43c88771052202405580fd020200c44e4803508923b147d182df125219242eb812313b900d6026804b0092335442089290c922772018c6bd2362485400180471c520d94026804b0092017402f8035006216942eb8e6f0c9218dc28780ad08920fb47cf8cd503e6220401e40ad809a012c024905d1d8a3e8c259914280630134025804907ca4e5401889bd03f200f47628fa305be0dbc48a403d808e38a4026804b007a012405684491d7a3e7c66a81171ab900d634f88290dde000c0238e29009a012c02e805f0b1a175c091811b033a417422380351cce0134025801900ba09640e681812c5e0884309419d8892163c7d1411b82364f6a091c5a91082046e2249078820304044fd40fd86ca464443f874f10ee46c443c88090c6a011c714805b009a017400680fd0236275c324832e8237011c7148365009a012c024805d00be16342eb86751aa209ac3d540fd808e38a41b2804d0096012435e80fd0d3e21cc2d28675272a09ac1c8811b02e6)) (q (ReplayFast.packedGroup 6 0x15bc9d5863b06de106c0a08af1005100ee01d807b09160474206803306ae035c8a783ab1006067c89d92d91172186c64d40d7807600cc08e848b00f6035c14b891b027647b40cf8c0481af01ec357811d09160eac075803b034a129425583570066182c20686f102d216cc36e80d70366485496c90e30c360aac3768c9a82d300ec0198c0500f61abc08e80eb007606944ac821d13fe05a20d9c6af0aca21b43ae917105062dea0d2c35700660eac305840d0916169435785650de21fac3f287e9242a44ec96c919d10d6438c9d385f10c3647b40d780890276091c48d919505021a4c14b875b04a216740d285a70d9a2dd20d2cfd31929067e1d586af1006200440292150fd221bc87184ab056645c208ec03b01d601ec08e85750d5e00cc5e892832ce9047601d80eb00f61abc0cf87e910d60474019941317a10476304811c833f1abc0198bd10c12067c2be87c710d6504a0cfc03317a2182424586af095612942b282b305561bdc43587d30dba2f3a08ec03317a102ce0da9454807700ec0598bd106b62f3c87895da8167292c03d8347036a03ac2d286af217221ac3d293fd164a503c4d0403b81d601ec01d811d127e02ca08ec56523da233c3f988010fd2047449b40b3807601ec07588c3118e05a454f835b0ae604eca1281d11ef60eac245860b081a1abc2b280b3085a1f543f48937094a047615587d30dba2a72059c13b1186231c0b48a9f06b60eac305840d011202cc21487d50fd2586c49b40b380f206cc35783ef0166022c3b18757023a597c3f241698756182c20686af06921bdc1e9886d10d6485489d87e921c610b4aa5811d036601e41f780b3241d00ee03d86af007606d41fa8347119e1f6440f8821027602243f687a9126e4ff4074816927562dea0b4c35b02d103ae4f080eb0c0201ec357819f102e21948cb8a4b00661bd45e8419f93c2122c075807b0aca1bc45e788eb033e2c945e8895f2d0a292a0cfc033103a292a075c0eb13c201ec357819f17a218240d28349179e1bdc18e886b1852202434096fc834b01ec5e88609034a128c2bc41a5895a2f3a0cfcbcb0c2e0eca075c9e101d6517c5e740eb93c22ed44a3894b091601ec35780eb17a21824a4293092da615e488e92b110d606cc1d4880d0fd214f425380b701da2092075c9471296122c3578033149618340da9197049e205c40f882107520e9c8ce874d0fda1e6c8a7850d094e17b420a80ed01d614fc29e80b708d620943f187e10e861d8414281a52a0e07c4119407b958a067c03d411d89160eac49b811d0949067e30583ab081a23ec47f856510c627848da94551006200440285a503f60fc489d87e910de10a49d3893708aa02cc08e87530f0a067c44186450c522c340db83e5a6122c4a0dbc0250c2e19b20cfc19f0bc606da03dcac515ee01ec56a43c3903a315a1dfc73107810aee316840d057614ea0c8c36503210ee639993c0876f0d6c0e39694876b051419f43638e6202ea063c0c72bde15821acc4af09d2064c7b190951d050d5693992788617064c85292dd0a850b6e5d790a685af267468342c3a24e0b0a12bc6a30d921bbc2f282db12c5093e3569645094900cea05803284330bd44ec4033843200ca121caf903c500ce027909306c618941aa911f217a45f41ac824f076e153c2a380331ae205ac3b391031cd21ba2019c3550c4a447c1b1915d049e0edc2a3854f22fa0d9485e868706b25a6c194830b076a013c8498155006609ac3b3825704a2090c73485a31c720b5c1df8d8285af18143008d612be900ce1aa940521260d640aa83b5061618941b1915d049e0edc88f85470a96153cb4d8329009e190c38b82d7077243a42e883bf00663d8468d84a31e910efe71c8329176e4afc73995f4876f0d648be8363217a5a6c194804f059a424c18586430c4a435473485f30ece097c6b8923b012a43d42ad87c1070710bcaf283831b85093e8be836506c60d64b4d832906160ed402782cd21260a240878537255621ec40d824f02a2501465b832904d6442c6b795e4849f424c29b804f076a0a241b1915d0c4a093c1dc830b0c5a45f41b2969b1cda444c43d881b0c0a0d8c6b8826b1b4a19321dac30b0c8626bc31283b3804a447a1afd14f29aa189a1aac30b0c8626ba185d09306c60c2c1aa835f217a4574ab680252d36038c34e940b105e4e0c43c87af0fea2024aba85a507660d8c1af90bd06160d54b4d80e32ada00949c188770ac61a34001834102764cfc28843b386d20fec41786bd15ce310c9db92250ad230340ea93f118950eb695f8c4a858b0b140b4435f861603ea1aac3632c9a03ea121c3630c4a45740b5809905ca090a19bcdf72869006600c8f2a86170c2ca05836304ee18ec95e940d019e5014132915d05ad0cbe5aa90f118b5004e35e801327450cb636d8778862b1384607430b8616448c027430ba1260c2a186d33505e64032185c363061a20bc1858539043a2e8c05d81932396436cb308c43063a0eac4e589e70b4a312c9d2950920020bcc7a5430d8a7226ba185c82f0a1614e4185813b061a4e7a185c5390616142c186c0bb0e790c2e185853928be0d8c89a90db10660dcc745430b8a721c3439e883308fe4e7a16fc6fb21a10b160ca80f48577103423184f88537568402e42498c760a4400291e30c36328413b80cf0492) (q (ReplayFast.packedGroup 6 0x60418e8271068e0dac1c541bf837e2d9a0fcc2bd16c907b65b281ed0d7a2d2c0fc91f116cd07e639b803083db04b48498b66837f180c096819d96962554596412d82262d5cb378117165a2cf40c086a90c6a0a1a089cb2d02262d2c8af913918ee2c6c12c957316c5044e59685390e1a052435484432d8e2c6a06cc34302b20cea064c0c903d900be089802e8193017c667829100de19d400280c905a232c40ce40c98262559409885050bee157a02fc1ed0522001402f85f72105017e02f84ff03d9017e9598145052207b4002806f0abe17dc06492b301b204b401381bf00be126a0dfc1ed05220014037855f0bee4acc87d8411013614da096c29121f600142fb80d9005204b420e8059082214da096c29100de0cc400285f709a604c43d68af51b1e01241fb812d1c6608dc3488537237e0bb430d81be83db01bc0dd41cd84aa43ea064c2912d2a0a441a090fb00de03240ddc56118d603ea064c29105a2032400282550bee57cc25f40c985220b4419880c9033b478ca8b40c985220b4403785611ad257cc12a84be80df073406496ad00de06740fc842d0ab9032614880c908ee0774099834081930324a1a90df03750736b56806f039a152c39d90930a6107360e6865f0cd601bc0f6892505f20e0c101d24f0d6d07b60f6847908ee0c8c3358655052200141a0955504061e8c1324203839a07b4239847908ee06743358655058e080c80a8ca1139d080e7ee898d070e3d920f6d6ad0e760014a8c8c192d5a2d2439d41cd8cbe5ab4002855705a906fe0e68ca680df0a44b4a806e822b0a4400282cf0f4610ba037c06f052209241a0406f80de0a4415381bf040604541678ca71f3a0854a194115854e06fc1018291068201bcaaa863b05220d0400281ed195a09941988149022906fe148834100de0014196869b043204540df83f2822b039408a4219865a0a441a090fb043210be0d683f3828a0172101c65705220d0431d85f32aaa148c10183f3194d0a9e32f866b0caa0a4403782a7085e03941018264885f197c00282d58e161cea099c14f0e560834168406f85220d0416a806f23c6329c1f980f30c760b44099955504ca195c13b843302d50fce8f18291068243ec12881a721ba177c12481cc85ab01a40388291000a1954335865f037604bc19182d506821a5c0518265034e437402e9360837703cc492419d852206ec168813705aa08340ce41bb826206741488203026206ec31d82652aaa0d02101c20704060b3a0ddc1bb066308444dc432386460c9402440418662475cb0c402f808200bc86342b39ca20acc7bf43c7878e0fca216c9490a6d038607e801f15e207942fc910f01c2146a20dc6bd09165abc93b441590d621e4851440b8cd611b21fed2bf15cd0fee18e8ad487df18fc8b943e59a4e3dcc1598fec87a7362c39f42afa0663974157901287670d2439c90348487090c75643a9898e320485743a781ba210c0b543a3825e5392096ce9902590d361ad8abf21b62af42d981fb00662834b4d83c115422b1431695c0807700ec5de42ed829214dc90d872524aa104216ec43302c50b6ea728aba850b0cd4683413d8c7204f2137c4e905b5098e34f887910ee20248d8930f18bd093e15e95a2842f5134b54867483a3074410b4237892e0e8a119c6c9124d08c61b593ca841f1a9465441ff8c0632fa0fdc6a3195506de16682dc8223044402740b586e602d20d9c12f193d021637885e48087010c04241a39916004462e4075834601d42ac41b18dc234e20d2c20f0b065534a04419f85fe05c40bb8dce827f25dc0f7413dad2a18640e340ed840207d417640eb831e076206acd811aea05cc6c6409386925bf48c290aa811b322494e8c9c8023023401d801101d6142c076813d004a15cc239861908763a6404986b91ba638b4109814b027e0354ab4819502b6540cafa91e30411035630c8dfd01aa098209fc4730c32057c0e3856101cf17dc29b4093882e186404984730e6e512489a81b71ba61a2c346815f02c20564109944f0ac237f4a6181f326de04ac0738028827b03ac01d808d01da025c880832a81db00ec00880eb0ae60094481408d807603ac2b9801100665b7c5c04011891615cc3c0803b084606940d9819f15aa25b44b58c05027e04f4304804f14b60d3485c81b512be0044436886b10ca0ea41d387990f4a467428685ed046e4914118808d03fe1d8c3ab874301da06c20cfc1b301d600ec0cf914e836703ec019850b0a6606cc3e885732a4a4cd40e9907b1f1e517c0da81e28367296c11c8a9c834b03ac01d81a50a1614ccb4d82092cc906969b2819f90021e94402886f0ae61e041f281a5246a013c0cf93fd00f62dea0d2c04f06923782056c0ad0655067e7558b12823b009439e40eb81d600ec311835b1de200945af40eb8076013c08e80eb034a04ec0d98a99033e296a0d9c13b0c120d3485c826f10da17b42078799248a09c45ff41a5823a182407585730f024eac1a486f710d61e940d281b503664ff459b41b381d62e2c08e41a58c120d244a18a5a833f5744402886f282905a69d591e302760d14137411d81d600ec64d8c05023a013c54f93ab027632e4ae88c9510064854662411d891615943788c9d04c62dea075cb0d0c0215cc3c08ad501d65a6c51d40eb8916521458940d79fb249b47c5407b8656) (ReplayFast.packedGroup 6 0x3360668ae315da0d344338ae6819b03340c08347206903360668135063a1af4457943b14e103360669034836f18ec651418b80560d6c8e64135878629da030c03300c229ca03ac55f0ab2374c716813500e904862668ffe806300ac018834c822b00acac140eb967e0eecaab821680734a74015c02506b600cc39b915901d606042b2803900565464345882f224607ec0f186ef23c64ca45198a7329de1b2414192e681d700e40158737105e448c0f191590c5a09c4aca83470e2a21ec90a87991036209c22a80eb2d362d92075c1b5216a58f4117406183c620bcaca8055ad362d4201cc055007200ac39b882f0c5a424c5d2871510ee158c5c395d10276478c5ec864f1641015639b802b105e00e41b59093154a0154b89883880ab5be45f04039805600cc523836b0e6e00e4417404d8662329a01ccaa5212629ca015c03300561cdc1ad803922b2060435e91e314620da40268a1b00aa1694b7e88532136018202ac3690d7a015443c8061a22618d452a405585060da418b93d7151e1a8435e86ef0f5e2024030895b140a4d9c258956a809b478c518836922b2060418b93d7151e18fc35088b30d7a10dc5ec8291022a17fc09d8a63270603fca97949510f2244c090818f09d61ebc2dd81d8805700cc1ad91590072060402a804d06d62364015404d86d6013202ac35b22b200e40c080052a320daca54942f10f62c7405e402ba95221fc3a78879101221ec414921505b21af435086010b6650bca14821b06425bf42bd826b04e60fb40fb802b2be22862026d42f051622ba01cc35b00725a6c10e873722b20134002843717b254642f88055022a55fc0c586a106ca10dc2ff829122b21af407193a3292a244c1f885a50b76424cabf8365274621e43d780e317b21af40db80ea822b1b5c344828d022906de95f828881d70c5c2c6813b0d7a26540db814503ce303407f952f09da03aa0f3d3f12616079c1e8418ba2b22ee435e9093257e310a02ac0550e6e0134abf8365086e17fc14880392d361af40c5831716d63b54388418b809a55fc1b280390d7a4f5c39b80052a322efc39b90930759015639b804d2afe0d945ec813b000a54648ac803918f62ee438888770ac6424c8f68c42809b1cdc8ac80392d360ca470f804d03160c7402a418b955a2bec580831727ad013639b803922b20c24b4d821d0d7a18fc071818b0d0e1a3437f95fb068217cc09d8409009a0cf4573917909161ffa19ec3170d7a1bbc1a38a5e861315946a0834715f5062e39b969b0072038ca8c8329062e062c02a8abe83170c5c35e909307fa01561a38fec80731cdc184803921260c5c1b4827129de21fc3a783910c5a21ec40d8827016e181c35e8d830b5616f42df834522b221dc2b188790f5e1f744579595043a01545ec91230276062c5ed8aa51705062eb7c95d1173d01560c5834522b20da406688df11c6076402a80ff02da05cc3e2841307962374566430986d609c4b4d942f2bda018a17fc31d1c210bb69cd82d585f2058a152c2a522350b468fb8712819b0d148ac80cd068e2b8c0f185b315cd03365388e7714e501e603c80cc85871b2c65941c3838654e43469420854f174c3ed91d706e6479c69842a39e661f6c7884293874e0a8a143c369062e3a9a140c0dd0f821572103cb4117bd070614995a103820b3c1038ca684cb0c441a2838506f109661a9814f03d909263208266833f0bfc0cf8ee502de37ea11ec3791f5e0dec1c08fac846f377477295d51e3d087e77481f99c0a05bc79541ed85221e520dfd36727ee44c20dec005043d0676a2f86a30d7a0214245896305020c0418882d10fca59020c1d44f24da19ba096cc31047a1ff493c411388c622aa031c18316c6018c5b3819d167a044c5b487311a55044e0c18b6303da2d5c0318b670066060430b843716ca0f74555406383062d8c0318b4b025a2da40f68112825b060c5b1819d167a516c5ab8193291a2d92031c1bf00c5044e0898b5680c704b45ab86f3033a2cf40c18b6326fe21b4432886f0fba426c3a6806316d206f44628b1a80c7124431c86d30a561cbc8db86b90d9e1364031412d833a2cf40c18b6328b604b45b441bda47e2cb20cec19d032606740de8b6709c2447498a8b4b037f0d2c1a481810e3a2aaa0decb65033a060c5b181bf16d21cc427486170a7212bc38284ff037906fe5b2818316c6185c3a5831d086e2aaa0decb65259e2aaa0cecb5716ca060c5b181ed16d21cd40ce833d1695067627286c103062d8c0f68b690c722cb4659914f13662d820c1c1bf16d208dc0c18b670b8206f40ce8b56837b07e459e8183037907e60c18b6716ca1a7c11b81bf16d214a429581f916ad060e0df8b6903061b441248cc716ad09260c980330302093459641bd83260b0c5b3418396c218ac11b81bf16d2190c5b285d10b561afc0c181bd0a4e14a45a58b3d12622cb20decb65037e2da4321873f006606048a5883d1012594cb7e8aaa83072d940de824916ae517c0c981832101092611b81bf16d214a4ac18b3d1f9e2d9a0cec527033908de11b8b57037e00940df872d16d106f65b28aab065206f211bc1bf16d208dc5b3835b234108de84185390c860c220fccb2d24fe2d2a0dfc1f9037e448c58d836b154a424c5a542158e7a40d20fcc1f910fe1d3c43b91b1155650545b3803316ca))))) (q (q (q (ReplayFast.packedGroup 6 0x324c2b386cd0d0a06bc19e86b68143062c417805184360044231848b03b10046008802b01f601440f1802b28be064c94a8ab480a32d2401580fb2d5a01445e78b2500cb517c61c4051805603ec148835b033a2c841b493131509011e849853280370d0419d813b0321004601580fb0d62062c2458011105e064c1268b868023062c007802b06e20d6c0238bc100220efc5e781250035011e1ad818b008e0efc5e74047831618c4407801bad362c82008c18b054200cc1398bba801f086c00d80650372003c023801103161cc402884af005613fc31c82a10c2e00cc2b9818309c246d46af8f8a80a31cc47784011808e0a840088064808f011c028818b2bda3222028c7311de2062c61a8bba808f062c0198047030230d454e404780ca0d1c0238c35084649e440087e900a212bc015873109fe18e430b818b05421bc4019818303f64fd463e93c7091e0aac1ad8f7880a312bc015873109fe18e430b818b054200cc145818303f64fd49e380e906b634dc1588e94808f0194378842324f25a6c0c582a1008e20040c58b7919260a0c247404780660a2c644400f8372086c00d8065008e014405080d7001e321206bc21b003601940509279233a202c0238033084606e401580d71976466206bc0650de249e4400848d1cfe200c06b969b16e9035e1a3827101d5028610d801b0372011c028818b00ca2f3c1208c8880a3062c3598051005637345e7405183160194257882f08c604b2023c21b003601940dc818b054212bc01584e109fe20bc1a6907b20fa1c8481e805101423f64023837d061902868ac818b105e0a84019813523b20a340a3900d1c42119c18d831906fe02847ae815f1b4d0146257802b09fe1384019805103020d1c1ad902c80a31384257802b09fe3564358818b0066035c0c980512d3e28cc005c13b0015035e15081b504e2035a0dcc2170372078a121c01115fd06e610d84e10372090cac1907b0e4255fa007c4e1001d090e257802b09fd06e6257802b09fe086c27084af0372424c0158531130906e610d801b00ca085c0dc818909c24c1c5e7421784860d8400284af0056086c274902306c2001473a8216848712bc015821b003606e427f824309d20194246909305122b1455f83630c725a2430b84e90d8200cc3f48809134624f48f78abd030615dc7c642898436006c274835500c9090e27484af0c86085e849802b09fe41f41b1873c8373086c31181b90d6608842748c252d1106e6891821b003612bc0dc8aff044213a41218afb0e62085a121c4e90d82190c144883d10120aa412186a30dc50aa631e86d10e3d0a26019818104e234043138acc8373448c10d801b00ca123401981b904421b0427486a107ae0f6c477885510a61f9c3e693f3096e0f7c1ca828907921f2c3b585b9278d0a26350928f141d090689180108373448c0f191230436006c0328011095e13a410b87312246188c56781b9160218f41db4217a12600ac27f96b680cb12bc849802b2bda0194891821715c62bb4110824115ce1cc431c852f095109061ed8ac8842f448c1544065abda424c1bc806481d71e6440d92450bd257a2032c0652bda03ac0199093042e31145398ba5105e118c95792990fd6179c40d8826842f00ac39e909306c503ae849802b0e6230f45764065abda12bc019909300560a2410b82410c2e0e640758ae315720c5427f8064848312bc849937d2b06078c57383291ce613a4120901086f30a840094289abda424cac1801315d9088689181e2803757b400d802b0ea9006e00d821b03c613a4363870d095e00ac1ad81fb0912525411081891056424c132d69b154d006e10d86c70e1a12bc849802b09c21224358826505120de448f80090602062422a87e5173a0e9421e8e990a5a13fc00d437985420aa6849801284cb122427082a10d8e00cc84980130d62103404291b5123e494461b8c6d227e002418081810702109421382a90bd2136a11ec379047a09941bf83891f750c56849802b28be0c521a6ccdf105d0cf62c3858b0b9a4052145c6b30c3a0a2a089c77b022628e42308a448613062c54e405b800a576402d926685db190c1e942a588c607660c981d8851b581c6b1870e8517339c917844a84e71b5c673422fa8be5b9210dc02b01f5062e015818b01f5051e0159159028e41aa0ecc74724ed062e150802b0326062c17992e103b23d7210bc2a1212607deaf6801283b300aca2f418b83260c74150802b28be00ac1868f28826b032c01594ad253a4564205870e819b00ac359929d0cb21cf2009c033005603340098135188a0c7435e8c3b10a65a6c84d93831695004e0158a73063a0dac0094135805603341ad80fb022a5a6c0da83470aca07ec377802b065239cc5a88f6f0d920a0c34281d30e0e127499b8fea822b1af4a2f931e819b00ac07d969b065e0dcc01583291ce60d6c019916d019a08f4b4a868d2a32336c15340cd86b600cc8b6802b2a4a5c1ca709535049102360ae87be80570ee401540618256130c1764039817a2912018c35b206900ae03081150062004401c802b0de60234878969b00c500c60158061022a00cc1ad8ef12c9a062c1b280cd0d7a40d495f86bd0066045401c8031068e06041528a44819b078c4179035154a0d1c52340618066424c01c802b2b06062c1ad8ef106ca5934066806118b5) (ReplayFast.packedGroup 6 0xb049f7400980120eca1d4c0090751068e00481a2875b002452943a780121fda1ccc00909810e5600483cc87070024749438180125b9a1bfc0092dbd0df6004953086f7002460b4379801242ba1b8c00924850d8e00489f486c300244fc435f801223ca1adc00911ed0d56004873a869b002439f433d801227a218dc00919150c660048b52862b00245a2430d80122f5a184c00915a50c060048c8685fb002454d42ed80122f3215dc00918010ac60048c2e855b002463842ab80123162154c00918210a9e0048c4e854b002458542a3801231e2146c00916690a2e0048b7a85130024648427980122dda139c009193909be0048bb284cb002461942638012325212bc009185509360048b72849700245fe424780123012121c00917a109060048c9a845f002454f4221801222f210dc00917c5085e0048c5c8403002462a41fb8012323a0fbc00913d907d60048ab083db002458941d980122b720dcc00915d506b60048a1e83230024582418b80122e220c1c0091791052e0048ba6828f0024591413580122b0a096c009178504960048a48823f002453a41158012299a089c00914b103be0048a9081d7002454b40d78012311a068c0090d71033617e824b0686107420f80bb853e00a2059c00907a502861f282ac810b08040fa844e80bf24ec53e4055aaaa54d42b04051813a41945f384490a9a41ca026c3450135011e0048a35009a28dc0288a310c06011c5158055144e59bc5149139144901560048a3500a228c4423804d146e0144b7a8a3080a3013451b80510c6a2892028c009009a28dc0288a2700be28d42c88a2900aa2314511405580a2289c0268055146d017e00486a9146901560048a350d8e44dc7e94051809a28dc0238a2b2cde28a41b58009009a28dcb778a34809b002451a805100aa0d240264055808e28acb88903480a3011c515971106a6282c51983290b25011e02380510da60154514852b22fd01560048a350a724ac440693231465011e0238a2700aa28a4248805f10ee46c40429329144502160048a35261e28ca02fca371682289202ac009146e2cbc51a4047801228dc3638a35008e47c451440478012015451b86c7111a224451a86a909c24bfc02390b3082a14f43fa850302ea1c4c1318a3280ab002451b86b5146901465138a3304de0136b568a0a808f002451a926510fa1d3443b91b110f21fa4354898b26d643245ce8a230bfe11541d284b4807300241764033809a091a018c5c507aa267438d87a6802f01ec31d96c904f61864239843b04f2052c018924b28b65224b8089df1cf2071c06c836504a200e41948017041200ca00bc329202e00248578e73002e35ba019c0330282055402595f5035a17dc2c0944e80730d4c9b6805f02aa07b2019c34102c2057cafa84c31a7900c62399701006200cc2b0815f078100ce31d96c90c3211cc01889df006609e49b8948906e618ec90d87d72bd61a1c456858b298500c64ef863b006100ce31d96c904f2052c9be853680635b2413c8537029500ae0a2891a80271994b00400f801203fc5bd40098012582400740098026003c00480330056291c522818b0e620e64506402b801e00240199093005603ec0188731145a00e4539890f253a060201cc033212600ac0c5945f2d1a284a018c013001200cc849802b14e220bc0898cbc8027004c0c580090066424c10d8a7314ae11843a840138026002401990930056284c50a848b00620a94506403180660024009802b142a424c50982212902283a009c6430026448c01c802b01f6122c15280308073003c0048033212602ec5394031801e002401990930b6d004e00280090066424c89183610e0a11ec2ff821b002648a490b8a728027190c0048033212628f401c835f1471003e01580fb001e004c004803306d619e4402874d229e295c01593228027003c0048033212600ac535811514e5003e0048033001e0c24510400fa12600cc53b802b1506122c8918a4b24ee467440593231539002e36493968013003cb04800f224600240f1834706b640cc01580468013003c8918013005603ec019818b001200c435d86bf0016090c0668b068017003c01580fb0026448c0c5800900621b0ca2f970d1546064c005969e80631a8c2458623005600c442a885d0ac61f9c3a6822f074a143495a9280806300c40158238806300ac61d802b0316448c56a8c6f0062467400593648063517c93840098d46517c24589631ce21af4042882b0602002408f87e510a602dc1179669094e47bc1f380d101de08043b788d10eb1004e015800f2126448cb0480130316517c3518aed00620a1c13240318c6a2b22009d09303ee078a008c63117b9003e0078011005603ec01890930026078c56b805115da1b4c1b190d280a3078c0158114802700cc849802b03160d1c0098ba50d660d6c0288e75105e09c42318193054e3ef465a82a280a3424c0c5834718b6064c3cb805480235a6c00880318056594c61e4011843600442458033006249dc402887d00a2062c059843900c6477415d882f05162db2028c21b006200440f18a7b0056517c12b91b508362aaa018c05104360044849802b006228ec0f1945f06c62c7c567802b28be2c7c487929d159900c600880b30d620d1c24586f10142035c398803081af185c1a3818b006632245bc86b30516)) (q (ReplayFast.packedGroup 6 0x15c0c9800702ce229445080a506d6212c9c789b126fe13cc277874d10e215043a7838d071e07f40d04167800e059c43b819326fe5234432919d2142179c38a8a9c80af0b2c02b41858172059c406854107da069c3bf86a926fe2b94411886b08d61fa43f189590eae00feaac803f0309015e02b80fb032606bca468a56835f001c4118056834f201c43885e080af015c0cec14907810326194823680af015c1dc96ad14e60324535819300ae001c509831d033a0e4c13582e1275607940a28141005215bc51e8b5d149d067600387b923624ee2064c0572e224df202bc0472d5a284c5398057059629aa02ec26721a5015e18980072d21006eb1287ba800f006c165834b009a01740038c7314e647949b68141028a011c18b80a506d225cc52e8a730d3e093c52788770c6a46c44398fd30b4a28f40f3810914de4f5c0c0400780ba0d2c064800700ae296a028c3af007b09649b640078192017400d834906960d1401e82cb14420014148802515ca255452585ff0c062a64841806f075e001c26493712a220144714403d8192017400d8349069600f41658a20807b4da4064805d00360d2c01e82cb153900f6064819d00ba006c026834b068a1a7c8f18291008e0c5c1658537068209640df80ff09be334c01e855a833b017400d834b059629a2064c34b00ba47945f8804680bb06748f280c90036000c026834900ba2a9c6328ac90c6a2f9486c405dabb20d94026801b0d520a44015834523ca07040e4834900062d6c06481a700ba1a2436b81db035e2e920edcfd310ca45dc84d8bdd26aa2d320d7cb7f173e2e8448b9190834f57641b2804d00361aa41a4800316b647940648e6d26c5067659780c9868a478c02b837f009a015c052801b0006032493381c90d5204ec12c83af03fe59620cdd721179d03261a48a3a80af0b2c00d403d80de02ca00dc34506960d24026801b007a03240ce83550336078c55c8ac50d3e1af4856805702762afc48d9195052e0d9459583d683370d141a58349009a006c01e80c9033a0d540cd419d941a28f451f8a47033a292a064c34b009a032401e8ae5014a29cc6528a4e8193013401e83550192066e93380fb03360a4401595d91bae069c12c9296834f001417882f50535066e5ac814f07a5032601e83550692078c34f928d10ca426c0268345019202948f19383154d03261a291e3065203241bb901681930ca41a481e30d3e4a34432909b18a6082480b403d80360d241a2957b2d5a0ca41b9833f027600f40648b39154103261a481e30d3e01349468865233a47b4570834903c61a7c946886f0e9a01348688ac8807b0d24026801b03c639cc1d4930f221247b200dc3dd07b60f74b5683dd009a0d546eb80c9065a121c148834b068a00f4539801b153900f61aa83dd05220014026834b068a375c25780c905b20cb410c8341092612540d781450052066c0e281a7030200f47d58fcb0b7616a40ed87930f8a33dc83284c9210503261a2936d04b203247b383d32c2a0afa1eec04d06920d2c0f1804f06f65c6450943db865e57621ebd12108022af45508609140509f613e920087a733847b343cdae0a028a1e5c15b02be368a1e4d2d711ca2fda140c281097d0b8e85c81e285630f241718539056214bc1e143c982920ac41e0c37301990b8e17382cb05630b8c43b91b105620f021e1c26722fd0ac61a282b123c62d0c1e483c32612307a1e4cc31056212e40f143c3856207241a58a64878346c49bf82b085c730c48ee9383184632e45a141bd81660b8c888855e82cf158c8d885e081eb058c0b381bd01e90ee6165969d26f90dd678b8e8f02ea3f1a165c2672e22434a133c37305965c443498641234a0dd41e083b904cd0f06a9a92a919d90efe7fd8ea502ea3cba1dcc2cb2e221b4c36a91810d265a54954815312cd05fe7fd8e0702fe3a92165c0fb07720efc27082ca877f1a4caff82cb077e0d4c0c986d506520efc1e09011262a0de21e0c6d50da61c6438d8f5f278a054c71e43bfa06a1c6481743b98da613fa1d7c35301910dd636a86932d560ca2165c3750daa1b4c34983732d2a46941a9815306520b2c36986d523020ebc67692a904690ebe36a86d30e325c4459d83671ff10dd636a86d30d265a548d2835306520b2c0a981931e510ad618e901a824746c46334111a6e2048a052c0a515da0d4c10b83750c760ebc5d4811114ee0d2c15a43af842e0ebc53b834b014a2bb41a982b4875f0294576835306ea01bc10b883b086231242d2845686eb0294576936906a6085c62b811d206a0d2c53b81c918920cbc5d48b6f18b50cbe1d78110814b029453b8357042e0d2415ac3b7041f009481a40a5842e0d241dc886b0f4a087415a8b5505060c4c0528c49041e0cba15ad1e306ae32e4628835315da0dd410b8a77068a0ad43d2879086eb085c6248f7718b50ad68f1835315da0d5c10782b4865f085c62b8a770d562d541899650856b085c1a48c5714ee09c462d837518a232e4197420f94ee085c30a8c5b03de21ac404820f056a0cbe150832e856b185435b93ab1b3a3d4c0a2814118a2012c35f95c92dc25bf2107ca77042e316c0f7886b10120c741a486ab054206bca50820f056a2d5434096fd0b4a18ec35b921d249e0dfc33643b9a172085a007c00f04c90ede1aa90348767055c09780da8583) (q (ReplayFast.packedGroup 6 0xe16b648040870755a40204377a75a01021acc44b00810d3eb658040869b5504020434baa9201021a4c90300810cf6b058040865f4dec020432d8d6e0102188d41d00810c16321961485e34a7c02042eb8d1e0102072c0e500810b9eacd804085c7195c02042d7a43a0102167c5c700810b1e2e78040857f173402042b38b960102156c5c900810a963348040853b199c020429b8cc6010213fc661008109ee32f804084ef197402042758cb6010212ec6530081095e3288040849b18ec020424b8c720102124c6370081090630d8040846f186402042318c2a0102116c6430ba5081e13b8040840319ac02041fd88e601020fdc479008107de23b8040839719c402041c58cde01020dac66d008106c633a8040831b003c0da8e84830b07bc17140bb853a02ea0c1c6ab288502ce059805c82e731cc0dc4133800e0d3a097c153026504a61b982488197032c20541118d8e3a0207cd71128a103c600394f4818f031c13f40eb817e0f8a057c61f038a044202ac007076d010602080550d52001c37c886f0e9a064c29f805509e220ba056c6a9000e1be4437874d032614fc279854110e21d3c1c7838d03fa061202ac05501c602bc02080ad22dd0156071805501d602bc0208b2f181903ae07180af00821aa40a4809b022e0d1407586112b222732075c03f0081038e16580fa815f01546168041015e315c354800726962f2c07d8003007e26fc5ff40af9292015461680410d522c3404d8149022e0d14066803f0c221bdc43587af27420dbc071405581f659bc057805518ae01040038da126fd02be02080fb165e02bc056c877236202b2057d66f040d02b6020808b800e4dfa02ad09901f5010602a813b015e0804020824106d62a12020c0550276010415680af04020ee4126936510022024b19882e80ab022c1b98054811701541b28041055a064c19e81f7048219e49d5874d049a4db49c186c9054a21e443f828306261e5c3d7874f05d20bac1a38c6103e203e4075832f030649bc2a083ed08ca16d202ac041055a064c9a09195054a03ac1a3805504821e5c0564055a6820a948ca80eb068e010415680af04020ee4126824b06265a3c8a887b8808302cc07892d301e24df404580f102520a94417831d04820dac9d5836f23c63fec0a98055008204144b3412989be0a94417831d0d4a03c49be882f04821af466040f184960b2c120824d26aa21dc2b18879015e0804ae8813b105e1a8c4048241049a1b0c057820126da5254aba82a5065206c442d40af8292022c0788525015e5b1c0578241011603c412586350a4a0ab41c1823081e34cc404540af811614ac05992a08117022c12680af07720902057c24b04ae18d4363836b222621e43fa80af079e20ba057c08b049a095c1de83c5211e07ea056d3ab0499022e16c80ad01160902056c82f12e6095a045c2cb04ae0e9c41782ad01c603fc1a6835923fa23d203fc6bd0d8e0ac203bce011d3a05cc792405785220b3a025c04b065500f601e815500ad00f6056834502d602b47a18d9f015e0e147fd807f000a0a8401e80f1058e3dfcadb812900da4a9470a807701161d8c3c3822d1f3622a44b34129825e08444278129209101fe03f80ad829e015a03fcf43070a3fec1d18057800e0d1487d80571ff644ac1bc4057868a00f487d949f000e08440c681cb00ae06b4adb80c300fe02b4b74418d86220d14895818c807b08dc1a28859007a3d0a11bc25d1ff5089e12d833e844b001c9dc41b5863608bc0da81ec843318ec9fd824904f6198416441ff92ce53dc1e341e5886a57f20edceff02f63b42058c0b119ad00f601e81bf86de06fa01ec03d065106fe14b8932837b08943c441af9a065554473419b8db2166a06cc0d91292018206ccc03029209cc17396c7089a2f3a030c273000e0184194820901b2304c54e40d983c601845bc8283041209cc3548007257221ac3d287451912036430a86b703c62de41048273000e1aa495c886b0f4a4ff4438874f043a0ca41b3838b04d6089c1bf8dd30866366206cc2732ca220ba030c2730d52001c14b91e319724eac1b780d906ae324c0a9803f0c224ae4436881b033602cc41782710c563f84a9f91d908aa06f42b08061034f259c0d0c2530609066e13993ab0292029409d807b033506060f7803e829b053435b40b9800e40d202bc2b3206900fe003937f00ae0674437874d007e02e40c993af14d2015c0ce942b1496434452d40b9807e015c0ce8a832cde00fc02b819d150602e40c08a830a8a29a4012907d09ca2a720c0c0b900ae067401f8a6914b612240038025206a21ac3fa87e90d5206842b084df09ae2a4c83984a5074a069c525845b22aa2a64a2e8180834f10f40ac9405218a0e7c16b41a194b629a40cb819502ba15243df92c920e638c483283cd089238a205cc03f004a420a01fc8652136015c1b5919122de00fc528966f149900fe1b588710e9e21bc3a688650eee426c43587e90d52001c0c989b11fb646641c6838f09e613bc38980b903fa19fc13a96690f3a00fc2da405780ae069c052836b035e069c3548057014a0dac0b3800722e21bdc2348a3d0bba29c42398a732b561af488981a110f106be432909b2322293a0d3c057165e001c9bf8865233a453c52d41a19012186431d807b283a011a0b3c05702ce2a0c5978a6a82cf) (ReplayFast.packedGroup 6 0x59c85c8865233a01f411b832b038e10241a1807b027614445a8407d812a078c02280fb02ce42e4438874f0c22064c00380b30bde2ccc125960d00fa4eac8f182192942054c63a8f0502ae09ac0f08e36812b011407d81930012059c0f7886f0e9a517c29f404581f602cc0c9809504360a3415d93ab0276011204ac373014e025405491e304720d4c0dc40a9a6d207d2053c27905564eac03d813b05da0b7c8f6409584720c6465c807b054e052c35f845928be0c2a048c347023d02260fe82450691020615982ad0091004e2b080131a0d00c60b1823f04ee030c164808103ca005a00cca2f0292006402e8721019900668b3824b0292024404a80fb011200c414a8b1901f20ca42fa8ee90032132c0fc4031849605240488095293203ec04480a70b8a4f840868df70b5a006401880f8814f052404880fb0112147c9278df0812b1cbc8458ce30a2e0f52048c1490a3a147c87e8499083e049ca888d56811f0ccc047408982920222047c0d10ba902264c484fe80df058c11f95fc80b317d405f805880cf019c2ab835480cf076c824402ba75600aa02dc27b0405016692783dc80ab0cc4193403384d636441c38e0880570374b7693188053381c7fd817f02fa05dc77580dd1e5d0026004926706ae00a4059957b048209640e0805b075d00a6004835721f6499c166802b00aa1fec0148151280a00e45f3402986ae002487d82cd00aa1fec150821d005600e481a81330f661d943d8876d0052499c02c82550066478c12c4059a06a06cc7f080b11afa16e46c0405580120a8410e8357005600e481a81330f661d940149267052243ec1668925029e05548f1890b0066095433d40338152023c06a402b8012499c1ab802b124a0554102402b86ae002403781c924ce478c10382eb019e10940e093d900b253f434494050b2e0102014c00924ce0a440e4835721f60b34b42890b04b200a406780330072108c160802b2d524a440dd402b94823d9caaa80a6805300249338145059a0d5cb4281c10052096487d82911216108c38e81c9012a05545ac8067041a4f64a8b83bb00aa01bc1758425254a39a41d094fd14da00aa02ac0390f7d00ae29b8dc0801b090410183fc80130d5c004827d048200ac02a924b00190156004802b040e04a2015c11700560d5c02a8089012244ac1b28007165e4dfc432909b23222f82048c02b022e01540448357000e0ca407c8fec8113078c1559685087209e202ac009022e00ac02786bd00aa05c40a5848b01120a5c0bc4089809e052c09a831d028e0a0c1b496b3025a0924209835704fa013c10380cf05ce02443a5808903d105c602a802b0d7a0dac636800906ae478c07c80cf0122081c17382eb022e09f4027874b05520226925842100820e741e9405580561af4004835700aa1a8c7e9886b101221b489d860f05d6033c8f18409011203e437285a5084a1154215405580561af408b804f06ae478c8f88ab909722c5a015c02b06ae478c108827280570d5c0158007041d00ae1ab805480130d5c05981a700125a14015827904a61b2402782ed022e0e2c155402b84a6069c35280f9287e03e41878253034e013c01583930872051a015c5b30b4a045c166831901ae0a0c1b68621295205c443c897300561ebc15482e90dae07542d081c307a10e4e35e838b8c5a44fa187c253034e1a9402780f90d7a045c1b588d50b5604b495f82a684a702cc139835723c602cc108d0f10515069e108804f026a078c08b81a684230d5c0efc0390171069e05981ed0d7a18b489f81b882f34e4c48d83650276378c0c541718d1a1a4c2c2403386ba00ca063c21d04e202cc7f0822d02e20dbc14b93ab028205240a9817904220f34187896703fe539ca94810b018e12820bcc22d034e0ec418381df04a60f0418781ff0ac214ca0b8c179068a03e410e82711fc208b496880b306d60d9c145818510e21d3c1c9817502e23a9490f8eea82f308741388fe1045a4b44059834501f23fec1c58255066a1eec3dc87b71c0e3bac3d791b1213605e40c292ab03da0a2c5658272885f45348c9431384060dda091c147062604d207cc0f91ade0de400386a910a239ca07ccd6f098e0de400381230166099c21780f914c2064c9bf8b5d10de1d34178853f09e22c82091c20902461af418e84350c6a35ba21ac36b098e0de400386a9182a5614023860f009e2a82091c1e304120de41b58d6f2322048c43b4431822e00fa217c0b304950106a3580408167190c059414d829a010210cc2190081012e0258040884f110402043af875e010213ec27d008101460288040802f005c020407b80f60102212c431008101d603a804080df01bc020400d801a010210ac6430429080e1018040827b04f402040098c86002220dd59f00811056b808040818f190c063411d8c860472209cca100811046b1f8040881734ec020426184c201020dbc1b7008110068dd8040848b09140204205840a01021fecd2500810fde73e804087e7190c6e343e7aa5a01021f2ce2d00810f8e71f804087bf385c02043dd9ba601021edd1f3008107ce0f9804087af36d402043d39aee01021e6c6432b850f0632195ee8773111402043b7a8660102195c32b00810b86170804080fb01f402043a9991a01021d3caf500810e8ea588040819f033c020439f93be01021c0c3810081)))) (q (q (ReplayFast.packedGroup 6 0x1aa405982cb0032001c37c886b101203ec03e9633174a0d9c0564001806e1c341aa8c3f00120004003804310ca426c03c40438d52010a01bc001006e44f48ee806b197201e615e856a80d700240008a43027e2f0201bc009006e00040188a3d027e2e92021d2b9007d00de1b5884b000300dc0a39383006e051c000826f10f22024b1982ec806f0dac000826f0326478c1b7918327550006004800103d20dac0358135024a0d1c01b86c705a20c741764037806e010c0a3836b000207a41358cb905c204b40ea8515031500de0218147006e0dac1768009063a049405e8347117d000603580010086051c8f18357024a00e4063406b80864b4c0a340018086051c0008037a5a604d2000d66f02960bb41b593a310fe1d3c43e877d10ee158c43c880910f620a435e806b095e010c0a3831d0d4a5bf462683f1001204941a39709064200dc0c7826b04da32e41d493ab05c204b404e813b2ba207540c380010b29010e035804303d259bc0a58369292221dc2b1818b279a010c0f4966f02960da4a48887710f220243d786c9026a0a0c91281d505da0024abb81250b4a565419e960f0259010e1b4806b292221e43d793a1026a062c02189490295010e207804280d718d40c5404390f221dc3d785632742525cb6b8134805b001c0488172804f001c0f68347045d005602e91e3065203e4021801506f60d544cc4015a3c60054a028292802b010c9f581452a3601e419d825b00864fac12a809f005a3924013825f009a01ac11880150be6072c0699405082a26ea035c06b03a5027e8f18329008600e433d402d80f20cec8f1832901f2010c9f5825504b605040a2804b27f6029ca8d809f035e151c01683871f7d00b65c28f071e1e34bc6c38f251e4e07c401682291c99029e1948cb680f3478c19480f900864fac19c807923c60ca402193eb028a501404f823d04fe02fa04fd51b0bfa158203cc039077d010e8f1832901f201e4a9a8341044e0cfc14f9319284a0954021809f04aa056c9fd8d8504563dd47528e4b1f3206f47f0409f86820a7c1624043853e00e42a785550aae012c9fd8fb51dd240248078ea31f2e365c114811907da010a03cd1e301f20ca402e8355202d017603c94e12a6a01e405982cb29c20bcc0a081450032478c1e1805d2d2a04a406e829d016a079c297408d800e011c1a381f480f302cc133824b06e61ca48f1813d065203e410c829300e73ca47fb81751d4100be2af94f70ac1008616c807c802b08c4189400d805e008c292806d001a15146c48d8f002a008403c809a804304ac2829533080a0f9200ac0230a8a149402c92a501461484126832d019a0084348823104aa096ca8285a307ad00360368023005e14942b080152aaa00340394015805e01b42b08015011a0ea414d814c811b008c29282f9005e01b42b09181133a148400482dc802b00bc00a4079850a07fa037c1d9078a0642018c0230a4a001c018807f06d61c4c43b91b1276a10c2017c0310046149403f836b0e2621dc8d8808b004600c4292807f06d61c4c43c87f50f5e21ec3ee92150a8e153c2a5897500de008c1b5871310f220243fa87e90dde149401783151292002418b832903b204546998283068e519a017c973005e18d4146406f86d601fc17682b105760d8413c8363091218d407f82b913a64e8404f84e709c60a240f1800500de03b42e1406f85da0a641808377059e0d641289044805f0dac272893d25ae36544348bf71eba41ac62683eb063e02dc0174031806201bc1d1806f0062008c2a5842480df252403740739ece36fc77e816d27f60b54767406f8292014c1a282cb00e600c4011852501b201bc290806d27ba1a2c24c807927f6058c07482f90766036c038806925f6028c1d3801f12ea0f7c0e78a3b041217fc0c686f7199a21ac141880917ee2d1a03cc14900da01e40128d0680f305240378521019a008c292836f133901be0a480310046149420f806f076e0f9402c95fd0a9a0b54683406f883e17d40a480cd00a6008c29282cb0a96153c1f1806f1d8e02fc17c8d3d06de0822039c03f045d00c6039802500da01e40118277017e07fc12e84050a8a14942828131036e1464018407980461494039950f004a01b44804073804a01b401185250ac20a9413a8fe11ece0e24631901709964f845f3406d8292008c2a7854900da029c039406d804615242a7806d00e7023404d406d804602c41ff80790a9a153c04d807300da05740af8dd1230e0d74310823b299602fc72f90731dfa36b471490171f221da4a6940c1aaae0912053d2fb202a148203cc079004615342a78197032a09341224079814e056c0118525029202c42a4854d0a9e14e40ae9035148207a403c84e5000e0bb203cd0531df236a403c906e814f052405380b185ca53c429040a7804615242a787be8047029c07e801f2a22008cb378149024e355a054ccf9196206c2053d66f01fa007c05380a90162028c03680c10a0a156a058c0a709a902a607e801f00d2028c26a40a781fa007c011810b00d2028cb00855d0ab6029c08783031ea602c407e8023021e029c00f810b00d2028cb00855d05f2156c18180df02d602a41f98200815302a42ae40b1819602a601c8040814f03f401180e1021d02561b58367051501f61658045833a0dcc9b48009012a078c02280b30496) (q (ReplayFast.packedGroup 6 0x472203cc0f92cc901b6036803900f202dc153836b018502de969806d00f20aac351803906324db418b8141028a25cc15480b71c76079a061c00f00da01e415586a300720014388887910124b4c18c936d062e348c0a081450ad2169406b824d074e042411895c90be502de01c863504350256207848080f301b41118078810f223c2a78d5680f359f4031406d814e2cbc052806d25a62d44004803f0d5208cc5f0406d801200fc09f80a480d71afc04a40658d3e0f84855406380724e8c8c882ba802318d4008405d90ca426c8bc4039807201b403c80a721e2011e0078050807325d4036800f0072003c0238423016e08c402e824d065a32e49d5836f010e019409d86bf23da200c03195c92bd620a43198e630b11011e007804700d61b6c05b82310846046c00494a127560b5c95482e0816f4b4c05b40a9801e0a3c27e84fb06460124054816102b60cc433d409d801e0d3a023c00f008e03ec2578025013a02ce03e834a813b12bc059806d0d82017400091b5013a018c00782c3135a01941de8249059e066a023c539008d02f60f983da81735724203401980320fea033c01900cd018600c8060814b006405240b78032068a05ac019147502ce00c83948163006408840ad80320e02053c01906fd027e00c8370813b006418d40958032309a048c01915bd023e00c8bf880fb006429b407980320a2a036c01904e501ae00c826480cb006413140638032091a02ec019042d016600c8ad480af0064610405580322fca029c2f500810116aab81b48063011c4a48019008e011429a849106aa003c07d803100a65b1c004805500b2341c26184d118d600dc6fb8433020e03d202ac01900a654ec02340538292011a018c047029200640238355001e5b1c19b805302be54ec018841d140e0f92023c0190a66011600c83552105010e6e081531aad00ee004803e804345c488492768033002401082cb008a038c021800f0032011c15583172c66217c3a7803b2d1d011e07182cb00ca011c3de96ad01c603e402a968e808f010c402914f0575010e16580fb2d5a011c02181e280ab0d1402e404780fa0b2ca2f869f2d4a0892021c7df00f900c621e8030807b1a8c03f8cc1001e03e418b800506320c54944886300c620041188c24807301ec000403781f2306a018ca410001009e047816480170dac18c837d001606e2007c009001e009c0188037008e0bf401e81ad129200e408f403d862e53bc43c88090f5e0dac3d08a050d4a55dc01e81148073009c01882fd001e00dc02394ef10f21fd401c8bad022900e60188037008e009c17e8317001e53bc43c88090f5e00e40d68a050d4a55dc01ec1d52cc616949f880ee8073009c018800f006e011ca7788770ac64db409d95d1022500de9698031004e003c1b581ad05fa0c743528cb911aa16ac0774031808600dc1388027001e0dac31680391fc200c4116834523c6464c84a8f9d10fe1d3c01e8055002a0de411a4055806e00e4018834523c64254148809b001e1c3401b82711fc2073402a8537097d00de1388037068e010c26f8345004e00e47f091e3045a0c1402b80050522332c0e685f700aa12fa02bc00f06d618b40f183790aa1010e01b834504e2009c007836b0c5a1c348c9842f10f621fc2d2881b0e9e209c22a80391fc2478c182803d0ac2026c29985ad028500f60c483270722082c02b8378806f00e4018cc070061009e003803f007200c41a980b8801f02cc007802706a6077a007c027023a00f40078455006e1584002855f052225240734037807a003c013811d00863f8401b82710c8e0004036822f014a07241d64043807a009c021800100da0d4c14880a500aa499c0e4813b0e561f2418d4043807a009c1a982910006015201ec2a3001e11841234037823a3f84138917b045d003e00782a3004e25249b680a502764e1c8cc400f801e00dc04a8027023a0d4c148800326da40d41178141007a09c44858fe1045a07341988055020233d2007c00f2cde029401380010c0a10349b6813b23da200c89d881b08520eac18d81c9045e5be4123400f801e00de9698026801f00dc0008027023a003c02192db278a425429b855c808710b4768403784ca009c1a982911292029443188010fd220241e48272804f00240138007007e00e4018402781660474004822f004e00c60639034803752d40eb4001806200041218037008a0b64035812300860d9c137819305da006c1c6406b800200c41218043006e011416c826f03260d4c148834104b23cd2021c0310002090c01dc0b3068a5ab41b9842700b900de01880010596090a018c001006e00ec0a4803127562c92018c03b029201ac0668365000200dc08b8a4b00862b140c1803080d700dc0008043158a00ec0a48bb527562c9408b89a50dbe292a021c949007700040038043007601e40008025006e001c0009035018e264201dc03700022ea40218bcf0122001c01b80010012292c9da856d007601aa048c007000201e61a9820e80d721c43a7803700022b1403c84f7177a2c947bb8cb9178900ee01b8001001215b40c4806b007601e601b8001049a08c42f9840921e205a4592406b800200941d74043806e00045d48043006e00040458865233a0d9c59288752755010e01b8001176a022c438874f1752001c0c9838f015a08541ab80bc806f) (ReplayFast.packedGroup 6 0x152c2ab955519fd00860108027a7560052010c00f003a00440419511084a003c00a82a123c60b841b78157294201cc1ba83891c89007e12a81a0803b0074447805f02922f9c0138030803b00c4007801d002a0a84010801f0a9e021c021814f014200a4a5082d68053003c10340218062003c0ca801d0a9a03940218d57041600a200fc01d003e00840a9889c80430054050814f2b19007e007801105420e8c018800f032a065c1058049018249b200ec031001e004400e801f0a9a153c0d8401f803a010c6ab814f055d00764478a7d1be60cd40194015803e0a8407c8329002a00847fb4015801e0934004801f003a0a8407c832900220d1419f833b293e0ed400a81410d2602ec1ed8269009657f40d5800102420e5c1f34021801e093400f8009054203e419480111fda008411b80ad017e013470140219fda00840268e03005601cc421804102c500ae0a9802b1dce05ec750404d82fa05dc77381531e5101060a284dd243d00869fd815902be067a00fc00f003a004421282a101f20ca400f8021202d00a60a780a0804300c40268026803f003c018824d003e007415080f906520044010802904aa06c4056854f27f6058c4219356805300c4150832901f2007c01080290a9e405a014c2a101f20ca47018f2905420ca407c816f1dcd008619a8fec803f0a8403c401d8062003c00e81fd05420ca407c8021003e00240624027800e002a010c0310a9a155c80d401f801e00c400e81fb054203e4194801f0a964a9411a8029066a0a4a00fc01d003e003c01881fb254a0a0200fc031001e00740fd82a101f20ca410092a52bca0a4c19a88e0803b003c00f801d054203e4194824d0042016c80b40218062003c00481fd1a7a087c4218a8702c61e3c21982310a42009c268807c803f00c4007801d03fa07dc15080f9065200440ca85570aa60774126800903e60714118801f19ca210cb5495f4803f0044150951104b6007c0e8401d80620a8407c83290042155c2a680292a22019c00e931880430a8407c83290042338c4218ddf043d0086018800f05420ca42a580411086058c02784330041013e1508329047e33b2020c2a101f20322010c2e319d9006e007800d0061004601882a10036018400d80110d921b14010827919720a22010c00f00221b1400d85a500120dac01f90b910da219490a909b232e46445fa82cf17dd00460088009007e017485c40118062003c00d80112cde169400582bb15b221ec90a882900120bf48cb830104620afc16382cf03ba0a2442281d504c20cb403484fd249615841c184030081006e2d2801b0072204c429909b06d64e8c01c401b8062003c18e85a50542001c01086bd1026019442a8853000246c484d81fd030203c497a80990bba17e4889820706ca0ee400d402180620044b3780a50b4a00845a796fc804300c4008966f014a1a942d28021000219fc35f800f006207f400385a50df221b44329215233a14349358409011e4bd4167803f232e0152010c007012619fc01040118062003c00885a5009e00340268411073e0ac41d2809f00720604674886b00ae2024167806a809f00442d2804f00720c3431a82ff056101ae409806b2df9013e01880070022169402782b1063a01dc012404f80620044150804f032a01f4a8182b50561013e03e82a1001e00c419780808023003c01882a1095e013c04d800d00fa0044040c55f08061574a8a923c802300c400784af0136003403e8001009e0a840ca81972a06020480d83d901620c74833801107320aea008c6ab0c1e4a1400380a5002219da04dc04f095e02cc009c00f006207f411b945901360524994940502be1a2c34880128167003c0598030809f013c007803105420004006800b0d56183c94280b6809f00c40078257009e0bc4005404f814e1aac150916f10ee46c4979804f007d02de00480a518e610fa04fc2bd27aa204a046c6a30d62078a03bc69f07d221cc42a85dd28f500b635e800b00da01740c2400b80da01dc046800b037200b4000400b811a01dc0008009001600b408f400b811a01dc000800b001e093401c836b068e0c7435e93a305a221ec43c826b242a20241d4881300b616940e592bf07ea08c406b408d80ee0004155808580720dac953806280ef003c03d800a805b4c0c01c400b80720dac03b800900da03e404f806310f21e943d78809010a0aac0dc8319005a002c35e86a5102642941418a05056e16940ea849f27e24efc153408580720dac03188770ac6218c0004077801e00e41b5806310fe1d3c43c88090f5e021411b81fd00da4dc400480f9049a02343648a05272e075407b8077031254441c8826b0081023600780f9007209e404686bd10260b442d2826b015901de007832b081200e41b5806310ee158c43c87af010a07f4004806d0a721b249cb807705fa0aac1a3967f0f2d01de00780390d920a0c1b5806310f21ebc1778237049a21fc3a788090d4a0c441a38221022618d403b4085801e07f4036803906d6002429c81e303720d7c1ad81f50d7a45e4126832b10f221dc43f840906121ebc40485630e9e18d403c854f016e1a8c03bc00f049a08dc0e3836b084603e4194828710e60c442d283f1068a0054056833b00ee53e4135825108de0e4404281a90fc502de00781fd046e03dc421895b0d0619f428983110276))) (q (ReplayFast.packedGroup 5 0x9401a87f1158d00560158131026e2d640188011002e000400a8019005613f401c807f005d005e0048031001e00ac09b80210262006c16980150032002c04e81a5002d006e0188011002a0064005809d0b4a00e401584fd03c60764184952b10d10066018802b09fa008c2a380130035005600780310056006401185450a8e001c0ca8069001a40d411b9371083610640518159002a0f1a00cc019003e00aa00cc0110062001c01584fd09be078c354802d014a0244360937f10d62194404919d0dce453c00c402d802200c401581e309be1af40198001008200fc01687410b4a0272020c031001e00cc00081fd046e01c404c84c5040e0ee2019c01103c6010c00880310056137c0f186bd0d52001c855886b10121b9c432909b032a393c9d1402b801e00c400881950056078c01980410706000402286bd000e0174855404580620044007802b0066065402083830002183c00680a512aa0162021c031007700b401d4041802200ac0f18033000e010400090ab10ca426c15e80a680830044018800f0056078c01981fd005208dc0108069014e00b401f8099282e0d3410381eb01d60fba014c031001e07f49968028806700c4010803312ea002a019c0310022003c01581e300721af40ca838300020034017c3090dd606e2015c0310042065407983250272040c14783512c6e24ac038802b00da01f42ae402b801e00c4006841b073e07f4057815907364312010c03100420654015894900d900ae00783ae80530094013c13f007d00860188011001202d419480f903c60084b37836b274600c443b91b10302002c80b40218022078c07c80b500121d2c0ec813f1421007e098813716b10076018800f003a0ffc00b401d8062003c0fe8237008a06c2002c031001e08dc0fe9371000a0fdc21e841707ca01d41ee80ab07fe084c0ee838302c617dc26940158062003c0fe8237036d00460078011003e007400a82fb05ee100200fc011003e00540df88e0803f004400e800f002a0c0c1704011802a06fc00a93ab00420044018800f0ab608042ae40118062003c0a48015052e0074004801f054201f436d8105002207f40fd81f71a1e0c1c19a82da802300c4007801d02920054013807d099e04140a28021005e09fc007801500220dbc03d80bd01720cb2013d2a9004d0086018800f003a04ac01084fb03e5008600e812b2736009a00fc2a12d0d00760078031003e008400e80150542475c0ca8a7d05ea0b5a010c015003a007c007805307b5007e00e82a127be4a94013401d801e007400a80110042007c0d895552755007e00a801f0039008600e80150052007c01040298062) (q (ReplayFast.packedGroup 4 0xaf43a5887901f21fd4205806f079d00060018007000a00043078009165e1bf4432909b049d0026004800b002e000c00280010db6029435489228017004400180050002183c00381e326fe21948ce800b10c60292005c36b1c1d002600880310006002403681e3007602d2004c00f00a200da002c00b000a011c008800b000a000c0f180b50012009a005c0310022000c03681e300760092002c00f006207f40018007002e005481a80050016065c0af94170111002e018800f03fa0cbc2b084c307f209341c240058062003c11b81fd26e2054c0ac832f0ac20fdc21e84bd082e0f942bf8198800700440078031002e002c00c800100360c2400f828f0006001400e83af025e077200fc011008e0c2200dc0110062003c01c836b00160064000806310f2202400d801f004207d404695750b4a0d3a010c031003e002c023401f80320004007807a800b00c40078003003a07f4002809701520c8c1e583828037004401c836b03c60aac24596d7012900660188011001602140dc804700224b4c0dc40178062003c00b80a500fe0dac38988790fea006400582a9055602cc2728001007a102c15384d70435006600b80a500fe0dac38988772362022a00bc031002e00e403f800b01664afc0004017802e2b940004017802200c400380b300da) (ReplayFast.packedGroup 1 0x11292003c018801100020034b3781e3000600a400940038062003c008800103c659bc01c81d90612)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36453 : (runProg 6 (evenMask 217) (s36453,get4 s36453 0) p36453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h47 h64 h78 h87 h93 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u29 := (R u93 Z1447 93)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have u85 := (R u117 (R u93 (R u87 Z1064 87) 93) 117)
  have good : Claims4 f s36453 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R Z7711 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z990 4),(R Z4728 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R (R Z5750 u103 103) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),Z6986,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3914,(R Z7848 u64 64),(R u65 Z208 65)⟩,⟨Z1235,Z5176,Z1235,Z1235⟩,⟨(R Z2080 u103 103),Z5856,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2922 57),(R Z7199 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z517,Z4312,Z517,Z517⟩,⟨Z1381,Z5408,Z1381,Z1381⟩,⟨(R Z2290 u106 106),Z6326,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3197,(R Z7397 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4614,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u32 Z1614 32),(R Z5656 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2601,(R Z6763 u64 64),Z2601,Z2601⟩,⟨Z3477,Z7541,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,Z7736,(R u65 Z30 65)⟩,⟨Z1081,Z5087,Z1081,Z1081⟩,⟨(R Z1919 u103 103),Z5806,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2786 117),(R (R Z7027 u46 46) u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z304 u23 23),Z4157,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1288,Z5315,Z1288,Z1288⟩,⟨(R u42 Z2145 42),Z5962,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2948 57),(R (R Z7244 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4360 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1413 32),(R Z5451 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6478 u46 46) u110 110),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3247,Z7436,Z3247,Z3247⟩⟩,⟨⟨(R u1 Z819 1),Z4645,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1703 65),Z5682,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z6858,Z2663,Z2663⟩,⟨Z3559,(R Z7620 u47 47),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R Z7790 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1117,Z5132,Z1117,Z1117⟩,⟨(R Z1974 u110 110),Z5823,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7117 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4184,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1325,(R Z5360 u124 124),Z1325,Z1325⟩,⟨Z2221,Z6054,Z2221,Z2221⟩,⟨(R u57 Z3002 57),(R (R Z7279 u46 46) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4504 u124 124),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R u93 (R Z1498 u85 85) 93) u125 125),Z5477,(R (R u93 (R Z1498 u85 85) 93) u125 125),(R (R u93 (R Z1498 u85 85) 93) u125 125)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6553 u46 46) u110 110),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3317,(R Z7458 u47 47),Z3317,Z3317⟩⟩,⟨⟨Z895,Z4680,Z895,Z895⟩,⟨Z1776,(R Z5699 u124 124),Z1776,Z1776⟩,⟨Z2689,Z6910,Z2689,Z2689⟩,⟨Z3620,(R Z7649 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R Z7826 u64 64),(R u68 Z164 68)⟩,⟨(R u87 (R Z1176 u85 85) 87),Z5159,(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨Z2038,Z5839,Z2038,Z2038⟩,⟨Z2900,(R Z7172 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z428 65),Z4290,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,Z5390,Z1355,Z1355⟩,⟨(R u42 Z2243 42),Z6182,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3072,(R Z7306 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z695 78),(R Z4540 u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1545 78),Z5494,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2506 u110 110),(R Z6686 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3373,Z7481,Z3373,Z3373⟩⟩,⟨⟨(R u87 Z950 87),Z4707,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1825 4),(R (R Z5729 u103 103) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z6939,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3690,(R (R (R Z7684 u46 46) u64 64) u110 110),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R Z7720 u47 47),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z4732,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z5790,Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R (R Z6997 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z228,Z4126,Z228,Z228⟩,⟨(R u57 Z1250 57),(R Z5180 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5861 u124 124),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2932 121),Z7221,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4336,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1390,(R Z5412 u124 124),Z1390,Z1390⟩,⟨(R (R Z2294 u106 106) u124 124),Z6342,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3208 u110 110) u125 125),Z7418,(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨Z758,Z4622,Z758,Z758⟩,⟨(R u32 Z1623 32),(R Z5661 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2609,Z6787,Z2609,Z2609⟩,⟨Z3493,(R Z7556 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R (R Z7744 u46 46) u110 110),(R u65 Z34 65)⟩,⟨Z1090,Z5094,Z1090,Z1090⟩,⟨(R Z1945 u46 46),(R Z5811 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2806,(R (R (R Z7033 u46 46) u64 64) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),Z4166,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1294,Z5320,Z1294,Z1294⟩,⟨(R u42 Z2160 42),Z5982,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7254 u47 47),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4364,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5456 u103 103),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2433,Z6497,Z2433,Z2433⟩,⟨(R Z3259 u125 125),(R (R Z7440 u46 46) u110 110),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z845 65),Z4652,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1726 42),Z5686,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2668,(R Z6877 u64 64),Z2668,Z2668⟩,⟨Z3570,(R (R (R Z7627 u46 46) u47 47) u110 110),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,(R (R Z7795 u47 47) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1124 u85 85),Z5136,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1984,Z5827,Z1984,Z1984⟩,⟨(R Z2880 u64 64),(R (R Z7124 u46 46) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4188,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1329,(R Z5365 u103 103),Z1329,Z1329⟩,⟨Z2226,Z6078,Z2226,Z2226⟩,⟨(R u57 Z3012 57),(R Z7286 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4510,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u32 Z1513 32),Z5481,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2487,(R (R Z6614 u46 46) u110 110),Z2487,Z2487⟩,⟨Z3333,Z7466,Z3333,Z3333⟩⟩,⟨⟨Z908,Z4688,Z908,Z908⟩,⟨Z1788,Z5703,Z1788,Z1788⟩,⟨Z2698,(R Z6914 u47 47),Z2698,Z2698⟩,⟨Z3642,(R Z7659 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3875,(R Z7832 u64 64),(R u68 Z168 68)⟩,⟨(R u87 (R Z1181 u85 85) 87),Z5164,(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2052,Z5843,Z2052,Z2052⟩,⟨Z2904,Z7181,Z2904,Z2904⟩⟩,⟨⟨Z440,Z4296,Z440,Z440⟩,⟨Z1363,(R Z5394 u124 124),Z1363,Z1363⟩,⟨Z2248,Z6214,Z2248,Z2248⟩,⟨Z3076,(R Z7350 u47 47),Z3076,Z3076⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4548 u103 103),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1560 32),Z5498,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3412,(R (R Z7487 u47 47) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z958,Z4713,Z958,Z958⟩,⟨(R u4 Z1833 4),(R Z5736 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R Z6945 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3710,Z7691,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R Z7726 u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z5079,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1887 53),Z5794,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2762 53),(R (R Z7005 u46 46) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4131,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5185,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2121 121),(R Z5866 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),(R Z7235 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,Z4348,Z546,Z546⟩,⟨Z1394,(R Z5416 u124 124),Z1394,Z1394⟩,⟨(R (R Z2319 u46 46) u47 47),Z6382,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3233 u64 64),Z7424,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4629,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5674,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2634,Z6823,Z2634,Z2634⟩,⟨Z3505,(R (R (R Z7563 u46 46) u64 64) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3800,(R Z7762 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z5098,Z1098,Z1098⟩,⟨Z1951,(R Z5815 u124 124),Z1951,Z1951⟩,⟨(R u53 Z2817 53),Z7070,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4172,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,Z5325,Z1302,Z1302⟩,⟨Z2193,Z6006,Z2193,Z2193⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7262 u47 47),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4490,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5460 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2450 u79 79),Z6515,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3292,Z7444,Z3292,Z3292⟩⟩,⟨⟨Z869,Z4666,Z869,Z869⟩,⟨Z1750,(R Z5690 u124 124),Z1750,Z1750⟩,⟨Z2675,(R Z6898 u47 47),Z2675,Z2675⟩,⟨Z3601,Z7635,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R (R Z7808 u46 46) u110 110),(R u4 Z153 4)⟩,⟨(R u87 Z1160 87),(R Z5141 u103 103),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2002 u47 47),Z5831,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2890,(R Z7144 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z395 1),(R Z4271 u103 103),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1337,(R (R Z5370 u103 103) u124 124),Z1337,Z1337⟩,⟨Z2234,Z6094,Z2234,Z2234⟩,⟨(R u121 Z3036 121),(R (R Z7291 u47 47) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4524 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u93 Z1531 93),(R Z5485 u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2497,Z6646,Z2497,Z2497⟩,⟨Z3341,(R Z7471 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z915,Z4696,Z915,Z915⟩,⟨Z1805,Z5707,Z1805,Z1805⟩,⟨(R Z2713 u124 124),Z6923,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3651,(R Z7670 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3879,(R (R (R Z7837 u46 46) u47 47) u110 110),(R u68 Z172 68)⟩,⟨(R u32 Z1197 32),Z5168,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2067,Z5848,Z2067,Z2067⟩,⟨Z2908,Z7188,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z472 78),(R Z4304 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1368,Z5399,Z1368,Z1368⟩,⟨(R u42 Z2254 42),Z6249,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7382 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4592,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u93 Z1592 93),(R Z5503 u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6719,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,Z7514,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z976 4),Z4718,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R Z5741 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),(R Z6970 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3716,Z7695,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R Z7730 u47 47),(R u65 Z26 65)⟩,⟨(R u53 Z1033 53),Z5083,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1905 117),Z5800,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2782 117),(R Z7021 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4146 u103 103),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1276 121),Z5189,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),(R Z5870 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z7240,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4354,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1405 32),Z5447,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2336,Z6418,Z2336,Z2336⟩,⟨Z3243,(R Z7431 u47 47),Z3243,Z3243⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4638 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1692 65),Z5678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R Z6838 u64 64),Z2657,Z2657⟩,⟨Z3531,(R Z7587 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R Z7781 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1102,(R Z5127 u103 103),Z1102,Z1102⟩,⟨Z1969,Z5819,Z1969,Z1969⟩,⟨(R u117 Z2834 117),Z7080,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4178 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1312,Z5355,Z1312,Z1312⟩,⟨(R Z2214 u47 47),Z6038,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7274 u46 46) u110 110),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z595,Z4500,Z595,Z595⟩,⟨(R u93 Z1485 93),Z5473,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2454,(R Z6529 u64 64),Z2454,Z2454⟩,⟨(R (R Z3312 u96 96) u124 124),Z7451,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z887,Z4673,Z887,Z887⟩,⟨(R Z1763 u106 106),Z5694,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2680,Z6904,Z2680,Z2680⟩,⟨Z3615,(R Z7642 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R (R Z7816 u47 47) u64 64),(R u68 Z160 68)⟩,⟨(R u87 Z1165 87),(R Z5146 u103 103),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2032,(R Z5835 u124 124),Z2032,Z2032⟩,⟨Z2896,(R Z7162 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z418 65),Z4282,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5383,Z1341,Z1341⟩,⟨Z2239,Z6142,Z2239,Z2239⟩,⟨(R u121 Z3040 121),Z7298,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4533 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u93 Z1535 93),Z5490,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2501 u110 110),(R (R Z6673 u46 46) u110 110),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3355,(R Z7476 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R Z940 u23 23),Z4701,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1816 u103 103),(R Z5725 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2717 u124 124),(R Z6931 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3677,(R (R Z7678 u46 46) u110 110),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3883,(R Z7842 u64 64),(R u1 Z180 1)⟩,⟨(R u87 Z1215 87),Z5172,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2076,Z5852,Z2076,Z2076⟩,⟨(R u57 Z2914 57),Z7195,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4308,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1374,Z5403,Z1374,Z1374⟩,⟨Z2267,Z6302,Z2267,Z2267⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7391 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4600,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1608 32),(R Z5507 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2581,(R (R Z6744 u46 46) u110 110),Z2581,Z2581⟩,⟨Z3462,Z7526,Z3462,Z3462⟩⟩,⟨⟨(R u4 Z984 4),(R Z4723 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R Z5746 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6982,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3722,(R Z7702 u47 47),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R (R Z7714 u46 46) u110 110),(R u1 Z7 1)⟩,⟨(R u68 Z999 68),Z4729,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R (R Z5751 u103 103) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),(R (R Z6988 u46 46) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3954,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u110 110),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),Z5177,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u103 103),(R Z5857 u124 124),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2928 57),(R Z7201 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z522,Z4322,Z522,Z522⟩,⟨Z1384,(R Z5409 u124 124),Z1384,Z1384⟩,⟨(R (R Z2291 u106 106) u124 124),Z6330,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3205 u110 110) u125 125),Z7404,(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4616,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u32 Z1617 32),(R Z5657 u103 103),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2602,Z6779,Z2602,Z2602⟩,⟨Z3488,(R (R Z7542 u46 46) u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R (R Z7737 u46 46) u110 110),(R u65 Z31 65)⟩,⟨Z1082,Z5090,Z1082,Z1082⟩,⟨Z1924,(R Z5808 u124 124),Z1924,Z1924⟩,⟨(R u117 Z2787 117),(R Z7028 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4158,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1289,(R Z5316 u103 103),Z1289,Z1289⟩,⟨(R u42 Z2151 42),Z5966,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7245 u47 47),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4361,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1422,Z5452,Z1422,Z1422⟩,⟨(R Z2347 u125 125),Z6486,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3256,Z7437,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z825 1),Z4646,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z5683,Z1706,Z1706⟩,⟨Z2665,(R (R Z6859 u46 46) u110 110),Z2665,Z2665⟩,⟨Z3563,(R Z7622 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3831,(R (R (R Z7791 u46 46) u47 47) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,Z5133,Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z5824,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2859,Z7118,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z372 68),Z4185,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,Z5361,Z1326,Z1326⟩,⟨Z2222,Z6058,Z2222,Z2222⟩,⟨(R u57 Z3003 57),(R Z7280 u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4506,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u93 (R Z1499 u85 85) 93) u125 125),(R Z5478 u124 124),(R (R u93 (R Z1499 u85 85) 93) u125 125),(R (R u93 (R Z1499 u85 85) 93) u125 125)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6554 u46 46) u110 110),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3321,(R Z7460 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z897,(R Z4682 u124 124),Z897,Z897⟩,⟨Z1777,Z5700,Z1777,Z1777⟩,⟨Z2691,Z6911,Z2691,Z2691⟩,⟨Z3632,Z7650,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,(R (R (R Z7827 u46 46) u47 47) u110 110),(R u68 Z165 68)⟩,⟨(R u87 (R Z1177 u85 85) 87),Z5161,(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2044,(R Z5840 u124 124),Z2044,Z2044⟩,⟨Z2901,Z7173,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z430 65),Z4291,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5391,Z1358,Z1358⟩,⟨(R u42 Z2244 42),Z6189,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z3073 u64 64),(R Z7342 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4542 u103 103) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u78 Z1546 78),Z5495,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2507,(R (R (R Z6689 u46 46) u47 47) u110 110),Z2507,Z2507⟩,⟨Z3375,(R Z7482 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z952,Z4708,Z952,Z952⟩,⟨(R u4 Z1827 4),(R Z5730 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z6940,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,(R (R Z7686 u47 47) u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R Z7722 u64 64),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),Z5073,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z5791,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),(R Z6998 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4128,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1251 57),Z5181,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5862,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2933 121),(R Z7226 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4338,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1391,Z5413,Z1391,Z1391⟩,⟨Z2295,(R Z6346 u64 64),Z2295,Z2295⟩,⟨(R (R Z3209 u110 110) u125 125),Z7421,(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4624,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5662 u103 103),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2611,(R (R Z6789 u46 46) u110 110),Z2611,Z2611⟩,⟨Z3495,(R (R Z7557 u46 46) u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3791,(R Z7751 u47 47),Z35⟩,⟨Z1091,Z5095,Z1091,Z1091⟩,⟨(R Z1948 u46 46),Z5812,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2807 53),(R (R Z7035 u47 47) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4168,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1296,Z5321,Z1296,Z1296⟩,⟨(R (R u42 Z2161 42) u46 46),Z5985,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 Z2953 57),(R Z7256 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4366,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5457 u103 103),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2439,Z6498,Z2439,Z2439⟩,⟨(R Z3260 u125 125),(R Z7441 u47 47),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z851 65),Z4660,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u42 Z1729 42),Z5687,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2671,(R (R (R Z6878 u46 46) u47 47) u110 110),Z2671,Z2671⟩,⟨Z3572,(R (R (R Z7629 u46 46) u64 64) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3839,Z7801,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1125 u85 85),Z5137,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R Z1998 u47 47),Z5828,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2881 u64 64),(R Z7127 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4254,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1331,(R Z5366 u103 103),Z1331,Z1331⟩,⟨Z2228,Z6082,Z2228,Z2228⟩,⟨(R u57 Z3013 57),(R (R (R Z7287 u46 46) u47 47) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4511,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u32 Z1515 32),Z5482,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2488,Z6634,Z2488,Z2488⟩,⟨Z3335,(R Z7467 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z911,Z4690,Z911,Z911⟩,⟨Z1789,Z5704,Z1789,Z1789⟩,⟨Z2699,(R Z6916 u64 64),Z2699,Z2699⟩,⟨Z3644,Z7662,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3876,(R (R Z7833 u46 46) u110 110),(R u68 Z169 68)⟩,⟨Z1182,Z5165,Z1182,Z1182⟩,⟨Z2053,(R Z5844 u124 124),Z2053,Z2053⟩,⟨Z2905,(R (R Z7184 u46 46) u110 110),Z2905,Z2905⟩⟩,⟨⟨(R u42 Z450 42),Z4298,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1364,Z5395,Z1364,Z1364⟩,⟨Z2250,(R (R Z6218 u46 46) u110 110),Z2250,Z2250⟩,⟨(R Z3078 u64 64),(R Z7352 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4549 u103 103),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5499,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,(R Z7488 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u87 Z961 87),Z4714,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1834 4),(R Z5737 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),Z6960,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3712,Z7692,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R (R (R Z7727 u46 46) u47 47) u110 110),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),Z5080,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),Z5795,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),(R Z7006 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4132,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1270 121),Z5186,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R Z5867 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),(R Z7237 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4350,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1395 32),Z5417,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2320 u46 46),(R (R Z6386 u46 46) u110 110),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7425,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4632,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5675,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2635,Z6831,Z2635,Z2635⟩,⟨Z3506,(R Z7566 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R (R (R Z7763 u46 46) u47 47) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1099,(R Z5099 u124 124),Z1099,Z1099⟩,⟨Z1954,Z5816,Z1954,Z1954⟩,⟨(R u53 Z2818 53),Z7075,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4173,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,Z5326,Z1305,Z1305⟩,⟨Z2198,(R (R Z6014 u46 46) u110 110),Z2198,Z2198⟩,⟨(R u121 Z2977 121),(R Z7264 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4493,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u93 Z1474 93),(R (R Z5461 u103 103) u124 124),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6517 u46 46) u110 110),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3293,Z7447,Z3293,Z3293⟩⟩,⟨⟨Z879,Z4668,Z879,Z879⟩,⟨(R Z1760 u106 106),Z5691,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2677,(R Z6900 u64 64),Z2677,Z2677⟩,⟨Z3602,(R (R Z7639 u46 46) u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R Z7811 u64 64),(R u4 Z154 4)⟩,⟨(R u87 Z1161 87),(R Z5142 u103 103),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2003 u47 47),(R Z5832 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2892,(R Z7155 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z398 1),(R Z4272 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,(R Z5371 u103 103),Z1338,Z1338⟩,⟨Z2236,(R Z6098 u64 64),Z2236,Z2236⟩,⟨(R u121 Z3037 121),(R Z7292 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4528 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5486,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2498,(R Z6650 u64 64),Z2498,Z2498⟩,⟨Z3351,Z7472,Z3351,Z3351⟩⟩,⟨⟨Z916,(R Z4697 u124 124),Z916,Z916⟩,⟨(R Z1813 u103 103),(R Z5718 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2714 u124 124),Z6925,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3671,(R Z7672 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3880,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u68 Z173 68)⟩,⟨(R u32 Z1202 32),(R Z5169 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2070,Z5849,Z2070,Z2070⟩,⟨Z2909,Z7189,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z478 78),Z4305,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1370,(R Z5400 u124 124),Z1370,Z1370⟩,⟨(R u42 Z2255 42),(R (R Z6278 u46 46) u110 110),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3158,(R Z7385 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z710 15),Z4594,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z5504,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨Z2560,Z6725,Z2560,Z2560⟩,⟨Z3427,(R (R Z7518 u46 46) u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z978 4),Z4720,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R Z5742 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R (R Z6978 u46 46) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3718,(R Z7696 u64 64),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,(R (R Z7731 u47 47) u64 64),(R u65 Z27 65)⟩,⟨(R (R Z1044 u23 23) u29 29),Z5084,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u117 Z1907 117),Z5801,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2783 117),(R (R Z7023 u46 46) u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z277,(R Z4148 u103 103),Z277,Z277⟩,⟨(R u121 Z1277 121),(R Z5190 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u106 106),Z5871,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7241,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z560 4),Z4355,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1406 32),Z5448,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6430,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3244,(R Z7433 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z811,(R Z4640 u124 124),Z811,Z811⟩,⟨(R u65 Z1694 65),Z5679,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,(R (R Z6844 u46 46) u110 110),Z2660,Z2660⟩,⟨Z3534,(R Z7604 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R Z7786 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,Z5129,Z1113,Z1113⟩,⟨(R Z1971 u110 110),(R Z5820 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7091 u46 46) u110 110),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4180 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1313,Z5356,Z1313,Z1313⟩,⟨(R Z2215 u47 47),Z6042,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2999,(R Z7275 u47 47),Z2999,Z2999⟩⟩,⟨⟨Z599,(R Z4501 u124 124),Z599,Z599⟩,⟨(R (R u93 (R Z1495 u85 85) 93) u125 125),Z5474,(R (R u93 (R Z1495 u85 85) 93) u125 125),(R (R u93 (R Z1495 u85 85) 93) u125 125)⟩,⟨Z2472,(R Z6530 u64 64),Z2472,Z2472⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7452 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z888,Z4674,Z888,Z888⟩,⟨(R Z1764 u106 106),(R Z5695 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2681,Z6905,Z2681,Z2681⟩,⟨Z3616,Z7643,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3862,(R Z7820 u47 47),(R u68 Z161 68)⟩,⟨(R u87 Z1172 87),(R Z5147 u103 103),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2033,(R Z5836 u124 124),Z2033,Z2033⟩,⟨Z2897,(R Z7166 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),Z4284,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1342,(R Z5387 u124 124),Z1342,Z1342⟩,⟨Z2240,(R (R Z6154 u46 46) u110 110),Z2240,Z2240⟩,⟨(R u121 Z3041 121),Z7300,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4534 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5491 u124 124),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R Z2502 u110 110),(R (R Z6674 u46 46) u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3357,(R Z7478 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z941,Z4702,Z941,Z941⟩,⟨(R Z1817 u103 103),(R Z5726 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2718 u124 124),Z6934,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3680,(R Z7681 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3884,(R (R (R Z7843 u46 46) u47 47) u110 110),(R u1 Z181 1)⟩,⟨(R u87 Z1218 87),Z5173,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2077 u103 103),Z5853,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2917 57),Z7196,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4309,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1375,Z5404,Z1375,Z1375⟩,⟨Z2273,Z6306,Z2273,Z2273⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R Z7392 u46 46) u47 47) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4604,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1609 32),Z5508,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2582,(R Z6745 u47 47),Z2582,Z2582⟩,⟨Z3463,(R (R Z7527 u46 46) u110 110),Z3463,Z3463⟩⟩,⟨⟨(R u4 Z986 4),(R Z4724 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R (R Z5747 u103 103) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z6983,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3729,(R Z7704 u64 64),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R Z7717 u64 64),(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),Z4730,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R Z5752 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),(R Z6989 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3958,(R (R (R Z7851 u46 46) u64 64) u110 110),(R u65 Z214 65)⟩,⟨(R u57 Z1244 57),Z5178,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2082,Z5859,Z2082,Z2082⟩,⟨(R u57 Z2929 57),Z7204,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z529,Z4324,Z529,Z529⟩,⟨Z1388,Z5410,Z1388,Z1388⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6334 u46 46) u110 110),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3206 u125 125),(R (R Z7407 u46 46) u110 110),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4619,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u32 Z1618 32),(R Z5659 u103 103),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2607,Z6781,Z2607,Z2607⟩,⟨Z3489,(R Z7551 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,Z7739,(R u65 Z32 65)⟩,⟨Z1087,(R Z5091 u103 103),Z1087,Z1087⟩,⟨Z1936,Z5809,Z1936,Z1936⟩,⟨(R u117 Z2788 117),(R Z7030 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z334,Z4159,Z334,Z334⟩,⟨Z1290,Z5318,Z1290,Z1290⟩,⟨(R (R u42 Z2157 42) u46 46),Z5974,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 Z2950 57),(R Z7247 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4362,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1423,Z5453,Z1423,Z1423⟩,⟨Z2428,Z6493,Z2428,Z2428⟩,⟨Z3257,Z7438,Z3257,Z3257⟩⟩,⟨⟨Z833,Z4647,Z833,Z833⟩,⟨Z1712,(R Z5684 u124 124),Z1712,Z1712⟩,⟨Z2666,(R Z6871 u47 47),Z2666,Z2666⟩,⟨Z3566,(R Z7624 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,(R (R Z7792 u46 46) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1119,Z5134,Z1119,Z1119⟩,⟨(R Z1976 u110 110),(R Z5825 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2865,Z7120,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z373 68),Z4186,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1327,Z5362,Z1327,Z1327⟩,⟨Z2224,Z6066,Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R Z7282 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u93 (R u78 Z633 78) 93),Z4508,(R u93 (R u78 Z633 78) 93),(R u93 (R u78 Z633 78) 93)⟩,⟨Z1500,Z5479,Z1500,Z1500⟩,⟨Z2485,Z6578,Z2485,Z2485⟩,⟨Z3323,Z7461,Z3323,Z3323⟩⟩,⟨⟨Z899,(R Z4684 u124 124),Z899,Z899⟩,⟨Z1782,Z5701,Z1782,Z1782⟩,⟨Z2692,Z6912,Z2692,Z2692⟩,⟨Z3633,(R Z7651 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3873,(R (R (R Z7829 u46 46) u64 64) u110 110),(R u68 Z166 68)⟩,⟨(R u87 (R Z1178 u85 85) 87),(R Z5162 u124 124),(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨Z2045,Z5841,Z2045,Z2045⟩,⟨Z2902,Z7177,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z431 65),Z4293,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,Z5392,Z1361,Z1361⟩,⟨(R u42 Z2245 42),Z6190,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3074 u64 64),Z7344,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4544 u103 103) u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1553,(R Z5496 u124 124),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z6690 u46 46) u47 47) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,(R (R (R Z7483 u46 46) u47 47) u110 110),Z3376,Z3376⟩⟩,⟨⟨(R u87 Z954 87),(R Z4710 u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1828 4),(R Z5731 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),(R (R Z6942 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3707,Z7688,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R (R Z7723 u46 46) u110 110),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z5076,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z5792,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),(R Z7000 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4129,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1256 u29 29),Z5182,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u57 Z2095 57),(R Z5863 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),Z7232,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4340,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1392,Z5414,Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u47 47),Z6350,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3211,(R Z7422 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z765 15),Z4626,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5672,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2613,(R Z6792 u64 64),Z2613,Z2613⟩,⟨Z3498,(R Z7560 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3794,(R (R Z7759 u46 46) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,Z5096,Z1093,Z1093⟩,⟨(R Z1949 u46 46),Z5813,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7036 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4169,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,Z5323,Z1299,Z1299⟩,⟨(R (R u42 Z2162 42) u46 46),Z5994,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7259,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4472 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1444 u124 124),(R Z5458 u103 103),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2448 u103 103),Z6513,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3261 u125 125),Z7442,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z859 u85 85),(R Z4662 u124 124),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1735,Z5688,Z1735,Z1735⟩,⟨Z2672,(R (R (R Z6880 u46 46) u64 64) u110 110),Z2672,Z2672⟩,⟨Z3574,Z7633,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3840,(R Z7802 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1126 u85 85),(R Z5139 u103 103),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R Z1999 u47 47),(R Z5829 u124 124),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z2883 u64 64),Z7132,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4256,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,(R Z5367 u103 103),Z1335,Z1335⟩,⟨Z2232,(R (R Z6086 u46 46) u110 110),Z2232,Z2232⟩,⟨(R u57 Z3014 57),(R (R Z7288 u46 46) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u93 Z645 93),Z4512,(R u93 Z645 93),(R u93 Z645 93)⟩,⟨Z1518,Z5483,Z1518,Z1518⟩,⟨Z2489,(R (R Z6638 u46 46) u110 110),Z2489,Z2489⟩,⟨Z3337,Z7469,Z3337,Z3337⟩⟩,⟨⟨Z913,Z4692,Z913,Z913⟩,⟨Z1790,(R Z5705 u124 124),Z1790,Z1790⟩,⟨Z2704,Z6917,Z2704,Z2704⟩,⟨Z3647,(R (R Z7663 u46 46) u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3877,(R Z7834 u47 47),(R u68 Z170 68)⟩,⟨(R u32 Z1193 32),Z5166,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2055,Z5845,Z2055,Z2055⟩,⟨Z2906,(R Z7185 u47 47),Z2906,Z2906⟩⟩,⟨⟨(R u42 Z456 42),Z4300,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1366,Z5396,Z1366,Z1366⟩,⟨Z2252,(R Z6222 u47 47),Z2252,Z2252⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7367 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4551 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1572 15),(R Z5500 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R Z7500 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z967,Z4715,Z967,Z967⟩,⟨(R u4 Z1836 4),(R Z5739 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z6964,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3713,(R (R Z7693 u46 46) u110 110),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R (R Z7728 u46 46) u110 110),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z5081,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),Z5797,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2780 117),(R Z7008 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4142,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1271 121),(R Z5187 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5868,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z7238,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4352,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1398,Z5445,Z1398,Z1398⟩,⟨(R Z2321 u47 47),Z6394,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7428,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4633,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1663 1),Z5676,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R (R Z6835 u46 46) u110 110),Z2639,Z2639⟩,⟨Z3521,(R (R Z7584 u46 46) u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,(R (R (R Z7765 u46 46) u64 64) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,Z5100,Z1100,Z1100⟩,⟨Z1957,Z5817,Z1957,Z1957⟩,⟨(R u53 Z2820 53),Z7076,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4174,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1310,(R Z5352 u103 103),Z1310,Z1310⟩,⟨(R Z2210 u47 47),Z6022,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2979 121),(R (R Z7268 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4496,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u93 Z1476 93),(R Z5462 u103 103),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6518 u46 46) u110 110),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3298,(R (R Z7449 u46 46) u110 110),Z3298,Z3298⟩⟩,⟨⟨Z882,Z4670,Z882,Z882⟩,⟨Z1761,Z5692,Z1761,Z1761⟩,⟨Z2678,Z6901,Z2678,Z2678⟩,⟨Z3613,(R Z7640 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3859,(R (R (R Z7812 u46 46) u47 47) u110 110),(R u4 Z158 4)⟩,⟨(R u87 Z1163 87),(R Z5144 u103 103),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2030,Z5833,Z2030,Z2030⟩,⟨Z2893,(R Z7157 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z404 1),Z4278,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1339,(R Z5372 u103 103),Z1339,Z1339⟩,⟨Z2237,Z6102,Z2237,Z2237⟩,⟨(R u121 Z3038 121),Z7293,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4530 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u93 Z1533 93),Z5487,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2499,(R (R Z6658 u46 46) u110 110),Z2499,Z2499⟩,⟨Z3352,(R Z7473 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z917,(R Z4698 u124 124),Z917,Z917⟩,⟨(R Z1814 u103 103),(R Z5719 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2715,(R (R Z6928 u46 46) u110 110),Z2715,Z2715⟩,⟨Z3674,(R (R Z7674 u46 46) u110 110),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3881,(R Z7840 u47 47),(R u68 Z174 68)⟩,⟨(R Z1205 u23 23),Z5170,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2071,(R Z5850 u124 124),Z2071,Z2071⟩,⟨Z2910,Z7191,Z2910,Z2910⟩⟩,⟨⟨(R Z490 u106 106),Z4306,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1372,Z5401,Z1372,Z1372⟩,⟨(R u42 Z2256 42),Z6286,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7387 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4596,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u87 Z1597 87),Z5505,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2572,(R Z6730 u64 64),Z2572,Z2572⟩,⟨Z3430,(R Z7521 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z980 4),(R Z4721 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R (R Z5744 u103 103) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R Z6979 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,Z7699,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3780,(R Z7732 u64 64),(R u65 Z28 65)⟩,⟨Z1076,(R Z5085 u124 124),Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z5802,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2784 117),(R Z7024 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,Z4154,Z281,Z281⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5191 u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u42 Z2138 42),(R Z5872 u124 124),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2946,Z7242,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z561 4),Z4356,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1407 32),Z5449,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6434 u46 46) u110 110),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3245,Z7434,Z3245,Z3245⟩⟩,⟨⟨(R u1 Z814 1),Z4642,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5680,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R (R Z6852 u46 46) u110 110),Z2661,Z2661⟩,⟨Z3547,(R (R Z7608 u46 46) u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R (R Z7787 u46 46) u110 110),Z88⟩,⟨Z1114,Z5130,Z1114,Z1114⟩,⟨(R Z1972 u110 110),Z5821,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2843 117),(R Z7092 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4181,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,Z5357,Z1316,Z1316⟩,⟨Z2216,Z6046,Z2216,Z2216⟩,⟨(R u57 Z3000 57),(R Z7277 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4502 u124 124),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5475,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6531 u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7455,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z890,Z4676,Z890,Z890⟩,⟨Z1765,Z5697,Z1765,Z1765⟩,⟨Z2683,Z6906,Z2683,Z2683⟩,⟨Z3618,Z7646,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3863,(R Z7822 u64 64),(R u68 Z162 68)⟩,⟨(R u87 Z1173 87),Z5157,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2034,Z5837,Z2034,Z2034⟩,⟨Z2898,(R (R (R Z7167 u46 46) u47 47) u110 110),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z424 65),Z4288,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1343,Z5388,Z1343,Z1343⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨Z3060,(R (R Z7303 u46 46) u110 110),Z3060,Z3060⟩⟩,⟨⟨(R u78 Z690 78),(R Z4536 u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1543 78),Z5492,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2503 u110 110),(R Z6678 u47 47),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3359,(R (R Z7479 u46 46) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R Z942 u23 23),Z4704,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1818,(R Z5727 u103 103),Z1818,Z1818⟩,⟨(R u53 Z2721 53),Z6935,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3684,(R (R (R Z7682 u46 46) u47 47) u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3885,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u65 Z202 65)⟩,⟨Z1224,Z5174,Z1224,Z1224⟩,⟨(R Z2078 u103 103),(R Z5854 u124 124),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2918 57),Z7197,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4310,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1377,(R Z5405 u124 124),Z1377,Z1377⟩,⟨Z2275,Z6314,Z2275,Z2275⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R (R Z7394 u46 46) u64 64) u110 110),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4608,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1611 32),(R Z5654 u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,(R Z6747 u64 64),Z2585,Z2585⟩,⟨Z3465,(R (R Z7535 u46 46) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z987 4),(R Z4726 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z5748 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u117 (R Z2752 u85 85) 117) u125 125),Z6984,(R (R u117 (R Z2752 u85 85) 117) u125 125),(R (R u117 (R Z2752 u85 85) 117) u125 125)⟩,⟨Z3733,Z7707,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R (R Z7719 u46 46) u110 110),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z4731,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1865,Z5789,Z1865,Z1865⟩,⟨(R u53 Z2757 53),(R Z6991 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3966,(R (R Z7852 u47 47) u64 64),(R u65 Z219 65)⟩,⟨(R u57 Z1245 57),Z5179,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R Z5860 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z7216,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z535,(R Z4328 u103 103),Z535,Z535⟩,⟨Z1389,Z5411,Z1389,Z1389⟩,⟨(R Z2293 u124 124),(R Z6338 u47 47),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3207 u110 110) u125 125),Z7412,(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4620,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u32 Z1620 32),(R (R Z5660 u103 103) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2608,Z6782,Z2608,Z2608⟩,⟨Z3491,(R (R Z7553 u46 46) u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R Z7740 u64 64),(R u65 Z33 65)⟩,⟨Z1088,Z5093,Z1088,Z1088⟩,⟨Z1937,Z5810,Z1937,Z1937⟩,⟨(R u117 Z2789 117),(R (R (R Z7031 u46 46) u47 47) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4160,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1291,Z5319,Z1291,Z1291⟩,⟨(R (R u42 Z2159 42) u46 46),Z5978,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 Z2951 57),(R (R Z7253 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4363,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1441 u96 96),(R Z5455 u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2430,Z6495,Z2430,Z2430⟩,⟨(R Z3258 u125 125),Z7439,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z840 65),Z4648,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1720 42),Z5685,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2667,(R (R Z6874 u46 46) u110 110),Z2667,Z2667⟩,⟨Z3568,(R Z7626 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R (R (R Z7793 u46 46) u64 64) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1123 u85 85),(R Z5135 u124 124),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1981,Z5826,Z1981,Z1981⟩,⟨Z2878,Z7123,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z377 68),Z4187,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1328,(R Z5364 u103 103),Z1328,Z1328⟩,⟨Z2225,Z6074,Z2225,Z2225⟩,⟨(R u57 Z3011 57),(R Z7284 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4509,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1511 32),Z5480,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2486,Z6602,Z2486,Z2486⟩,⟨Z3331,(R (R Z7464 u46 46) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z901,Z4686,Z901,Z901⟩,⟨Z1787,(R Z5702 u124 124),Z1787,Z1787⟩,⟨Z2693,(R (R Z6913 u46 46) u110 110),Z2693,Z2693⟩,⟨Z3641,(R (R Z7656 u46 46) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3874,(R (R Z7831 u47 47) u64 64),(R u68 Z167 68)⟩,⟨(R u87 (R Z1179 u85 85) 87),Z5163,(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨Z2047,Z5842,Z2047,Z2047⟩,⟨Z2903,Z7179,Z2903,Z2903⟩⟩,⟨⟨Z436,Z4294,Z436,Z436⟩,⟨Z1362,Z5393,Z1362,Z1362⟩,⟨(R u42 Z2246 42),Z6206,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3075 u64 64),(R (R Z7349 u46 46) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4546 u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5497,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6694 u46 46) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,(R (R (R Z7485 u46 46) u64 64) u110 110),Z3382,Z3382⟩⟩,⟨⟨(R u87 Z956 87),(R Z4712 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1831 4),(R (R Z5735 u103 103) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),(R Z6943 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3708,Z7689,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7724 u47 47),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R Z5077 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R Z5793 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),Z7003,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4130,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1265 121),Z5183,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),Z5864,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),(R (R Z7234 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4346,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1393,(R Z5415 u124 124),Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u47 47),Z6374,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7423,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4628,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5673,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2623,(R (R Z6802 u46 46) u110 110),Z2623,Z2623⟩,⟨Z3500,(R (R (R Z7561 u46 46) u47 47) u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,(R Z7760 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1097,Z5097,Z1097,Z1097⟩,⟨(R Z1950 u46 46),(R Z5814 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2809 53),(R Z7052 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4170,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R Z5324 u124 124),Z1300,Z1300⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R (R Z7261 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4480,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5459 u103 103),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6514,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3263 u125 125),(R Z7443 u64 64),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z864,(R Z4664 u124 124),Z864,Z864⟩,⟨Z1744,Z5689,Z1744,Z1744⟩,⟨Z2674,Z6886,Z2674,Z2674⟩,⟨Z3575,Z7634,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3841,(R Z7807 u64 64),(R u4 Z152 4)⟩,⟨(R Z1127 u85 85),(R Z5140 u103 103),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R Z2001 u47 47),Z5830,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2885 u64 64),(R (R Z7133 u46 46) u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4266,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R Z5369 u103 103),Z1336,Z1336⟩,⟨Z2233,(R Z6090 u47 47),Z2233,Z2233⟩,⟨(R u57 Z3015 57),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4520 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1525 u14 14) u29 29),Z5484,(R (R Z1525 u14 14) u29 29),(R (R Z1525 u14 14) u29 29)⟩,⟨Z2490,(R Z6642 u47 47),Z2490,Z2490⟩,⟨Z3339,(R (R Z7470 u46 46) u110 110),Z3339,Z3339⟩⟩,⟨⟨Z914,Z4694,Z914,Z914⟩,⟨Z1799,(R Z5706 u124 124),Z1799,Z1799⟩,⟨Z2705,Z6921,Z2705,Z2705⟩,⟨Z3649,(R Z7666 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3878,(R Z7836 u64 64),(R u68 Z171 68)⟩,⟨(R u32 Z1196 32),Z5167,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2056,(R Z5847 u124 124),Z2056,Z2056⟩,⟨Z2907,(R Z7187 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z461 u14 14),(R Z4302 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1367,Z5397,Z1367,Z1367⟩,⟨(R u42 Z2253 42),Z6226,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4552 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u93 (R u87 Z1590 87) 93),Z5501,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6716,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,Z7512,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z973 4),Z4716,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R (R Z5740 u103 103) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R (R Z6967 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3715,(R Z7694 u47 47),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R (R (R Z7729 u46 46) u64 64) u110 110),(R u65 Z25 65)⟩,⟨Z1018,Z5082,Z1018,Z1018⟩,⟨(R u117 Z1903 117),Z5798,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2781 117),(R (R Z7012 u46 46) u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4144,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5188,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2126 121),(R Z5869 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z7239,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4353,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1401 32),Z5446,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2334,Z6402,Z2334,Z2334⟩,⟨(R Z3237 u47 47),(R (R Z7430 u46 46) u110 110),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 Z799 78),Z4636,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),(R Z5677 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,(R Z6836 u47 47),Z2648,Z2648⟩,⟨Z3527,(R Z7585 u47 47),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R (R Z7767 u47 47) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1101,Z5101,Z1101,Z1101⟩,⟨Z1966,Z5818,Z1966,Z1966⟩,⟨(R u117 Z2833 117),(R (R Z7078 u46 46) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4176,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1311,Z5354,Z1311,Z1311⟩,⟨(R Z2212 u47 47),Z6034,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2981 121),Z7273,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4498,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u93 Z1479 93),(R Z5463 u103 103),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6519 u46 46) u110 110),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3304,(R Z7450 u47 47),Z3304,Z3304⟩⟩,⟨⟨Z885,Z4672,Z885,Z885⟩,⟨(R Z1762 u106 106),Z5693,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2679,Z6902,Z2679,Z2679⟩,⟨Z3614,Z7641,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3860,(R (R (R Z7814 u46 46) u64 64) u110 110),(R u68 Z159 68)⟩,⟨(R u87 Z1164 87),(R (R Z5145 u103 103) u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2031,Z5834,Z2031,Z2031⟩,⟨Z2895,(R Z7160 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z415 65),Z4280,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,Z5382,Z1340,Z1340⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨(R u121 Z3039 121),Z7296,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4532 u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5488,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2500,(R Z6670 u64 64),Z2500,Z2500⟩,⟨Z3353,(R (R Z7475 u46 46) u110 110),Z3353,Z3353⟩⟩,⟨⟨(R Z938 u23 23),(R Z4700 u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1815,(R Z5723 u103 103),Z1815,Z1815⟩,⟨(R Z2716 u124 124),(R Z6929 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3675,(R Z7675 u47 47),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3882,(R (R Z7841 u47 47) u64 64),(R u1 Z176 1)⟩,⟨(R u87 Z1212 87),Z5171,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2073,(R Z5851 u124 124),Z2073,Z2073⟩,⟨Z2911,Z7193,Z2911,Z2911⟩⟩,⟨⟨Z493,Z4307,Z493,Z493⟩,⟨Z1373,Z5402,Z1373,Z1373⟩,⟨(R u42 Z2258 42),Z6298,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3180 u64 64),(R Z7389 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4598,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1607 32),(R Z5506 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2576,Z6737,Z2576,Z2576⟩,⟨Z3460,Z7522,Z3460,Z3460⟩⟩,⟨⟨(R u4 Z982 4),(R Z4722 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R Z5745 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R Z6981 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3721,(R (R Z7701 u46 46) u110 110),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3782,Z7735,(R u65 Z29 65)⟩,⟨Z1077,Z5086,Z1077,Z1077⟩,⟨(R u117 Z1917 117),(R Z5804 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2785 117),(R Z7026 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4156,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5192,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u42 Z2140 42),Z5954,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2947 57),Z7243,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4358 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1412 32),Z5450,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6442,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3246,Z7435,Z3246,Z3246⟩⟩,⟨⟨(R u1 Z817 1),Z4644,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5681,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,(R Z6855 u64 64),Z2662,Z2662⟩,⟨Z3550,(R Z7617 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R Z7788 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1116,Z5131,Z1116,Z1116⟩,⟨Z1973,Z5822,Z1973,Z1973⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7106 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4182,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1320,Z5359,Z1320,Z1320⟩,⟨Z2219,Z6050,Z2219,Z2219⟩,⟨(R u57 Z3001 57),Z7278,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4503 u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R u93 (R Z1497 u85 85) 93) u125 125),Z5476,(R (R u93 (R Z1497 u85 85) 93) u125 125),(R (R u93 (R Z1497 u85 85) 93) u125 125)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6546,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7457 u46 46) u110 110),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z892,Z4678,Z892,Z892⟩,⟨Z1771,Z5698,Z1771,Z1771⟩,⟨Z2684,Z6908,Z2684,Z2684⟩,⟨Z3619,(R (R Z7648 u46 46) u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3864,(R Z7824 u47 47),(R u68 Z163 68)⟩,⟨(R u87 Z1175 87),Z5158,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2035,Z5838,Z2035,Z2035⟩,⟨Z2899,(R (R (R Z7169 u46 46) u64 64) u110 110),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z427 65),Z4289,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,Z5389,Z1349,Z1349⟩,⟨Z2242,Z6174,Z2242,Z2242⟩,⟨Z3062,(R Z7304 u47 47),Z3062,Z3062⟩⟩,⟨⟨(R u78 Z692 78),(R Z4538 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1544,Z5493,Z1544,Z1544⟩,⟨(R Z2504 u110 110),Z6682,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3372,(R Z7480 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u87 Z948 87),Z4705,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1822 4),(R Z5728 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),Z6937,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3686,(R (R Z7683 u46 46) u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3886,(R (R Z7847 u47 47) u64 64),(R u65 Z206 65)⟩,⟨(R Z1234 u96 96),(R Z5175 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2079 u103 103),Z5855,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2921 57),(R (R Z7198 u46 46) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4311,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1379,Z5407,Z1379,Z1379⟩,⟨(R (R Z2289 u106 106) u124 124),Z6322,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3195,(R (R Z7396 u47 47) u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z722 15),(R Z4612 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1612 32),(R Z5655 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2600,(R Z6761 u47 47),Z2600,Z2600⟩,⟨Z3467,(R Z7538 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u4 Z989 4),(R Z4727 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z5749 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,Z6985,Z2753,Z2753⟩,⟨Z3735,(R (R Z7708 u46 46) u110 110),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36453 ok36453)
