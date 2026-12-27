import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s27172 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123151745400837) (lf 90117) (lf 90117)) (node (lf 131404458762415) (lf 1144050653250650164) (lf 131404458762415) (lf 131404458762415)) (node (lf 135804250415303) (lf 1022425978070679588) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360888) (lf 7231970441589584003104) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13758472331) (lf 119857371365428) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550665754) (lf 8412697194487219961932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345441489) (lf 6051207673089068548108) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326223) (lf 846773493143404592) (lf 3326223) (lf 3326223))) (node (node (lf 102815008776331) (lf 126454441312358) (lf 102815008776331) (lf 102815008776331)) (node (lf 15369609413) (lf 1026938370301657174) (lf 15369609413) (lf 15369609413)) (node (lf 9150634525732254580904) (lf 720654011879129102) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260753) (lf 7969930297422576746566) (lf 3260753) (lf 3260753))) (node (node (lf 15503581351) (lf 9298185929530488422446) (lf 15503581351) (lf 15503581351)) (node (lf 936861435992506508) (lf 1022405085738827788) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958515) (lf 7674737329858134196246) (lf 958515) (lf 958515)) (lf 95668115922990))) (node (node (node (lf 106663500660870) (lf 1144031962157006934) (lf 106663500660870) (lf 106663500660870)) (node (lf 11879702673) (lf 1116994970222968890) (lf 11879702673) (lf 11879702673)) (node (lf 14564384969) (lf 1044959919931719728) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 8560226086891635212320) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 783705509597364358) (lf 1116994972773449786) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16980091067) (lf 9371981929517390020684) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 7674566187574735667212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 1153035865627951152) (lf 3195173) (lf 3195173))) (node (node (lf 88521357582479) (lf 1116988373152989230) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 9371954915616207143002) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 7969885230639977381902) (lf 2056429) (lf 2056429)) (lf 3277151)) (node (node (lf 15637749927) (lf 1116994970222805044) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434573) (lf 1022405085873045518) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 7231916395095520575514) (lf 2023603) (lf 2023603)) (lf 136350046027781))) (node (node (node (lf 598033) (lf 1135030260460388448) (lf 598033) (lf 598033)) (node (lf 12416606359) (lf 8486511182484352008250) (lf 12416606359) (lf 12416606359)) (node (lf 53332555817037) (lf 140752723623998) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153061709118554302) (lf 7674692301558441803812) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14026940559) (lf 125354929586254) (lf 14026940559) (lf 14026940559)) (node (lf 140200551768223) (lf 1035947767908483150) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798886) (lf 7231952416195958210572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277113) (lf 7674737348549831868472) (lf 3277113) (lf 3277113))) (node (node (lf 1297089471455625232) (lf 918829989012013102) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270277) (lf 1035951067114553440) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 6936696430122569564182) (lf 8389501029) (lf 8389501029)) (lf 3506539)) (node (node (lf 11745452195) (lf 7516831796) (lf 11745452195) (lf 11745452195)) (node (lf 1008921229187940496) (lf 1022425977131155478) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712114405) (lf 1153049058291286042) (lf 16712114405) (lf 16712114405)) (lf 123151745187847))) (node (node (node (lf 5033385995) (lf 837765198806204462) (lf 5033385995) (lf 5033385995)) (node (lf 1107989973884518550) (lf 1008918473160114252) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8523571279) (lf 140752723771472) (lf 8523571279) (lf 8523571279)) (node (lf 3178761) (lf 1153022670817132582) (lf 3178761) (lf 3178761))) (node (node (lf 2214797335) (lf 1035947771666677850) (lf 2214797335) (lf 2214797335)) (node (lf 1597507) (lf 136347495825486) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 5903633721598635327502) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260741) (lf 1153030368875036732) (lf 3260741) (lf 3260741))) (node (node (lf 88255274414891845003001860) (lf 9150548926545760272430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132727140427) (lf 9298276031209849946212) (lf 51132727140427) (lf 51132727140427)) (node (lf 8523735087) (lf 7674638250666331865110) (lf 8523735087) (lf 8523735087)) (lf 3449251)) (node (node (lf 846773498378748044) (lf 1144034160575987764) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14698569923) (lf 1022408385615937568) (lf 14698569923) (lf 14698569923)) (node (lf 2089207) (lf 6936768493214165762080) (lf 2089207) (lf 2089207)) (lf 1008918473160097799)))) (node (node (node (node (lf 155659) (lf 126450682937351) (lf 155659) (lf 155659)) (node (lf 7010555477762724118670) (lf 8043699252721969889338) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1108004270019068102) (lf 1022413883576811558) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854496202495295672) (lf 1153024869437767712) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1679501) (lf 10604118068) (lf 1679501) (lf 1679501)) (node (lf 105015911276699) (lf 8412724216084984234060) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589619408) (lf 7674521151578461880332) (lf 140752589619408) (lf 140752589619408)) (node (lf 3277079) (lf 8560145030894435418160) (lf 3277079) (lf 3277079))) (node (node (lf 12684894363) (lf 136350046027888) (lf 12684894363) (lf 12684894363)) (node (lf 56630687948871) (lf 9150621006130030886998) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 7305658328797149446158) (lf 893027) (lf 893027)) (node (lf 3227993) (lf 1153040265150922822) (lf 3227993) (lf 3227993))) (node (node (lf 3288670247) (lf 9371981913024715604014) (lf 3288670247) (lf 3288670247)) (node (lf 1062963875027648652) (lf 1022418279878557708) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811091) (lf 1153035863883120662) (lf 811091) (lf 811091)) (lf 112160789856261))) (node (node (node (lf 1105927) (lf 1035947767908483077) (lf 1105927) (lf 1105927)) (node (lf 3959840803) (lf 8265105217603160948794) (lf 3959840803) (lf 3959840803)) (node (lf 15101272265) (lf 1022424879901212728) (lf 15101272265) (lf 15101272265)) (node (lf 1153060609606975724) (lf 1044923081460252704) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214731791) (lf 963882481047224396) (lf 2214731791) (lf 2214731791)) (node (lf 8523341883) (lf 9298276018015710412876) (lf 8523341883) (lf 8523341883)) (node (lf 107598678058756990325784612) (lf 6789140486433576091660) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162407) (lf 7010609525898806263864) (lf 3162407) (lf 3162407))) (node (node (lf 105014032031895) (lf 7896044228741662457902) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047028807) (lf 9150621008329054142554) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 936826793993306126) (lf 2056431) (lf 2056431)) (lf 3375461)) (node (node (lf 12416589993) (lf 963882476215304244) (lf 12416589993) (lf 12416589993)) (node (lf 62127843434513) (lf 1022418280012775438) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859795) (lf 7231952423892539605018) (lf 1859795) (lf 1859795)) (lf 139648581034110))) (node (node (node (lf 79791760605869320014184452) (lf 1035953267681312868) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416508055) (lf 9371954898024021098554) (lf 12416508055) (lf 12416508055)) (node (lf 1567305453124927564) (lf 124807723843652) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 141304358969569) (lf 882795693092667428) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11879587985) (lf 138549069316174) (lf 11879587985) (lf 11879587985)) (node (lf 4228358177) (lf 1144034160575987790) (lf 4228358177) (lf 4228358177)) (node (lf 131407143297191) (lf 8560117989505461846028) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440955) (lf 1153035866164822072) (lf 3440955) (lf 3440955))) (node (node (lf 123156108132496) (lf 963865983540903982) (lf 123156108132496) (lf 123156108132496)) (node (lf 15638143177) (lf 1117015860944175200) (lf 15638143177) (lf 15638143177)) (node (lf 1941733) (lf 720658409925640214) (lf 1941733) (lf 1941733)) (lf 3441009)) (node (node (lf 12550758539) (lf 981902372551442484) (lf 12550758539) (lf 12550758539)) (node (lf 1008921229187940496) (lf 137998776369174) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523817079) (lf 6936714450018637217824) (lf 8523817079) (lf 8523817079)) (lf 126450682724357))) (node (node (node (lf 11476787339) (lf 981880386882322478) (lf 11476787339) (lf 11476787339)) (node (lf 8120639541) (lf 1117004865827618892) (lf 8120639541) (lf 8120639541)) (node (lf 1576329145255411790) (lf 138003205554264) (lf 1576329145255411790) (lf 1576329145255411790)) (node (lf 3293449) (lf 7674737338654227218470) (lf 3293449) (lf 3293449))) (node (node (lf 5972959257) (lf 1144034162723766362) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 1144050653250650190) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 7305586271203111387150) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211591) (lf 1153040264479834172) (lf 3211591) (lf 3211591))) (node (node (lf 125355601207458) (lf 8486484154289517969454) (lf 125355601207458) (lf 125355601207458)) (node (lf 51132727140365) (lf 1135033558256975974) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718383) (lf 7231952421693516349462) (lf 17114718383) (lf 17114718383)) (lf 3391869)) (node (node (lf 1062952877562298508) (lf 1117015860944044084) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 16443449541) (lf 1022421579755667488) (lf 16443449541) (lf 16443449541)) (node (lf 2039929) (lf 7674638256163890004000) (lf 2039929) (lf 2039929)) (lf 1035940073541779532)))) (node (node (node (node (lf 548899) (lf 139646433083397) (lf 548899) (lf 548899)) (node (lf 8781505959783715618958) (lf 9298077849736501100602) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270018969750) (lf 124805710577702) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007675) (lf 7305793446681575456800) (lf 1007675) (lf 1007675))) (node (node (lf 81605370723237347941498886) (lf 918836589168787514) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9224218816401005428890) (lf 9371954907919625748556) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214162190496) (lf 7231817308207136849932) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195163) (lf 882802290162434096) (lf 3195163) (lf 3195163))) (node (node (lf 1319053) (lf 1144050655398183032) (lf 1319053) (lf 1319053)) (node (lf 127007083520195) (lf 1135024762163953750) (lf 127007083520195) (lf 127007083520195)) (node (lf 909411) (lf 7231952417295469838350) (lf 909411) (lf 909411)) (node (lf 3359067) (lf 1044949469739319376) (lf 3359067) (lf 3359067))) (node (node (lf 3825541157) (lf 9372062977818008420398) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 1022425976460066828) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023669) (lf 6493974574551758274586) (lf 2023669) (lf 2023669)) (lf 117658348478550))) (node (node (node (lf 581639) (lf 119855828041818) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 9298122885732774887482) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 140752723574840) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 6936768495413189017636) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3288473613) (lf 1035940075085283404) (lf 3288473613) (lf 3288473613)) (node (lf 12819325087) (lf 1008923970718318670) (lf 12819325087) (lf 12819325087)) (node (lf 128108474179749) (lf 7674593209172499939340) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408175) (lf 1153024871048380472) (lf 3408175) (lf 3408175))) (node (node (lf 720663361889681550) (lf 837765195719196718) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5973352521) (lf 1144034160576168026) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 140747018567694) (lf 1859755) (lf 1859755)) (lf 3359079)) (node (node (lf 1400875) (lf 112157702848564) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 1022431474152505358) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 846761398515499034) (lf 2007157) (lf 2007157)) (lf 981880385338818606))) (node (node (node (lf 1384593) (lf 126452897808486) (lf 1384593) (lf 1384593)) (node (lf 12013854871) (lf 9371981919621785370682) (lf 12013854871) (lf 12013854871)) (node (lf 6510305367) (lf 1022435875957178438) (lf 6510305367) (lf 6510305367)) (node (lf 141304291885280) (lf 1153035864822644772) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 5570256915) (lf 1026938373388664918) (lf 5570256915) (lf 5570256915)) (node (lf 4094107697) (lf 1144037459110920270) (lf 4094107697) (lf 4094107697)) (node (lf 9076843046387410583718) (lf 882782498953134092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375425) (lf 7231979464182001549372) (lf 3375425) (lf 3375425))) (node (node (lf 11476967587) (lf 95665028448302) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 9372063005305799114848) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 7674584207470803320854) (lf 7584211047) (lf 7584211047)) (lf 3359091)) (node (node (lf 12684976269) (lf 1135024762163740724) (lf 12684976269) (lf 12684976269)) (node (lf 5839151123) (lf 1130506870898262042) (lf 5839151123) (lf 5839151123)) (node (lf 8523800663) (lf 738678305993293856) (lf 8523800663) (lf 8523800663)) (lf 918836583665713157))) (node (node (node (lf 7453250302387237781643) (lf 95668115734574) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711622825) (lf 8265105227498765598796) (lf 16711622825) (lf 16711622825)) (node (lf 6510321697) (lf 127558583386204) (lf 6510321697) (lf 6510321697)) (node (lf 3244301) (lf 7010591507102250238000) (lf 3244301) (lf 3244301))) (node (node (lf 1270064576834265106) (lf 1117015863494377568) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 11953832472922519257092) (lf 981902374027870294) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835916005) (lf 6051252710184853962766) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375437) (lf 1153035866567475262) (lf 3375437) (lf 3375437))) (node (node (lf 10847144904496058220550) (lf 9371927869829187059758) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947084) (lf 9372081023002843512934) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992464) (lf 8560117995003019984918) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539325)) (node (node (lf 34637770711055) (lf 1117018059967332404) (lf 34637770711055) (lf 34637770711055)) (node (lf 134154915823812) (lf 1022435873407041568) (lf 134154915823812) (lf 134154915823812)) (node (lf 13872496543863466033208) (lf 6936804522011184791584) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 1117004866834595916)))) (node (node (node (node (lf 1597575) (lf 1008923973335646294) (lf 1597575) (lf 1597575)) (node (lf 7583703081) (lf 1008908577555464250) (lf 7583703081) (lf 7583703081)) (node (lf 12691792317210438467608) (lf 1022420481317765168) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056379) (lf 7674737335355692335136) (lf 2056379) (lf 2056379))) (node (node (lf 96217938927759) (lf 1008908581716361274) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107771) (lf 9298185946023162839116) (lf 8389107771) (lf 8389107771)) (node (lf 1892579) (lf 6493974566855176880140) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 8560181059691454447664) (lf 3211553) (lf 3211553))) (node (node (lf 103364831690892) (lf 95662746533934) (lf 103364831690892) (lf 103364831690892)) (node (lf 1035937878814244998) (lf 9372081014206750490710) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 614443) (lf 7674692289463813898254) (lf 614443) (lf 614443)) (node (lf 3277149) (lf 140753058463836) (lf 3277149) (lf 3277149))) (node (node (lf 7046897705) (lf 981886979388424244) (lf 7046897705) (lf 7046897705)) (node (lf 100949364581849158054887438) (lf 137998105280524) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007219) (lf 7674566195271317061658) (lf 2007219) (lf 2007219)) (lf 123155906617440))) (node (node (node (lf 1630343) (lf 1144034161180262490) (lf 1630343) (lf 1630343)) (node (lf 11363716799950966136882) (lf 981886980865081402) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 137453652033690) (lf 138001326506044) (lf 137453652033690) (lf 137453652033690)) (node (lf 141304358887615) (lf 7674674287159932289060) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5436219409) (lf 1144026466142371916) (lf 5436219409) (lf 5436219409)) (node (lf 140200551866527) (lf 1135024762163740750) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074083391570215076) (lf 7305703363693911605260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 7305793459875714990136) (lf 3391797) (lf 3391797))) (node (node (lf 855771350710796430) (lf 918829986730311726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14027399367) (lf 8486529217773582450784) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 6051252714582900473878) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3211625)) (node (node (lf 1433771) (lf 119852807864372) (lf 1433771) (lf 1433771)) (node (lf 101553901350691461164236816) (lf 140752723230734) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389566565) (lf 8560172040397571784730) (lf 8389566565) (lf 8389566565)) (lf 1144009971924451374))) (node (node (node (lf 1138699) (lf 139647037456496) (lf 1138699) (lf 1138699)) (node (lf 1107989974287270054) (lf 9298276008120105762874) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8523620439) (lf 1022435876628267088) (lf 8523620439) (lf 8523620439)) (node (lf 3293443) (lf 1153018272770555942) (lf 3293443) (lf 3293443))) (node (node (lf 1252047977019793414) (lf 1135024764445753430) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1441185969646010416) (lf 126451354222670) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66527500755045) (lf 1153035863212032012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 8560172059089269456956) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 8043744282121173909550) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 9371981942711529554020) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 7674593214670058078230) (lf 8523735143) (lf 8523735143)) (lf 3252619)) (node (node (lf 15906349233) (lf 1035947767908483124) (lf 15906349233) (lf 15906349233)) (node (lf 1794259) (lf 124804905271322) (lf 1794259) (lf 1794259)) (node (lf 16712130775) (lf 7674593220167616217120) (lf 16712130775) (lf 16712130775)) (lf 963882476215304197))) (node (node (node (lf 1207006482449645572) (lf 102265185058868) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34638710399003) (lf 9150548943038434689100) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555800657) (lf 5534662810227242549260) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211535) (lf 8560118009296671146032) (lf 3211535) (lf 3211535))) (node (node (lf 14698143899) (lf 125354929684580) (lf 14698143899) (lf 14698143899)) (node (lf 13758931139) (lf 8486511197877514797142) (lf 13758931139) (lf 13758931139)) (node (lf 136904835899561) (lf 6936696425724523053070) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490127) (lf 1153035866970128452) (lf 3490127) (lf 3490127))) (node (node (lf 127005338443943) (lf 9298167915131978907694) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306155323589) (lf 9372081032898448162936) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312604388730732592) (lf 1153024868766679062) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3441023)) (node (node (lf 97318524510351) (lf 1144040757645852724) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 140752723378208) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185273) (lf 828750298540867616) (lf 141303956185273) (lf 141303956185273)) (lf 117656804573262))))) (node (node (node (node (node (lf 155653) (lf 123151745400839) (lf 155653) (lf 155653)) (node (lf 131403519221903) (lf 1144052852273938484) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441649815) (lf 1022435873675477028) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 7674692299359418548256) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187981) (lf 123155906297908) (lf 1187981) (lf 1187981)) (node (lf 94905178124558541550600218) (lf 8486484170782192386124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622460577) (lf 6493929530858903093260) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 8560136023695180660784) (lf 3162391) (lf 3162391))) (node (node (lf 981886983952621706) (lf 1117019162029260902) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1026932878649893058) (lf 9150611998930776129622) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1117020816129196200) (lf 8560009904213916385294) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342673) (lf 936857580318883910) (lf 3342673) (lf 3342673))) (node (node (lf 8486285992611741450374) (lf 9371972905825460846638) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707800064226900869260) (lf 1022407284762116108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 1153030366324899862) (lf 974947) (lf 974947)) (lf 10603626501))) (node (node (node (lf 106501) (lf 1008926169741606917) (lf 106501) (lf 106501)) (node (lf 97318457376912) (lf 1135009369000886330) (lf 97318457376912) (lf 97318457376912)) (node (lf 16711885015) (lf 140752723509296) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675216444) (lf 1153035864554209312) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 783713206245908614) (lf 1135009371282964538) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 2072765) (lf 1117004865827897420) (lf 2072765) (lf 2072765)) (node (lf 107598678076773038304280644) (lf 720652912367501324) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 1153040263674527792) (lf 3227941) (lf 3227941))) (node (node (lf 105014166282391) (lf 1135002771930906670) (lf 105014166282391) (lf 105014166282391)) (node (lf 4899528773) (lf 8486529214475047567450) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 891790797719519246) (lf 1941707) (lf 1941707)) (lf 3318163)) (node (node (lf 11879653541) (lf 1135009369000722484) (lf 11879653541) (lf 11879653541)) (node (lf 44535523155985) (lf 1022407284896333838) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056419) (lf 7674638252865355120666) (lf 2056419) (lf 2056419)) (lf 136350046150776))) (node (node (node (lf 335897) (lf 1144037459110920199) (lf 335897) (lf 335897)) (node (lf 12819308711) (lf 1008908578629353530) (lf 12819308711) (lf 12819308711)) (node (lf 68725987057755) (lf 1022425980218163268) (lf 68725987057755) (lf 68725987057755)) (node (lf 1148555360443678910) (lf 846766896073637924) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805715085) (lf 126454441230414) (lf 10805715085) (lf 10805715085)) (node (lf 1144019321196232862) (lf 119854284357710) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563297027211302) (lf 7305739392490930634764) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 7969885253729721565240) (lf 3309881) (lf 3309881))) (node (node (lf 10805829777) (lf 9150503890549486485550) (lf 10805829777) (lf 10805829777)) (node (lf 15638012101) (lf 9150621011627589025888) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 7231844335302459260950) (lf 8389501005) (lf 8389501005)) (lf 3285391)) (node (node (lf 12550791339) (lf 136347495546932) (lf 12550791339) (lf 12550791339)) (node (lf 114912656949392) (lf 1022431474689376278) (lf 114912656949392) (lf 114912656949392)) (node (lf 2040053) (lf 6125057710773940551712) (lf 2040053) (lf 2040053)) (lf 123154362794036))) (node (node (node (lf 9597722763) (lf 918829992099020846) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 1026932871938031692) (lf 1515577) (lf 1515577)) (node (lf 8523538511) (lf 140751448006736) (lf 8523538511) (lf 8523538511)) (node (lf 3211529) (lf 7674692302657953431590) (lf 3211529) (lf 3211529))) (node (node (lf 3825410071) (lf 119857371545690) (lf 3825410071) (lf 3825410071)) (node (lf 4765294659) (lf 138546787516494) (lf 4765294659) (lf 4765294659)) (node (lf 66527500754985) (lf 6124994650483552600078) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293509) (lf 936852082760745020) (lf 3293509) (lf 3293509))) (node (node (lf 11342749859) (lf 9298122879135705120814) (lf 11342749859) (lf 11342749859)) (node (lf 51132727140421) (lf 9372063007504822370404) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 8560081966206000955414) (lf 7449731119) (lf 7449731119)) (lf 3187075)) (node (node (lf 1062952877965000868) (lf 1026943867054456884) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14564352197) (lf 1022413883174158368) (lf 14564352197) (lf 14564352197)) (node (lf 16577781975) (lf 7010555469509138186272) (lf 16577781975) (lf 16577781975)) (lf 1008918475777507404)))) (node (node (node (node (lf 548875) (lf 126452897726542) (lf 548875) (lf 548875)) (node (lf 8781505959783715651750) (lf 8265060181606887161914) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 972895731106496662) (lf 1022424878693253158) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1024123) (lf 7674701306558673305632) (lf 1024123) (lf 1024123))) (node (node (lf 1171471) (lf 136350046027828) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 8486511192379956658252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709555343520) (lf 675616916093714444) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293463) (lf 1153025970023153712) (lf 3293463) (lf 3293463))) (node (node (lf 1269901) (lf 138549069316208) (lf 1269901) (lf 1269901)) (node (lf 98530627489893313900199942) (lf 9298194958719975735382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007725) (lf 7674593210272011567118) (lf 1007725) (lf 1007725)) (node (lf 3277145) (lf 140750776664134) (lf 3277145) (lf 3277145))) (node (node (lf 3825541159) (lf 1116988373153480750) (lf 3825541159) (lf 3825541159)) (node (lf 5436465227) (lf 1022420478901846028) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 140747555438614) (lf 811059) (lf 811059)) (lf 10603839493))) (node (node (node (lf 122887) (lf 1035947770123173978) (lf 122887) (lf 122887)) (node (lf 3959840787) (lf 8486466146488078221370) (lf 3959840787) (lf 3959840787)) (node (lf 16711950553) (lf 1022435875017654328) (lf 16711950553) (lf 16711950553)) (node (lf 9445872513900345131196) (lf 140748226527264) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3288473615) (lf 981896879556739148) (lf 3288473615) (lf 3288473615)) (node (lf 8523341871) (lf 9372062994310682837068) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 7231862344203410636812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 7231970454783723536440) (lf 3227943) (lf 3227943))) (node (node (lf 105014032031887) (lf 8043618181331607306286) (lf 105014032031887) (lf 105014032031887)) (node (lf 5436416069) (lf 9371981937213971415130) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 8560226076996030562318) (lf 1958091) (lf 1958091)) (lf 3391845)) (node (node (lf 15637815465) (lf 981896874993221684) (lf 15637815465) (lf 15637815465)) (node (lf 62127843418185) (lf 1022420479036063758) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 7674674281662374150170) (lf 1859763) (lf 1859763)) (lf 918829986595848197))) (node (node (node (lf 1187975) (lf 1144039658134208519) (lf 1187975) (lf 1187975)) (node (lf 16577405079) (lf 1026922977138868282) (lf 16577405079) (lf 16577405079)) (node (lf 1567320846489067610) (lf 1044959921273897028) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224751841) (lf 8560172045895129923620) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 14027071633) (lf 139648580960334) (lf 14027071633) (lf 14027071633)) (node (lf 4228325425) (lf 1035951066443415630) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 7674692288364302270476) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 1153040264211398712) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 981880382318821422) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1135030259722092640) (lf 1663051) (lf 1663051)) (node (lf 2072813) (lf 8560009908611962896406) (lf 2072813) (lf 2072813)) (lf 3457393)) (node (node (lf 12685025451) (lf 1008923970718318644) (lf 12685025451) (lf 12685025451)) (node (lf 1728595) (lf 140752723296278) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7231862355198526914592) (lf 8121147495) (lf 8121147495)) (lf 136347495333893))) (node (node (node (lf 13624270987) (lf 1008901984646594606) (lf 13624270987) (lf 13624270987)) (node (lf 8120639529) (lf 1135019264605536332) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 1044959922616074328) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 936839988132839462) (lf 3326217) (lf 3326217))) (node (node (lf 5973155865) (lf 1026943870946803808) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 1144052852273938510) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 7674521152677973508110) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227975) (lf 140750105575484) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 981880383795314734) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 1144040757645934694) (lf 51132458639373) (lf 51132458639373)) (node (lf 139654017630382) (lf 7674674279463350894614) (lf 139654017630382) (lf 139654017630382)) (lf 3416479)) (node (node (lf 1062952877964951692) (lf 1135030259721961524) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1777861) (lf 1022424878290599968) (lf 1777861) (lf 1777861)) (node (lf 66527500640313) (lf 792721501521838112) (lf 66527500640313) (lf 66527500640313)) (lf 112157702848519)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433083399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 9371864826031473524794) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108003719927611542) (lf 1044959919260631078) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072827) (lf 7674728328156437577760) (lf 2072827) (lf 2072827))) (node (node (lf 9961593105863934074886) (lf 102265185222714) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9224227823600260169882) (lf 8486529206778466173004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 7674539165976971395084) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 8560172052492199690288) (lf 3244315) (lf 3244315))) (node (node (lf 1548449) (lf 1144052854421438588) (lf 1548449) (lf 1548449)) (node (lf 127008023060679) (lf 1144031961552912470) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 7674674275065304383502) (lf 909355) (lf 909355)) (node (lf 3178845) (lf 140751447752784) (lf 3178845) (lf 3178845))) (node (node (lf 7046766629) (lf 9372080992216517935150) (lf 7046766629) (lf 7046766629)) (node (lf 7449747535) (lf 1022431474018287628) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 6789122479731647971354) (lf 2056437) (lf 2056437)) (lf 119857371365381))) (node (node (node (lf 1171591) (lf 1135026961925505114) (lf 1171591) (lf 1171591)) (node (lf 31339638579237) (lf 9371909862027747311674) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241869851) (lf 1022424880169648188) (lf 6241869851) (lf 6241869851)) (node (lf 2089087) (lf 8560081973902582349860) (lf 2089087) (lf 2089087))) (node (node (lf 5435957261) (lf 112160790151244) (lf 5435957261) (lf 5435957261)) (node (lf 17114325179) (lf 1035945568885194830) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 6789194529629104635916) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457327) (lf 7674701319752812838968) (lf 3457327) (lf 3457327))) (node (node (lf 855771900802187414) (lf 9150422825756193669166) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 7047094345) (lf 9298276025712291807322) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 1153049057485979662) (lf 2056395) (lf 2056395)) (lf 3408231)) (node (node (lf 3959808043) (lf 1117004865827602484) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192721) (lf 1022435872199081998) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389599349) (lf 1153024869035114522) (lf 8389599349) (lf 8389599349)) (lf 1035923578652311557))) (node (node (node (lf 1646737) (lf 1135033558256893957) (lf 1646737) (lf 1646737)) (node (lf 12819161239) (lf 1116994970223247418) (lf 12819161239) (lf 12819161239)) (node (lf 6510305359) (lf 124807858061382) (lf 6510305359) (lf 6510305359)) (node (lf 141304291852512) (lf 1044925280483508260) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 1237015) (lf 1035945572643422294) (lf 1237015) (lf 1237015)) (node (lf 4094107681) (lf 125351842578510) (lf 4094107681) (lf 4094107681)) (node (lf 9076870067985174806694) (lf 8560172032700990390284) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408193) (lf 1153025970828460092) (lf 3408193) (lf 3408193))) (node (node (lf 12013838499) (lf 1116988373153202222) (lf 12013838499) (lf 12013838499)) (node (lf 13758980291) (lf 9372081019704308629600) (lf 13758980291) (lf 13758980291)) (node (lf 8523751535) (lf 738672808435154966) (lf 8523751535) (lf 8523751535)) (lf 3391859)) (node (node (lf 12685025445) (lf 1144031961552699444) (lf 12685025445) (lf 12685025445)) (node (lf 6107586627) (lf 1022424877887946778) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 8560027928508030550048) (lf 7986798679) (lf 7986798679)) (lf 112155421147141))) (node (node (node (lf 1155085) (lf 1116988375703683118) (lf 1155085) (lf 1155085)) (node (lf 16644513960) (lf 8412679180088710447180) (lf 16644513960) (lf 16644513960)) (node (lf 6510288977) (lf 17181728860) (lf 6510288977) (lf 6510288977)) (node (lf 3260685) (lf 7231952435987167510576) (lf 3260685) (lf 3260685))) (node (node (lf 1270064576834265098) (lf 1135030262003892320) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 97926681079912863791333380) (lf 9150566962934502342742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 6125039686479826386958) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391821) (lf 7674737355146901635140) (lf 3391821) (lf 3391821))) (node (node (lf 10847144907794660253702) (lf 8486511175887282241582) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100344827939107644646129676) (lf 1135043453861691504) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510992432) (lf 7231970436092025864214) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3359103)) (node (node (lf 91277957943850287122169894) (lf 1135032458745249844) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 124805307924512) (lf 1761367) (lf 1761367)) (node (lf 13872496542763149099064) (lf 7010591498306157215776) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 1135019264605519877)))) (node (node (node (node (lf 1335435) (lf 1035945571099918422) (lf 1335435) (lf 1335435)) (node (lf 7583703057) (lf 1026922976333381690) (lf 7583703057) (lf 7583703057)) (node (lf 103972048137830297584074776) (lf 1022431476434206768) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 8560181050895361425440) (lf 2072701) (lf 2072701))) (node (node (lf 96217938911371) (lf 1026922980225876026) (lf 96217938911371) (lf 96217938911371)) (node (lf 68723570860085) (lf 9371972922318135263308) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859779) (lf 6789122472035066576908) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 1153030368069730352) (lf 3244321) (lf 3244321))) (node (node (lf 88521357615255) (lf 1026916379263402030) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486466154191170060422) (lf 8412724223781565628506) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 1153024868229808142) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342685)) (node (node (lf 11342766245) (lf 1008908577555300404) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 1044959917515800588) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 7674584209669826576410) (lf 2056439) (lf 2056439)) (lf 125354929872996))) (node (node (node (lf 139271) (lf 1026943869403299936) (lf 139271) (lf 139271)) (node (lf 11363716799950764785700) (lf 9150566947541339553850) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 137453651968154) (lf 140752723607612) (lf 137453651968154) (lf 137453651968154)) (node (lf 1153061709118619886) (lf 828752497564123172) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 9731956877) (lf 117658348077134) (lf 9731956877) (lf 9731956877)) (node (lf 12819226783) (lf 1144031961552699470) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 7674638245168773726220) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 7674728341350577111096) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 7896125293534955274286) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 1026943867859796064) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 6125039690877872898070) (lf 7584194661) (lf 7584194661)) (lf 3359083)) (node (node (lf 1400995) (lf 123151745400884) (lf 1400995) (lf 1400995)) (node (lf 123709085556937) (lf 1022405086409916438) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566517) (lf 8560226083593100328986) (lf 8389566517) (lf 8389566517)) (lf 112155286732805))) (node (node (node (lf 1006739467) (lf 1144052852273938437) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974287270038) (lf 9372080998813587701818) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8523620431) (lf 124808529150032) (lf 8523620431) (lf 8523620431)) (node (lf 3416479) (lf 7231952430489609371686) (lf 3416479) (lf 3416479))) (node (node (lf 1252047976952643590) (lf 1144031963700510806) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1441185969646010400) (lf 1117019159478976590) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66528037642343) (lf 1153040261258608652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178821) (lf 1153029269363392572) (lf 3178821) (lf 3178821))) (node (node (lf 55528894308389) (lf 8265105211006091182126) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698504331) (lf 1117018059967430756) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 6789194535126662774806) (lf 7449927759) (lf 7449927759)) (lf 3375481)) (node (node (lf 15906250893) (lf 119854284357684) (lf 15906250893) (lf 15906250893)) (node (lf 1728707) (lf 137999044804634) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 8560036935707285307424) (lf 2040055) (lf 2040055)) (lf 963882476215304199))) (node (node (node (lf 1207006482650996740) (lf 112160789856308) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33539064422427) (lf 9298122895628379537484) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555800609) (lf 5903597691702104670220) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244303) (lf 1153022671488221232) (lf 3244303) (lf 3244303))) (node (node (lf 12550627467) (lf 1117018062517633124) (lf 12550627467) (lf 12550627467)) (node (lf 125907840311491) (lf 1008923971792142422) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117020816129425608) (lf 7231844330904412749838) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178833) (lf 1044942872669552708) (lf 3178833) (lf 3178833))) (node (node (lf 11745419427) (lf 9371954891426951331886) (lf 11745419427) (lf 11745419427)) (node (lf 114912724033677) (lf 1022395190134030348) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 7674728322658879438870) (lf 974965) (lf 974965)) (lf 3473791)) (node (node (lf 105015240155303) (lf 136347495825460) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839052823) (lf 140754333990944) (lf 5839052823) (lf 5839052823)) (node (lf 141303956054201) (lf 8560118000500578123808) (lf 141303956054201) (lf 141303956054201)) (lf 119852807864325))))) (node (node (node (node (node (lf 90119) (lf 123154362794062) (lf 90119) (lf 90119)) (node (lf 105015105904783) (lf 918836583800078394) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804250415255) (lf 1044959919126413348) (lf 135804250415255) (lf 135804250415255)) (node (lf 9187586568371679461560) (lf 846764697050382368) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 13758505101) (lf 125354929586228) (lf 13758505101) (lf 13758505101)) (node (lf 94905178115550791936065562) (lf 981896876469731404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 141302345441441) (lf 6789077436038792790028) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211543) (lf 1153024870511509552) (lf 3211543) (lf 3211543))) (node (node (lf 1319067) (lf 1135033560538775654) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 9371972927815693402198) (lf 1630279) (lf 1630279)) (node (lf 1117020815994978472) (lf 1153009475066789902) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3178841) (lf 8560226107782356140102) (lf 3178841) (lf 3178841))) (node (node (lf 1384489) (lf 9150620984139798331438) (lf 1384489) (lf 1384489)) (node (lf 1062963875027697804) (lf 1022408384273760268) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974931) (lf 936831192039817238) (lf 974931) (lf 974931)) (lf 10603626503))) (node (node (node (lf 303109) (lf 1008926169741606919) (lf 303109) (lf 303109)) (node (lf 1466419) (lf 1144016568389845050) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 140754334122032) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050138345532) (lf 972865486616985632) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1187857) (lf 1144016570537721914) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 1135019264605814860) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 8560009903114404757516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260709) (lf 140749300269104) (lf 3260709) (lf 3260709))) (node (node (lf 105014166282383) (lf 7527109347266800336942) (lf 105014166282383) (lf 105014166282383)) (node (lf 5436416071) (lf 1026940569324912730) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 8560181040999756775438) (lf 1941675) (lf 1941675)) (lf 3342687)) (node (node (lf 12416524453) (lf 1144016568389681204) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434569) (lf 1022408384407977998) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056403) (lf 1153018271965249562) (lf 2056403) (lf 2056403)) (lf 138549069406332))) (node (node (node (lf 598041) (lf 1144037459715145824) (lf 598041) (lf 598041)) (node (lf 12819308695) (lf 9150593969139103825978) (lf 12819308695) (lf 12819308695)) (node (lf 68725718605901) (lf 1022431477776384068) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304359002361) (lf 1153024869706203172) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11879456909) (lf 10604118094) (lf 11879456909) (lf 11879456909)) (node (lf 4228358201) (lf 1117012562409111630) (lf 4228358201) (lf 4228358201)) (node (lf 131407277777095) (lf 7674674273965792755724) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359035) (lf 936849883737489464) (lf 3359035) (lf 3359035))) (node (node (lf 15100813471) (lf 9298077843139431333934) (lf 15100813471) (lf 15100813471)) (node (lf 14564335817) (lf 9298194964217533874272) (lf 14564335817) (lf 14564335817)) (node (lf 16980484325) (lf 7305631311597431685142) (lf 16980484325) (lf 16980484325)) (lf 3375473)) (node (node (lf 11745452171) (lf 138546787237940) (lf 11745452171) (lf 11745452171)) (node (lf 123159329734800) (lf 1022435872735952918) (lf 123159329734800) (lf 123159329734800)) (node (lf 2072821) (lf 6493992592248802672672) (lf 2072821) (lf 2072821)) (lf 125351036878853))) (node (node (node (lf 10403029131) (lf 95668115456046) (lf 10403029131) (lf 10403029131)) (node (lf 3825639465) (lf 1035940071326990412) (lf 3825639465) (lf 3825639465)) (node (lf 1576312652178309198) (lf 140754334384208) (lf 1576312652178309198) (lf 1576312652178309198)) (node (lf 3227913) (lf 1153024869840420902) (lf 3227913) (lf 3227913))) (node (node (lf 5972893719) (lf 1117012564959494234) (lf 5972893719) (lf 5972893719)) (node (lf 5033730115) (lf 139646433361998) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642341) (lf 6936651389728249266190) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 8560226102284798001212) (lf 3342661) (lf 3342661))) (node (node (lf 15369281699) (lf 9371909855430677545006) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 9372081021903331885156) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 1153018271696814102) (lf 17114718439) (lf 17114718439)) (lf 3219847)) (node (node (lf 1062946280492531852) (lf 1035951066443415604) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1777875) (lf 1022418281220735008) (lf 1777875) (lf 1777875)) (node (lf 2023655) (lf 7231916398394055458848) (lf 2023655) (lf 2023655)) (lf 1026932874287022156)))) (node (node (node (node (lf 286739) (lf 9060614222) (lf 286739) (lf 286739)) (node (lf 8781442908838841073806) (lf 918836586081779770) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108004270019068054) (lf 1022425978204897318) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1040507) (lf 8560145022098342395936) (lf 1040507) (lf 1040507))) (node (node (lf 9961448974183116652550) (lf 138549069316148) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9224227824150620029082) (lf 1008918474234003532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589619360) (lf 8559964867118130970636) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326231) (lf 7305793455477668479024) (lf 3326231) (lf 3326231))) (node (node (lf 1548443) (lf 139648580960368) (lf 1548443) (lf 1548443)) (node (lf 98531217785703672605851654) (lf 9371981935014948159574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 1153018271159943182) (lf 893003) (lf 893003)) (node (lf 3293529) (lf 972891874896052304) (lf 3293529) (lf 3293529))) (node (node (lf 7046766631) (lf 1135002771931398190) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139599) (lf 1022421578413490188) (lf 44535523139599) (lf 44535523139599)) (node (lf 679987) (lf 1153049058022850582) (lf 679987) (lf 679987)) (lf 10603839495))) (node (node (node (lf 188423) (lf 119854284357637) (lf 188423) (lf 188423)) (node (lf 1532083) (lf 963872582355566650) (lf 1532083) (lf 1532083)) (node (lf 16711885001) (lf 124806918537272) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606975676) (lf 1153049058693939232) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5435957263) (lf 1008918477321011276) (lf 5435957263) (lf 5435957263)) (node (lf 69823216705583) (lf 9372081008709192351820) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132933) (lf 7674584201973245181964) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309863) (lf 7674692312553558081592) (lf 3309863) (lf 3309863))) (node (node (lf 105014031999119) (lf 8264979110216524578862) (lf 105014031999119) (lf 105014031999119)) (node (lf 5973286981) (lf 1117012562409291866) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 1153035863346249742) (lf 1958059) (lf 1958059)) (lf 3424613)) (node (node (lf 15637881001) (lf 1008918473160097844) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192781) (lf 1022424877082640398) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 7231970438291049119770) (lf 1728691) (lf 1728691)) (lf 95666571952174))) (node (node (node (lf 1384583) (lf 1144039658738401380) (lf 1384583) (lf 1384583)) (node (lf 12819259559) (lf 9298185936127558189114) (lf 12819259559) (lf 12819259559)) (node (lf 12839492374438441861196) (lf 140752723673156) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 141304291885304) (lf 936838888621211684) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 14027202705) (lf 981902377114878038) (lf 14027202705) (lf 14027202705)) (node (lf 4228325409) (lf 123152819290190) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394278) (lf 1153024868095590412) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522875) (lf 1044936275599786040) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 1008901980485697582) (lf 2617548835) (lf 2617548835)) (node (lf 5302231115) (lf 1144037459111051360) (lf 5302231115) (lf 5302231115)) (node (lf 1941709) (lf 6789140491931134230550) (lf 1941709) (lf 1941709)) (lf 3482023)) (node (node (lf 11879669901) (lf 117655261069364) (lf 11879669901) (lf 11879669901)) (node (lf 6107619411) (lf 140754333909014) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 7305649331493499338784) (lf 8121147479) (lf 8121147479)) (lf 136347495333895))) (node (node (node (lf 11476885643) (lf 1026916383156109358) (lf 11476885643) (lf 11476885643)) (node (lf 8120639513) (lf 1144026463994495052) (lf 8120639513) (lf 8120639513)) (node (lf 6510321753) (lf 140752723837016) (lf 6510321753) (lf 6510321753)) (node (lf 3178765) (lf 8560226090190170095654) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1035951070201561184) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8265123247394833252438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 675618015605342222) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260743) (lf 1153049060572987452) (lf 3260743) (lf 3260743))) (node (node (lf 10846892702916925472774) (lf 9150566940944269787182) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 100344827939109294114947140) (lf 9298276032309361573990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722499121) (lf 7969822184643240591382) (lf 62129722499121) (lf 62129722499121)) (lf 3441021)) (node (node (lf 1433647) (lf 1144037459110920244) (lf 1433647) (lf 1433647)) (node (lf 2007257) (lf 1022425977802244128) (lf 2007257) (lf 2007257)) (node (lf 13872496543863466164312) (lf 8560081971703559094304) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 112159246647372)))) (node (node (node (node (lf 1138823) (lf 139647037456462) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 963872580610670650) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 140752723427366) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 882793494069411872) (lf 2089211) (lf 2089211))) (node (node (lf 9961593105863866925062) (lf 963872585442574394) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548349) (lf 1026932872743518284) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 6051252709085342334988) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 1153029268558086192) (lf 3277083) (lf 3277083))) (node (node (lf 12684894349) (lf 837765192095268910) (lf 12684894349) (lf 12684894349)) (node (lf 127008023044291) (lf 9298276023513268551766) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 828740402936217614) (lf 811083) (lf 811083)) (node (lf 3195229) (lf 1153049061915164752) (lf 3195229) (lf 3195229))) (node (node (lf 3825606697) (lf 918836583665713204) (lf 3825606697) (lf 3825606697)) (node (lf 5436465167) (lf 1022435872064864268) (lf 5436465167) (lf 5436465167)) (node (lf 2007267) (lf 6936696432321592819738) (lf 2007267) (lf 2007267)) (lf 119857371365383))) (node (node (node (lf 1237127) (lf 1144034160575987717) (lf 1237127) (lf 1237127)) (node (lf 33538930286629) (lf 8265123232001670463546) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584816600607743361050) (lf 936852083230507068) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529086) (lf 1153018272636338212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288604689) (lf 1117004868378099788) (lf 3288604689) (lf 3288604689)) (node (lf 105015911243935) (lf 117655261069390) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229092) (lf 6936768482219049484300) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 8560145035292481929272) (lf 3309873) (lf 3309873))) (node (node (lf 855771900802187406) (lf 9297996778346138517550) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7047159881) (lf 9372063002007264231514) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 6789095455934860443670) (lf 2056363) (lf 2056363)) (lf 3424615)) (node (node (lf 3959775267) (lf 1135019264605519924) (lf 3959775267) (lf 3959775267)) (node (lf 101553310987325458780586000) (lf 124804099964942) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131109) (lf 7674728324857902694426) (lf 8121131109) (lf 8121131109)) (lf 95665028186117))) (node (node (node (lf 1646761) (lf 1135033558995271782) (lf 1646761) (lf 1646761)) (node (lf 16577454231) (lf 1135009369001164858) (lf 16577454231) (lf 16577454231)) (node (lf 8523620443) (lf 1044959921408114758) (lf 8523620443) (lf 8523620443)) (node (lf 141304157634784) (lf 6789194543922755797030) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1252013892092182534) (lf 117658348290134) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 4094042145) (lf 1117018059967332430) (lf 4094042145) (lf 4094042145)) (node (lf 1908841) (lf 1153029266142167052) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 7674728343549600366652) (lf 3473729) (lf 3473729))) (node (node (lf 12013854883) (lf 1135002771931119662) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 9150621013826612281444) (lf 14698520779) (lf 14698520779)) (node (lf 7584211023) (lf 8560027923010472411158) (lf 7584211023) (lf 7584211023)) (lf 3424627)) (node (node (lf 11879620749) (lf 1008926169741606964) (lf 11879620749) (lf 11879620749)) (node (lf 6107586579) (lf 1022425977399590938) (lf 6107586579) (lf 6107586579)) (node (lf 17114800375) (lf 1153011675298037792) (lf 17114800375) (lf 17114800375)) (lf 112155421147143))) (node (node (node (lf 1206973497100812292) (lf 1135002774213197870) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1531963) (lf 8486466156383682871372) (lf 1531963) (lf 1531963)) (node (lf 6510288929) (lf 17181925468) (lf 6510288929) (lf 6510288929)) (node (lf 3326221) (lf 7674674293757002055728) (lf 3326221) (lf 3326221))) (node (node (lf 10671579275) (lf 1144037461258649696) (lf 10671579275) (lf 10671579275)) (node (lf 11953940559313576148996) (lf 9298140915524447191126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915945) (lf 6493974567954688507918) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457357) (lf 8560181070686570725444) (lf 3457357) (lf 3457357))) (node (node (lf 11342766243) (lf 1008901981559586862) (lf 11342766243) (lf 11342766243)) (node (lf 114912724082885) (lf 1144050653250650224) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 7674692293861860409366) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3383707)) (node (node (lf 91277957943850287122169870) (lf 1144039658134208564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973401671) (lf 137999447457824) (lf 5973401671) (lf 5973401671)) (node (lf 141303956299993) (lf 7231952427191074488352) (lf 141303956299993) (lf 141303956299993)) (lf 1135019264605519879)))) (node (node (node (node (lf 1597579) (lf 117656804786262) (lf 1597579) (lf 1597579)) (node (lf 11216124826914795094032) (lf 1035930175722340410) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900407449987383320) (lf 1022435874480783408) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 68726792364093) (lf 7969930276531855818784) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6420178585566483398790) (lf 1035930179480633402) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8389107765) (lf 1035940071998275660) (lf 8389107765) (lf 8389107765)) (node (lf 1859747) (lf 7231844329804901122060) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 936845485690978352) (lf 3277089) (lf 3277089))) (node (node (lf 88521357615247) (lf 1035923578652360750) (lf 88521357615247) (lf 88521357615247)) (node (lf 1035945575462789254) (lf 1008926170815397978) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958125) (lf 882783598464761870) (lf 1958125) (lf 1958125)) (lf 3162463)) (node (node (lf 11879653543) (lf 1026922976333217844) (lf 11879653543) (lf 11879653543)) (node (lf 44535523156041) (lf 140752723214348) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023651) (lf 7674593216869081333786) (lf 2023651) (lf 2023651)) (lf 126454441500774))) (node (node (node (lf 204817) (lf 1035951068658057312) (lf 204817) (lf 204817)) (node (lf 11363716799950966136868) (lf 9298140900131284402234) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1126020317460381850) (lf 140754334220348) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445881521099734106302) (lf 8560118002699601379364) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10805715087) (lf 119857371365454) (lf 10805715087) (lf 10805715087)) (node (lf 17114325167) (lf 1008926169741606990) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 792710506405560332) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 882806688208945208) (lf 3473717) (lf 3473717))) (node (node (lf 6509830169) (lf 8043699246124900122670) (lf 6509830169) (lf 6509830169)) (node (lf 15638012103) (lf 9298185957018279116896) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 6493974572352735019030) (lf 8389533805) (lf 8389533805)) (lf 3391851)) (node (node (lf 1532075) (lf 125351037091892) (lf 1532075) (lf 1532075)) (node (lf 123709085556881) (lf 1022418280549646358) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564533) (lf 1153035864151556122) (lf 7852564533) (lf 7852564533)) (lf 112155286732807))) (node (node (node (lf 1812045835) (lf 1144052852877934716) (lf 1812045835) (lf 1812045835)) (node (lf 1107986675349635222) (lf 963882476215320652) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6107619407) (lf 1044959922079203408) (lf 6107619407) (lf 6107619407)) (node (lf 3547567) (lf 828753597075750950) (lf 3547567) (lf 3547567))) (node (node (lf 14429708439) (lf 1008926173902405722) (lf 14429708439) (lf 14429708439)) (node (lf 1441185969645944864) (lf 1135033558256894030) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 62129454243913) (lf 140746884349964) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195205) (lf 7674737350748855124028) (lf 3195205) (lf 3195205))) (node (node (lf 10773132748219717271556) (lf 8486466139891008454702) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 981896882577490058) (lf 1135032458745348196) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449927727) (lf 6936768487716607623190) (lf 7449927727) (lf 7449927727)) (lf 3408249)) (node (node (lf 15906349221) (lf 1117012562409111604) (lf 15906349221) (lf 15906349221)) (node (lf 14698602707) (lf 140752723329050) (lf 14698602707) (lf 14698602707)) (node (lf 17114783975) (lf 1153012774809681952) (lf 17114783975) (lf 17114783975)) (lf 981896878013235276))) (node (node (node (lf 1155211) (lf 10603839540) (lf 1155211) (lf 1155211)) (node (lf 34638576050203) (lf 9371909871923351961676) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332555735073) (lf 7674485122781442850828) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260687) (lf 7231970450385677025328) (lf 3260687) (lf 3260687))) (node (node (lf 14698111115) (lf 1135032461027147876) (lf 14698111115) (lf 14698111115)) (node (lf 13758963909) (lf 9298167937122211463254) (lf 13758963909) (lf 13758963909)) (node (lf 1117020816129425576) (lf 7305631307199385174030) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211601) (lf 140750642446404) (lf 3211601) (lf 3211601))) (node (node (lf 127005338427555) (lf 8486529190285791756334) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323533) (lf 1022399588180606988) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 882787996511272982) (lf 958563) (lf 958563)) (lf 126452897726469)) (node (node (lf 97318524477583) (lf 139646433361972) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748167) (lf 1022408385884373028) (lf 119311441748167) (lf 119311441748167)) (node (lf 136904835801273) (lf 1153022670414479392) (lf 136904835801273) (lf 136904835801273)) (lf 119852807864327))))) (node (node (node (node (node (lf 548871) (lf 126450682937349) (lf 548871) (lf 548871)) (node (lf 131404458745999) (lf 7896125300132025040954) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211661586583) (lf 140752723410980) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302006923448) (lf 8560136014899087638560) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 13758505101) (lf 126454441230388) (lf 13758505101) (lf 13758505101)) (node (lf 105016045559963) (lf 9371927886321861476428) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345375905) (lf 7231799293808627335180) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227927) (lf 7674701315354766327856) (lf 3227927) (lf 3227927))) (node (node (lf 10805797005) (lf 1144040759793533030) (lf 10805797005) (lf 10805797005)) (node (lf 56630151028807) (lf 1035945569556414550) (lf 56630151028807) (lf 56630151028807)) (node (lf 909421) (lf 6789140487533087719438) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 1153035867104346182) (lf 3211609) (lf 3211609))) (node (node (lf 2751782949) (lf 9298194936729743179822) (lf 2751782949) (lf 2751782949)) (node (lf 1062962225558880396) (lf 1022413881831981068) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 8560226081394077073430) (lf 974899) (lf 974899)) (lf 102265185689658))) (node (node (node (lf 565253) (lf 1008926172358901850) (lf 565253) (lf 565253)) (node (lf 3959857203) (lf 8043744288718243676218) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930391) (lf 1022420481854636088) (lf 136904298930391) (lf 136904298930391)) (node (lf 114852565098911132447113276) (lf 1153040262600785952) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1140973581) (lf 112160789872716) (lf 1140973581) (lf 1140973581)) (node (lf 4228341807) (lf 1144026463994773580) (lf 4228341807) (lf 4228341807)) (node (lf 107598382910851810972958756) (lf 1153009474932572172) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3309861) (lf 1153049059767681072) (lf 3309861) (lf 3309861))) (node (node (lf 87421577519247) (lf 837765193437495342) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973286983) (lf 9371972930014716657754) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 1153030365788028942) (lf 1958115) (lf 1958115)) (lf 3514795)) (node (node (lf 15637749925) (lf 112155421147188) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192783) (lf 1022413881966198798) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056371) (lf 6936804518712649908250) (lf 2056371) (lf 2056371)) (lf 139648580960261))) (node (node (node (lf 598057) (lf 1035953265466703877) (lf 598057) (lf 598057)) (node (lf 16577454265) (lf 9298167921729048674362) (lf 16577454265) (lf 16577454265)) (node (lf 68725987057741) (lf 1022435875822960708) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304359002337) (lf 7674728330355460833316) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14026940557) (lf 136350046027854) (lf 14026940557) (lf 14026940557)) (node (lf 4228358193) (lf 1135026961187029070) (lf 4228358193) (lf 4228358193)) (node (lf 128108608413863) (lf 828739303424589836) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 8560226100085774745656) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 9371864819434403758126) (lf 15100813457) (lf 15100813457)) (node (lf 15638077641) (lf 9371981940512506298464) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 7674566193072293806102) (lf 15906676941) (lf 15906676941)) (lf 3408241)) (node (node (lf 12550758563) (lf 139646433083444) (lf 12550758563) (lf 12550758563)) (node (lf 123159329702032) (lf 124804636835862) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007269) (lf 6789140497428692369440) (lf 2007269) (lf 2007269)) (lf 125351036878855))) (node (node (node (lf 10403045515) (lf 963865988372807726) (lf 10403045515) (lf 10403045515)) (node (lf 3825639449) (lf 112157702864972) (lf 3825639449) (lf 3825639449)) (node (lf 1576329145255411798) (lf 124809066020952) (lf 1576329145255411798) (lf 1576329145255411798)) (node (lf 3260681) (lf 7305766428382346068006) (lf 3260681) (lf 3260681))) (node (node (lf 3825475609) (lf 1135026963469008986) (lf 3825475609) (lf 3825475609)) (node (lf 13356277955) (lf 1135043453861691470) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 7231799294908138962958) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162439) (lf 1153035866433257532) (lf 3162439) (lf 3162439))) (node (node (lf 15369314469) (lf 8265123225404600696878) (lf 15369314469) (lf 15369314469)) (node (lf 59929625501773) (lf 1117019159479058534) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911023) (lf 6936804516513626652694) (lf 16040911023) (lf 16040911023)) (lf 3375485)) (node (node (lf 1062952877965000844) (lf 123152819290164) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1728709) (lf 1022420480244023328) (lf 1728709) (lf 1728709)) (node (lf 2023639) (lf 7305703374689027883040) (lf 2023639) (lf 2023639)) (lf 1035940071326973957)))) (node (node (node (node (lf 548883) (lf 136348502523982) (lf 548883) (lf 548883)) (node (lf 8781505959783715651726) (lf 9150503897146556252218) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 1022435873809694758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 1153025968949411872) (lf 1007707) (lf 1007707))) (node (node (lf 9961593089371192508422) (lf 139648580960308) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9224227824150619963546) (lf 9298167931624653324364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589553824) (lf 5903651734897633214476) (lf 140752589553824) (lf 140752589553824)) (node (lf 3162395) (lf 7674728336952530599984) (lf 3162395) (lf 3162395))) (node (node (lf 12684845197) (lf 1135043456143425656) (lf 12684845197) (lf 12684845197)) (node (lf 98531217821732469624815622) (lf 1117010363386036310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 6936804512115580141582) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 1153040265822011472) (lf 3342681) (lf 3342681))) (node (node (lf 3288670245) (lf 9298276001523035996206) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 1022424876948422668) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 6051252716781923729434) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 10604306510))) (node (node (node (lf 319495) (lf 119854284357639) (lf 319495) (lf 319495)) (node (lf 1466531) (lf 9150548933142830039098) (lf 1466531) (lf 1466531)) (node (lf 1117015867454570696) (lf 1044959920468590648) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153060609606910140) (lf 6789194542823244169252) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2214731789) (lf 1026932875830526028) (lf 2214731789) (lf 2214731789)) (node (lf 12819325103) (lf 981902372551442510) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 8560027917512914272268) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359023) (lf 8560136028093227171896) (lf 3359023) (lf 3359023))) (node (node (lf 7010483411371519295630) (lf 8412553062806469427246) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7047028805) (lf 1135026961187209306) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 1153040261392826382) (lf 1859787) (lf 1859787)) (lf 3457381)) (node (node (lf 8560118009301034123428) (lf 1026932871938015284) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843418129) (lf 1022425976594284558) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224480056518695862450) (lf 7674692296060883664922) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 963865983540641799))) (node (node (node (lf 1646727) (lf 126451354222597) (lf 1646727) (lf 1646727)) (node (lf 12819259543) (lf 9371972912422530613306) (lf 12819259543) (lf 12819259543)) (node (lf 1567320846489067596) (lf 1022431477910601798) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 1157564759124410592) (lf 8560226089090658467876) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1812127763) (lf 1008923974879150166) (lf 1812127763) (lf 1812127763)) (node (lf 4228259873) (lf 1135030259721961550) (lf 4228259873) (lf 4228259873)) (node (lf 8781695141208057757862) (lf 7674728317161321299980) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3350935) (lf 1153049060304551992) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 1035923578652573742) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 9298276029010826690656) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 6936714444521079078934) (lf 1957999) (lf 1957999)) (lf 3539313)) (node (node (lf 12684976293) (lf 1117010363385823284) (lf 12684976293) (lf 12684976293)) (node (lf 5839151171) (lf 1022405086678351898) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 7674584212968361459744) (lf 8523800679) (lf 8523800679)) (lf 136348502523956))) (node (node (node (lf 13624369291) (lf 1035923582410866734) (lf 13624369291) (lf 13624369291)) (node (lf 11511308765289616048152) (lf 8043744298613848326220) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321745) (lf 140754334449752) (lf 6510321745) (lf 6510321745)) (node (lf 3195149) (lf 1153035864956862502) (lf 3195149) (lf 3195149))) (node (node (lf 1270064574753816586) (lf 123155906429024) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1613893) (lf 8486484176279750525014) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 7231817309306648477710) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342663) (lf 882809986743828542) (lf 3342663) (lf 3342663))) (node (node (lf 88859811084653856798556166) (lf 9298140893534214635566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827885064449117683724) (lf 9372063008604333998182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454063665) (lf 828744800982728726) (lf 62129454063665) (lf 62129454063665)) (lf 3473789)) (node (node (lf 26941189316623) (lf 125351842578484) (lf 26941189316623) (lf 26941189316623)) (node (lf 2007237) (lf 1022431475360464928) (lf 2007237) (lf 2007237)) (node (lf 13872496543863466164280) (lf 1153018272367902752) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1117004865827602439)))) (node (node (node (node (lf 1335431) (lf 981902375571374166) (lf 1335431) (lf 1335431)) (node (lf 7583703087) (lf 981886979388588090) (lf 7583703087) (lf 7583703087)) (node (lf 66526963769431) (lf 1022418282294476848) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 8560172043696106668064) (lf 2056411) (lf 2056411))) (node (node (lf 87420906365067) (lf 981886983952089146) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094124085) (lf 9150611993433217990732) (lf 4094124085) (lf 4094124085)) (node (lf 1876195) (lf 6125039685380314759180) (lf 1876195) (lf 1876195)) (node (lf 3178785) (lf 7674737344151785357360) (lf 3178785) (lf 3178785))) (node (node (lf 1548429) (lf 918829986595897390) (lf 1548429) (lf 1548429)) (node (lf 963880284776317062) (lf 9372062999808240975958) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811051) (lf 8560117990604973473806) (lf 811051) (lf 811051)) (node (lf 3244381) (lf 140751984623704) (lf 3244381) (lf 3244381))) (node (node (lf 7046832169) (lf 102259816349748) (lf 7046832169) (lf 7046832169)) (node (lf 5302181903) (lf 124803965747212) (lf 5302181903) (lf 5302181903)) (node (lf 2007251) (lf 7231844337501482516506) (lf 2007251) (lf 2007251)) (lf 119857371734106))) (node (node (node (lf 1368199) (lf 1144034160575987719) (lf 1368199) (lf 1368199)) (node (lf 93091568025198314593337380) (lf 8486484160886587736122) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 137453652033738) (lf 1022431477239513148) (lf 137453652033738) (lf 137453652033738)) (node (lf 141304358953151) (lf 7231952429390097743908) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5436088337) (lf 1135019266887614540) (lf 5436088337) (lf 5436088337)) (node (lf 140200551866543) (lf 1117010363385823310) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 7231916387398939181068) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375413) (lf 1153025970560024632) (lf 3375413) (lf 3375413))) (node (node (lf 855771900802154638) (lf 9371783754641110941742) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13490512069) (lf 9372081016405773746266) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 7231817313704694988822) (lf 1663147) (lf 1663147)) (lf 3457383)) (node (node (lf 3959775243) (lf 1144026463994478644) (lf 3959775243) (lf 3959775243)) (node (lf 101553901350691461298454544) (lf 1044959917650018318) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121131061) (lf 882790195534528538) (lf 8121131061) (lf 8121131061)) (lf 95665028186119))) (node (node (node (lf 109962438246534) (lf 1144040758250029158) (lf 109962438246534) (lf 109962438246534)) (node (lf 855785096216887446) (lf 1144016568390123578) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510272591) (lf 140752723689542) (lf 6510272591) (lf 6510272591)) (node (lf 3162371) (lf 8560081975002093977638) (lf 3162371) (lf 3162371))) (node (node (lf 10256777027746147745798) (lf 1117010365936238678) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825606689) (lf 1135032458745249870) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243941) (lf 8560226075896518934540) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522881) (lf 882808887232200764) (lf 3522881) (lf 3522881))) (node (node (lf 8338730055520019054755) (lf 1144009971320078382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980235) (lf 9298194966416557129828) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 7231871356900223533078) (lf 7584210991) (lf 7584210991)) (lf 3539315)) (node (node (lf 12685025421) (lf 1026940568519524404) (lf 12685025421) (lf 12685025421)) (node (lf 1761491) (lf 1022431474957811738) (lf 1761491) (lf 1761491)) (node (lf 16712130791) (lf 6789149504627947126816) (lf 16712130791) (lf 16712130791)) (lf 112159246368844))) (node (node (node (lf 9887797105876965343236) (lf 1144009973467955246) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638710399019) (lf 963882477960216652) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510223393) (lf 140753059471464) (lf 6510223393) (lf 6510223393)) (node (lf 3162383) (lf 828759094633889840) (lf 3162383) (lf 3162383))) (node (node (lf 12550660251) (lf 1035953269224816740) (lf 12550660251) (lf 12550660251)) (node (lf 11953940561512800755716) (lf 9371927891819419615318) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835899593) (lf 6789122473134578204686) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457359) (lf 8560226106682844512324) (lf 3457359) (lf 3457359))) (node (node (lf 11745435815) (lf 9150593962542034059310) (lf 11745435815) (lf 11745435815)) (node (lf 114912724082829) (lf 1144052852273938544) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488242360368) (lf 846759199492243478) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3408255)) (node (node (lf 91277957943850287122137102) (lf 1135033558256894004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973401623) (lf 1044959918857977888) (lf 5973401623) (lf 5973401623)) (node (lf 141303956185305) (lf 7674674284960909033504) (lf 141303956185305) (lf 141303956185305)) (lf 1135019265344110668)))) (node (node (node (node (lf 1597603) (lf 1117010364392734806) (lf 1597603) (lf 1597603)) (node (lf 11879702697) (lf 102262098214970) (lf 11879702697) (lf 11879702697)) (node (lf 15101272279) (lf 124806381666352) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347548) (lf 936836689597956128) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 711647915559436422) (lf 102265185501242) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1548475) (lf 9150621000632472748108) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 7305631306099873546252) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 8560226095687728234544) (lf 3178789) (lf 3178789))) (node (node (lf 105014166282395) (lf 95665028235310) (lf 105014166282395) (lf 105014166282395)) (node (lf 1035945575395639430) (lf 9298167939321234718810) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941731) (lf 7674737325460087685134) (lf 1941731) (lf 1941731)) (lf 3244383)) (node (node (lf 12416524455) (lf 102262098051124) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412365) (lf 1022399588314824718) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 6789194537325686030362) (lf 2023635) (lf 2023635)) (lf 10604306544))) (node (node (node (lf 335889) (lf 123154362925152) (lf 335889) (lf 335889)) (node (lf 12819308723) (lf 9371927876426256826426) (lf 12819308723) (lf 12819308723)) (node (lf 1126020317460381850) (lf 1022431477373730878) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153061709118619838) (lf 7231970443788607258660) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 11879456911) (lf 123155906297934) (lf 11879456911) (lf 11879456911)) (node (lf 17114325151) (lf 1026940568519524430) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798918) (lf 1153018271025725452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 8560172056890246201400) (lf 3522869) (lf 3522869))) (node (node (lf 6509830161) (lf 8265060175009817395246) (lf 6509830161) (lf 6509830161)) (node (lf 14027399365) (lf 9371972933313251541088) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 6789122477532624715798) (lf 7584194637) (lf 7584194637)) (lf 3457387)) (node (node (lf 1400971) (lf 126450682937396) (lf 1400971) (lf 1400971)) (node (lf 123159329734856) (lf 1022424877619511318) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980582645) (lf 140747823874074) (lf 16980582645) (lf 16980582645)) (lf 9060335668))) (node (node (node (lf 1812062219) (lf 95668115243054) (lf 1812062219) (lf 1812062219)) (node (lf 1107989974287171734) (lf 981896874993238092) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8523571287) (lf 140751447810128) (lf 8523571287) (lf 8523571287)) (node (lf 3383707) (lf 8560118003799113007142) (lf 3383707) (lf 3383707))) (node (node (lf 117658348609670) (lf 1026940572411920474) (lf 117658348609670) (lf 117658348609670)) (node (lf 1441184869865881632) (lf 1144040757645852750) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 62129454243881) (lf 1153049057351761932) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227973) (lf 891816086486958140) (lf 3227973) (lf 3227973))) (node (node (lf 10773348921001831055364) (lf 963865985285799982) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679437) (lf 1144039658134306916) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 7231916392896497319958) (lf 8523735119) (lf 8523735119)) (lf 3424633)) (node (node (lf 15906152589) (lf 1135026961187029044) (lf 15906152589) (lf 15906152589)) (node (lf 14430134467) (lf 1022407286104293408) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 6789194540624220913696) (lf 17114783959) (lf 17114783959)) (lf 1008918473160097797))) (node (node (node (lf 13758472331) (lf 117658348077108) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550665770) (lf 8265123241897275113548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287299617) (lf 5903633720499123699724) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293455) (lf 7674692308155511570480) (lf 3293455) (lf 3293455))) (node (node (lf 14698373275) (lf 1144039660281905252) (lf 14698373275) (lf 14698373275)) (node (lf 15369576645) (lf 9371954913417183887446) (lf 15369576645) (lf 15369576645)) (node (lf 1049465172316979368) (lf 7674566188674247294990) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3244369) (lf 1153049061109858372) (lf 3244369) (lf 3244369))) (node (node (lf 15503515811) (lf 1026916380069101614) (lf 15503515811) (lf 15503515811)) (node (lf 1062963875027697860) (lf 1022401787203895308) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958547) (lf 8560172038198548529174) (lf 958547) (lf 958547)) (lf 95668115193863)) (node (node (lf 105015240155279) (lf 1135043453861691444) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748119) (lf 1022424878559035428) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 7010609512704666730528) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 119855827861582))))))
set_option maxRecDepth 524288 in
private def p27172 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184451e50719192118c46c506f845a0ac47d1506d8c1e183459b506b8072102a834c49d0a6205a40f250678b9e17445855063a0c6116c22c8ab8a0c72b3c2318afc8c13418c30450658bb2170c21186029ba338542508dd0a0c7116c22a8ac68c132b3c2308b1e8c0f181c2c88608a0c3170c1ec85ae84e309c402b505f809a005c0b4465f8c16197a82ec1b3055a158437bc60b0ded3dee2dc85410c43182c31046238c16188a79ac1b31e691dce2e186008def18847bd87728d8b1d3437b465f8cbe1b1282dc7710cba0b627e0c60b1f8218821fec3fd0b5d41661138236a0af079482ac537070d414e35986caa06b0cc481a46af8eea1aba828c4a118ed413e0c38c12a06b40d4024504d809240d403d504b878a1b42824c42b0bfd411e1168258a08b108c204472f8e9a1cba33bc02b0ec619dc04750438ab212fa332c7590cca012280ac049202a0572820c72d0ec21db281fc1fb030540f638286838ec61a0a3a9c76b0ea6163a811c14120461a1a81dc445152140e61138238a06f012403a9035a022198a819c44508861f8a818d03108a2114c22a8abaa06340c4568845d15fd40c622f846115612bb655e846315d940be57b845715913dce22c845b155d19be7b9866ea0430aa4810502d806a00dc130502b8b7a1d563b087550b1d1ae63b586b88e131d6438450298d2e409e3b18676a04b1c24811c7590d3540861538992a03f1bf4808c7650cdd2bd657a845f20212bd657a8463158d40760648056a037032c02b5019853a0a644ce50178092057c80ac6a10cc5199e02486670e151a8e3ac86a2a027030402b501188c22ae2792c6131e490bae1ee82eb062d3fee30b843b087214ac7fd500f9fe210f429c83e1201b06fc805c1bb0041402617582e707e13e7606581489e630a7c79845c58c26171239dc0c902911c9e28d85711f3a1cea37cc7270df1401e06680568d9b1b643665005873e3c4a800c34508151cde3a687369ff33fe450090011f1227723b9c7730d8a18d630686350b0e09fa801c60d0ba20aa431a50018a4614847f04fff878a1d9a7fec573042a082a7fdc59f0c853fde290851d1fed3fe6290851d11163fde15f84fc9feb148428e84fc898712542614ff3817e027a7f8c52f0b5210f27f7c309097d3fb626b85729fd706a41394f238686015a790c3551e413c7e30c8f1f05223c8c1188fb29fd31a5c347c7630d1d3f9e33380489e3f186429b81c703923c7a7f2c1a70a051b0e39186c29f9b107c7e64fe38c32178431d473f8e7e146a7f0c3d9086d3cfe07f8f3e9fbf177c31d47698c3203fc21d84390a6e16b4149465b8cb61da27eec3a10ae93cfe30c8f3e9fb708b47ca4f2f8c323cba32fc65f0ece18827eccfb10a713f5e180837e9fab186c3264fd381ee3f1a7e7c54d1f9d3f460de829f1f9f02240f347118eea1c427e6c3d708193f2e0e481011f593f2607b8fad856218647d64fc78c3208b4158828c9f8b0f6c0104f81837a3e027e1cf7b0d5d3e8e2f380dd04c13e0644586191f463e02208c7450ae9102e208859f08153f067c88fbf8c1a173c2ac86349f7b107c2454fbb857a18f27dcc499093a060a7dbc65f0e76146a7dac51b0ece1dd439d4fb386b60d640104fb186ae0d4c0104faf8e6a1de27d6c22d05253eae24d849d004110fe1ee843e9f531dbc37ac74d0de93e9e2b98fa58ed21dac3a34fa38562222a7d0cf270e893e7e1eb840e9f3b1dd43a24f9b8aa63e6630686349efb08b430c82b103863df27cbc2b1037a08b430c8f7c9f2b179c06e825a9f2702240f24f919ef61dca7c7c25b1f1b16b420947358ec21cd27c5c1b303e51cf639e851a89870c242614f8988c2270a7c3c0c504453e1604481e89f070f742f380dd082517162e286289f0308b47be4f7f8366085c0f94f7d81ee0a4a7bdc7750ecd1ace3a686b29ef3012436086678e86199a7bbc2e706313dd60cd814f02d13dce3b2869881e70f7421c40f181e600240784f718bce037a78ec5e51e393dbe19c83c29edb16842d684089ed73dac6ef81991bd93dae0ca81971bf5132624c84c90a713da601c8f689ecf3d9c70b832b1c4138467088e1b0646385a708c329065e38427b4c2e9062d3d9e199832f1c253c6e78d831d1ecb0cdc19c837e9ec718640de85389ebf06e47af4f61806e067c02b4f5f8ace08327aec039067a015a7adce2d0ade388a7acc4990c2a17742d74f57868e17e428146a18eca1a827aac0c5018e37a2373c7630dcd3d4e1dd80569ea305142464f4f868e015a3a8cf4d0c4e1d9c32f86c50ea209fc28b858e9e9b1424287858f04fe1d543b086c89e970f7430b843f06b20c621e2c7750d890efe1df805307893d2606e840c9e8f17147a346318c2618c27a3c54b1e8b184c15186308967125c2594f438d0e1d6433d4f418bce16ba79fc3d908711b5e30b83550879197632e86d69e7b125c18084b89e7718640de82909e731864116828a9e670a042c08f329e6f1ddc363c76b0d8d3cd6113827e8c57152c2e2862a9e670a0c28786209e6306f41474f2f837a0a7c11682909e5b146c3bb873d8ed61cf2795c5b30a86188220bc4170b9a3ca62db82690be13c9e3ba87729e4b17143184f23887a16b41484f2187b210f278fc43d07c2008278ec4990ace06042694f1b85d20c7a27ec5e10c8513ee27d805509f9) (q (ReplayFast.packedGroup 6 0x388c2378e2aa29f177c31f846b01920afc0a4514d82be135c0b8514b9d4211bc7525149848a39ea8a3c477228b11c4789514388d6105423a8def1f3a032c09183c70672102a8a0c0cd078e44fe02a8222a27b14f42dd829d0c4144ee2f086470c7d3e362f380dd1f1a3e8a89cc5e50ace060426646d58e461b5289bc5230a6e078a89ac37706fa14e212fc191004a00b40718fe684af097c2d0825687d30fe406b43e387c60fa42d751338a9a0e1a898c15302d144be2588504a25b002403a512b849609042d7512984a216ba893c14d02bd1c8633e8720a24b002403b512382e24486334869ea237016c88d511fa02219e288ed0ff0cf5446e047911b0cf11a4e06780ef01ae1a1c349511ba02201da88cc05d00ea445e077868f0cd9445603180bb013d444e2d5859d04b918d630891110e4a1b2c3bd8634a223160c2c5910f9f323cde79b827ea21b068c0b4510b81c2440c067867b0d0e035a884c71d0bdd441e82084a2a20b033c06a510380be023a880c0b7015a33d287fc68701a943f62f284d2a1f705340b850f998a2303c25e8c6aa1ef1a9c33150f58b5a1032879c1b303e93cce19b8f32a1e305340ae50ef8c3208b47a050e3845a438a876c0bd014543ae35d8238a1d3064c7f350e7845a0acc14650e5844e0a5c14050e3855e070c14950e18302098286fc5430c49437611681bd053e0a2a86dca1f073e283286cc52d0525435e11685aea1ab0d2428250d385361d0a3a5c5e10ad21d2a868c1b903cd083e0dc820ea19f06e429c50cd815e01ea824c5d52091432e4d8839f138143262a18a8ca18f175431f50c580c60082861c4d5099943062dd8622a17f199433d50bd8a6e079a85dc053029142e61f5848aa16f0be41f84f3b853e3cea85ac549097142ce07f8f1ea1630d5485450af838e07247e250ad86aa3f82855c5dd0aca18ea854c54d01120e12853c6d90dfd429620a85ec9f233e4431050a38182083a850c2e7062d40162239004a13f18847ff8280a13b15942ee84d309960684282509b87ae0fc284cc6df05ed425e17886e5009142562da84a28eb71c043ad409d80ce0272849c65b0eb942460d684fea11f16d426c85eea11b10ac2e185fea117070c145508986020fc2843c6830cb142162e384b2a0f70c041eb841f0b8e0fc27ebc5471fad41a6033809ea0c315a4826c5d50c75410e1aa8436a07f15a47ef500f8ad219027f7c4471f77150c30f4f4d8a8e3d327c2c1ab09fd3d362e3830109653d2e1ee84369e9306ac2814f35817e028a799c2e706353c6e011904c8eeb185c80747518c161d42034c03300d11dae24b90688a17142c7a647658c163cca3b1c5d31fdd1d8601c8f1a8ebf00e47a54759892a41ea3abc5e71e911d3630b90608e9718547dd47438c223cd23a0c49520851cfe01b903e8e6306a480e472d8a9a3e12141c6110505128e24984a2897f125425f415f804a057a0b0c02502c10576012815c85e7009c17942f1804e0bc217ac02705e901e6011807880eb008c03a4077804601da03dc02300f5035e01680d681b700b406d40d9805a036206ac02d01a90236015808c812300ac048408f8056023a04ac02b0129024e015809282df00bc0b74171805e05c20b6c02f02d90bde01382f682e700bc0b9430d80620c32187c031061d0c2e018830a8983125426046f38ed61bca395c76b0e551c063ba87308dc31d0c37046a58e861a92339c7430ce519f63a1867c8ddb1d0c38046eb8e861bb236fc7590dbd1aae3ac86aa8d0f1d6434346d98eb21baa35fc6d90d7d1c963a6873e8e471d343a5471d8ec21d7a35dc7610d751c6e3b0872c8d9f1b3c39247158d9e1c6a372c6cf0dc91c3e367870e8e071b3c38146ef8d9e1bba35ac7230d691ab639186ac8d4f1c8c35346dd8eca1c52354c7650db91a463b286908caf1d8c32b466b8ec61c72334c7630d51163e3ab858e8a371d0428d40498cd60122331c6690091198633180488cb3198402440138cb2004a13fc61104fd0a063088280850b1844142461f8c16187a313c60b0c4d189630586249e57182c79544358c1e10d2252c493094912a624984a8894f124c25344ab892612aa83cc03920f141d601990749fe700cc7f94fd18a9a3f42175c03905d53cc630c8f309fbf18547ef4f71806a3dc2315c6130c553dde01c8f76887f185c21f40f38c2e03ca7aac0c31ea93d5e0d68f56830700dc0c1431b80720c6a18fc039063d0c6601c8318862f00e418b431d80720c7231fc6150c7d18f630a863c8c831854320463b8c2a18ea321c6150c8513f630a84fc8877185c21d44398c2e10e2149c619052510de30b8436887b185c21e4fe18c2e3f82316c6130c59055e24e815685db126c17640a180660282269c49909a5037e01a80de814700cc051409d8066027204fc033013d12d624b84b4896f125c25b44d189321342267c499099d133624c84cc89971264265428b8c320a2a146c61905190a3e30c828e8523186414844b9892e12e2317c6130c5d18a63098628a0e7182c839506d8c1641b2790c6171e413fc630b8ff09f7300dc7dc46578cae004a841c5d50ee501ae16b8e2c80d30274034806b0a7142064c7821716e50f7e1ef8020a0ff14c429780711f5541f67048eb105ae3a1283dc559098141e61748318a0ef16542ce85fea0eb01ac04f50738c1e) (ReplayFast.packedGroup 6 0x475e03a91d58cde05028e9c497093a46da59dcb3b167213945a04b3b89b2136c59d46b7878a1ada8e8c4a117d5473e07080d6978300c40168bc0a39b16742d4849909360c6420751cb8b3a16ac24c849d03060af412d4c5998b211fc23e8c6698b3316c23d8c58a393125c24e81a702d11dae02880c7019a1daa8e3c497093242447c291b2a38b135c63b51c380921b9417b51c1867e031c1bd83c8a37f30bc16b8c20907f2fcc61682d7183d20ee24b8499107a20ec26b883ea37b015c0d481a503c946ee06383c0a373118c45f51b7834a05a28dac5bd094208da576c63320622bb28d9cbf918620b5c611406580ca3eaa8d8c0510192030c3b551af81fa00828d6c5530b923e628d5c45f08aa28a28d4ca2708b228d2333c6670831469e7ba91a58a9212ca370c6e10e1544a67b89128a34716ec2dc891aa34305a47ba81a709990a2e11881c70515467e25c81a7096546761d683a71271466e2a681e8a2f316d48bc5199806a00cc09c5197856613f28cac67d0d291d8e24a8762a327424c2f64d05832634128c8cde91c160b2c6fb518f8ede1c8c2b850d78bb6186486b4f3d8b8e3cf28c6c5ed23171d6c25f51899f32144c13f51878bde1c743a4505984d241628c2c5e30995460e13482270ea61d742f7518189e218128bfd04b05b145f626a82150ae545ee17c82eca2e745cc3bd472b8e561d1a884d1090ef145e627284a2a2ef3c9c7cc517589ae128a8b9c7230ae545c62cf8604a2df16ec14d8620a2db0afc06f516b83e205b2377c6ef0d0145a62b3820a871312b432c43818712148c1c051678462071c14851658d4e1b8a0b7c4bd02dd458e2a484b4a2c302dc8a6c69b0281452e0028076895b1a0c06a4379895a0de41815145898a0c62841c5250a6e0e12737c6ef0d19394617182f08d6b1594321421d8cc61ad410e4dd5819a0f1a682c02f004a053480b816f0cd21a7c32c84e702bd329e17886418dca19d2043c0870c82085c3a585e10c7e0afc432845710cd1dce2f082bf0c7d19063b98ca7074e19043a58dd48c83329c04390ab08d60c7432083c7019a030474d83971a19190665383a70ee6021c2358e231d423c1c09f8475072e34b405f86410142088c6828059030a06ac0d1819d19b201d478a8e511cde45343384ca78ee6329c1af83ad21064514711508388d60efa6eac05300aa088c6f78ea108ea0d147514cdb819a0f22653c773010e11ac6538cdb08ee11d43a58d059baa34140298055068a088c7504dd59d4645047874d05885e170c2ea8d051d4234be06383c69a0b031411181ab0352180266dc46b1bde031466d8e2308e6389c3a5822300aa06ac0d49083085d336e3a59140994f1dcc2358cdb027e0ecc6f78ca71c46029c68286412281336e3b9914b1baa336c653911b1a09336e6ea846b08ee11d466d911b1a5a457c6974cdb99b2336c8afc0cd1bbb0d141e34dd58ee611ac3208dd5194e11dc8a08cd89bab02fc3208223033a068c0d581850ee601ec338915f1c5a37546ee914d8d461aac0a6914ca2bf02fc3208223035206ac02a808708d611dc23a908322bd19062b481ff0c81457e1e3842f1e1d452e3b9846b197e37bc23b84751d423a8c1a2911b228f3434698c0c1078d1dce04390ab1a62451c2ea90610c7e1dcc02980c9017a0c748a583a722be11bc8b08864a2bf451c2ea863f023e021c69890610ee6032405e90ab00a60c748a5846f22be458610b8ea4a2bf0eb41d383831e4224e28a5cd2d1d423c1c10b839712920fec43281231b111dce8a385d50c7614ac31f90611a62021c2358149023e10ec1c182172296088c0d481ab0ee5457633c915ba02201d2303c223035206ac30351479a62451c698808708d610bc029805502924554111914b042e0e0c8acc3d922af03e421c5147a28e11cc2378f16a2ab15a41608640a2a3178431d51479e1e11b478951438a3a14ac1c250cf8a9a433a81fc433223134c669890018bc218fa698c46b057e3e721c1c38308a2115c4a5438392b2114c4a4408788d6177c31f808707063e740658123078e0ce48004383810e450c10b82151fbe14ac296851d207e0e0c6988453228e044c0f35147822a02240838f130c5e10ec4b78447127934c669881e7011224e4789862f088e2552698c2a312aa3c4c854844712710e0e8a182171fbe14ac81f83a7075a42a449c4087a2863f7c296851d207e34c404391470705405e01284dd09ae405a1c1c217042a388c7ad83a7075a069c7c98938810f34c48a18217207e021c1c18e231eb60e9c23987ad1c4e0d2402b43839a62451a043cd312286085c7ef852b0a5a147481f90ab228e014c10a8e231eb60e9c1d684ff1272021c1c184b103c934c68a1821b042e177c31f903f08d60efc1af8d3122a20f1c06080c71a0a329c8a9c05b00ee19b4813808ca2a30d1c19c83451c5a1024713840b0b2e0f742ff82451bfa17ac4b6845312a5453e02a8ecb80a20f1a698d14305ae11ac1df821b042e177c31f8d31078e0ce41a2840b048a11d47654d31818e34c48a8805b229d34c606084711a614546063835f011a19e4808807b229f11c466e51438bbe18fc81f83f308d6453c1df914106be450c7518345078e029406580c1018e37bc6868cbf027a016c03b86710cda1a1c813808f072e3a6c20180d91ac9453e8a59147229e))) (q (q (ReplayFast.packedGroup 6 0xb546f952d38a3a14ac1bf52d18aae15ca967c4f1259b175c266508b855e422a965c91104d2223a964c4e525894b1e01c83150041462e295843ca1c3462c2f747018e021d12761c5e521c135b66b683fb1d854b1626d8b58a5872cd4574845d162d4b0622e8b12a57f2cac586845d15bd3fce1058ff304254af68cf850309650a3e07b828ea5773ce429684fca573172c2a884db09821d6c2f752b79f620e1295ad1970a5a3f2215ac1c3056a0a4a959cfb70e8945f62b3820b22fa13328b9c21722e54ac6272926aa55f02240a28118a55b07040bd8156a5573dec3b383c51e4e16e42a0909f0506161c2898f98a55315042dc84a4a4d7155c93552a786b246bc21d83e186b600820bfc17f02ad0d661f08359086d0d561aa808922653d4e1de8f52a54b45cc2e482d109ca442688491aca2e7154c29d91ad09ca45ca7fec5672272060426a8ffca5271d9c2899292a5470f743ab52a19e3a44e494fc33d062d3fb610b8feca53b157426b926aa3370f74821510d8a9a466c88681e6a30f461c2b94f919f223e6294dd16f1ffe434a80bc4df202d42262e390889e5b183479646e1865a1b82907c323241d1a2e071868aa3fb06348fe51e9809a47a294bc297252d4a261959288a4ff0cd493f5279814e49e2935c53d24d5442e067910aa46f033c91b4173831a05ca234c05f08d1491e0679246a43702bc90d51ab81c205028d4d1ab235144461a4842e8a231444888527b866a49ea80dc035203549260569248a40f02b4903520b815a482a1f4c0e507d147be05f91eea237029c88d416f831a05ba824c649209112c60d384b086f30d1c1bc5145867a451292dc35724b544be0d3912ea427120c90950f1830e43c28d8c51f23611dae28f876aa2f314ec8bc51df8a3e477a3b1c55b0ec5440605c91008eb3173c3ac47418b9e1d0239fc19d0e7d304e05d8c128d6b177435a4f77866e3dda796c4951e5a3efa94cc297042e4a5a82cc29d042e416c89e500b85663ce23bac5b720b10bee044849706aa1dd41c3853901fa0bec8055297854e45fc8ff46238d9a1dc431152958286015a949c3c504fd4a46283850f221d4a3e0d48056a51b06ac282528b8b8e12da938c29724e14a260598365250f0bdc320c64100f50f9e1f383ef0b5d4a1601680e50cc9449e0c684a1224d4a0e2e084b4a503109c20544b1896205a293fc19924fb03ac332527b81d617ac20e4007804e1b7c332800705e149e61b5911aa13b427427d52778a3a14b40f14f4f81820282037c1ab1e9d01b6037806d0a7149d634c8140a4e703041e05271844e47fc35b8238a11f150c1a7844506d91b8637082f09ec715a4160863c9e770a741348f7b2126423a07dcf3b1ec603ec7d54069817e01a2937c34d06d949b67d28574a4d7085c2b9526986720c62933c8db11961174474511da206033c88e421180a610ba104c2110a5a0822932c55703e9498e2b48565129d498624a85511f6d497e27891389323264478e8b6ea11708b484551758a7645d292ec53d22dd496e04081bf00e148a619582e3071e48a220dcfe70e16106a92cd01124751a2e137868b01a9495e1b4925380b6494a92ac4fb1e7b151c79e417383e205ca929c0a700ed4946237843308c9493e0a6816ca49b009c1958fe6a217017c05480e122161a4c2299236a3ab475403b524b8676015a924c05f240d491e01180b701c200b41c452459fce329e34e814082e712f40b941eb86ca329c90241e183c214940f55243893e0bd2370c6e10831490619c83168e4346940b44469815a0e542378433011e1c8423452058166481291fc36900ed48f61b4923b80ba01da91cc43311b948de070902301ad48d60d680568d171b0c3455233814e0d941ca911aa463046c06f522f80b648b6053808e84ab093c12a85aea4570cec18b522987f60c2a123c12d01bd08fe123823f0b5d486e80886a92435489e1958e7ca44b0f6421c52238f52015a910c1ad04e5487e1a28483085d48761f283ed2255486e1b582f1001601da90cc325071e0ed290bc00f00120dac6538076a42b0dac03b5213868a484606583c0a41f00c41719096a41b06b42804b1b95122c6c2228b3ca4170e54047520983e20232903c391011d0276095809ca40b0d9403b520387ae104a900c34509020f2234ac69301de00f434a867300ed1ba619182e306160bc435486e8a3ff0a5c1538742840716cc31041f983f2080c29c512f868644ba812c141204a10628fec02f065212f433191fb8d5a05c28fcc02501ca00b419a90e8a3ef0384067902301a947d618e831f00a6007405050bba17610ba8f9c187029a05828f8c0c1068a100c05091390639428619b90a09e9f03347a751ef83fa060c00d80a0984f017c0464c19a3de306416b8c26a3df0b4c16a8c16a3db019c7d551df8a62477a8f5c035006e444a8f4c0330096084c11151e781522ec28efc1e923c2079a8eec56f17dd3d162a585951e892a7e26b8a9e98974774625832b18b9413e8ef904f180904fe09f89e2a3cb02bc8f1c05d00e9478624b849d2219477e0c9818d17f92ffe013802517fd4776199832f188940560128193066600bc0a69014984302bc05b8b929827018c0504c09981230840c48c129813065c0c68c08a3af02bc02e91d6a2b7456c34c51db80a209ca8ecc05504e540f606b903d0831) (ReplayFast.packedGroup 6 0x3e4a8c6c5cd0612156c8c652e98aaa4ba29f9c55d097d3f0e2ab90bf00563f0a7c1ce95094238d23afd2a31f060cec3af53f1852a3dea9f7c29905523e428c6c4d923194fb622d8a16a7d72564231894aa7d3154c2e4876f0eda1d9c391871d1e4e15cc2f782cb23594ba627292e8a7b31c8c9ec53e788c2231a9f2c1b3262d1a9635286c0a7c7135c48152ab85524aaa7e1c1b30532085c7bd8fc303e94f8626b8762a6cf4d9c7dd53df819a0f0a9d6c4d7275942fe10b85570c1614ec2498299054e06cc7bd876f0ece1dc435987230e4a0f1432e8f8b21e64cf4968828305b20b740c680ad071a139c88180e7217d462e8c59344a7bb0a641418fff04054f6e19e81a70a094f661688572a7af15542ab8956a7ab1dbc391926aa7a7136c26b8b60a7a310ac2e18602a79f0cec18d489d842e3aa221fc43f11394f3617c8354a7970bbc1f853679f4a4cf28cfc5c706020e048cf8f5294a30d1c91a4a3784d216dc2f74a2b8bb6181250ec2bf26cd10fe9e58a51087e28ac9a28a1d0a5611747f08a36a797287421f8463145510fe9e5843f14a14f2e50e846126ba28da25ac5c709694f2610b82dc887f10fc520c41f07ae1d5a21fc2bf1482177c50e86430a56114c21f8a36a78f0f5c211840ca78b175432153c380b602329e0c5bf0c514efe05491ab2052309a75bc2cf1d6d4ef62a681bd053e1cb4044830102ca3ec41c353bb8e461b2a9dcc34f0e494dce24b9372a69b183c9a65173855645ca080c53102012a6629e8a9882ff08bc0bf50498b8641229bbc64726ed46de0a991b6871300bc1c453b7828a4e429dac963130e0c244aa53b3a6ae02fc09b5377a76618a49bb85910a5618ea9d9c51d0a4618ec2cf8436a763152c2e253418bba4d0217dc61705f54ebe2aa83a70ae14eb62a88570a757241426d890aa75303e409853a7836609fa754c53f1d514e961738302a747171c8d253a1874e15d29cfc3ad0a7e15d2991c5530ae142962e38f4d0602135485283f0a0ab41547e7503d81ca40f296fc02525be47ca1b7c57126460dba98dc54326354e762958386a7034e04364539b874e0eb45315399875a269a9cbcf991f7e157c56e5395881a4e4e2f18f76a723107c246538f89b61d8a9c3c3d7083e4e1a9c6c5e30ace13329c5c0f5013604d29c4c07f06ae0e129c3c5e308194e169488f90a6d706cc9b551858ace46129bbd3770c514dae13f8fff0c4d49de0d2927685f74dac17d5383837612c29c0c6bb046d4dfe96384d2a6fb14749be461f8a7a187a9bed143070e0cfc1e3537b86fe0d1c95e53798aa6157c56650eba1d61db29bbc597086d45f60e0917c851f0a84147443f81f210fa9bac4db097d4dce24c84fb18ed4dc6113823a8d6f1adc11d510f855a15840d9910ea6df0714109531786a24c5a8bbc56122ed0f861ac83e1086d462679383c523114db60bd8ff2a5f3125497c536b8a5a3f3a9b4c4e51671188e14d8622a6cf178411553658a761c928f7c19d23dd4d8e5478acf07422d2a9add35b13594d860a985aea6bf08bc010535d81f203ca7a5cf4b0a563f7a9adc9e7074226ea115c6550c7d08a615591b882bb08ac11486570d3e05729aad35513360a7452353598a864a6a288c60d0a211d4e30886c70ea546e62b08f988eab46e446745178aa614f47c845118a22163c3aa86cd0ef24622288c5170a214d3e9a78a49055624b29abc1370266019c05046238c461d0a9aac299052e27aa9a9c8f511ba118445f5351982604c29a7c2a9054e25ea9a6c49506a24be29a5c085070944fe029913ea69309a482c532984d249c23a9d3290ea54d1e0dc8fcea68b0afc27e5343a5b60e1a9a0c56509954b4610b92d0a67f177c99c45458a8a12e299ec21726794a661349298a67b155c2ba533b8bbe102299cc5690582190a99bc2bf01ba04da99ac2a710ed4cce0dc820f1fe644540a781e49f5b1afc3b841018b3a08b41588fad020240b47d55331832e4912997c3c526514cb615d8ffca65703a48eb53298a2e162c13f517d82fa45f237ec6a90df94c9e1999244a2e3165c8b8532586661992991c4d505de12ca990c5d7099507de017802b03ed4c7e2cc85a10c094c7696c896aa6370d3439253198d5605c298bc5630e493de67bc826ea607440c0739302a62b135489c5313806e00e426953118a6e07926cfc5511b3d407e80f83b4a61f0a7c859530d8aa2136c2e584c0a61703fc0795309a05205028eac05d015e4752983c4db0b9617ba86cc22d056643648cb52bb85664aea982c2a50d694c0e19990bea6031c042b952ff8aaa15ca971c49525c5004e3568012a55b08bc956526f874249ba97ec2bb1d853e5615d8f9485070a9c0d98282a5f70f742d752f98ab63eda97bc0dd02654bd685084d0a5e7155497452f181da03ca3bac2970ee94bbe2f2818104b94bb616882d71c0d4bae662836319814ba61d08570a5cf1cac2b852e581f23c82971c5d30ea9430e359872303e615cc0b590c2a5c31b2c1e286b30da207cc16c816b04c609627fdc0f91ff545fe0d9821722fe09fa96fc6a700254b762b285dd09994b6e291853703d14b662b482bd09f92a6629f853b15314b5e45182a710e94b561a683729fbb242c10b88749d5315547ee4d9f89b615ca5b4cd9f086639da5aecb7316ba13645b44e7189ca2db26f9cea91ce2)) (q (ReplayFast.packedGroup 6 0xa1c27d85f7258a47ac42c85a90a62147c24e849b0b2a1b0c20e870d042e08344c9470d90b20a1c96286c3083a126424b828709f617dc96291eb10b216a4298851f093a126c2ca82170e1a260c106c3f1068613fc0d3820d218a0792386c53d09aa16a42ca85b90e1a1c6c9e5470d8a62147c3b68f7b052a47240f146c38932125c27d85f709aa16a4298851f0b2a2d645b8853b0b720fc41778343094613fc38d81a70eda4fc40f1441d982e126424b84fb0bee307407586510bd213542d485950aa210745b2853b0ae61d241f8871b0e6a0bbc25184a70af616f40c884c10d4b09bc35290f0883b154460b8499092e13ec2fb8c1d09aa14c428f853d0ae61d243a387350cb61b0c1a384ff034e078c14a93810af612fc193841c8d8713542a8853d0ae61d1c32d8c170932125c27d85f7183a306c198841d81d611ac24c849709f617dc2f485a90b2a44f420e870d0d8609bc0c284ff06860fc2962c499092e0a1c2d4859527d23e128dfd37316d712645b551afa35e3fc25b9d1bf17ed2dbe086811720fd2dae5b584e509ae2dba5b5c49709324b145b149918ade308a143c59d0b2a3d1414392fb0c010a1e24c8f450c9a31dc143899123d62dac06e8b7296d730c406f930b26ca2dac5fc81d7059a3104123812920fd4d9608d81230242310483f82c503ae30ea985cc312366308c09182cb188126462ce85310b56147c24c849d04b6444c39f82c3a7b2078a143d1eb1f5601f48f58fab093a125c7a2859d0b563dd412e825902d201548f084990936477c143907f025a037c9b2864d058607b418c8c771862305462b930b04d212f44c842c38a4e14bc2d5851f01f60b0a9b2c59d0b2a262e3008605084e1942143c5ab0b3a09641438067131608341614c1998322f9c5f282d117c547765fb91dd17c54bee9b2860496d730ec61882d317f12d7e7a2864c90b32d7c52b88590a4e14bc2d5851f01f52d7e24b84990b3a16ac2ca92fb16be2dac27d932f0c06096412e834909fe471c028812327a205225afc49716be27f42de92fb26f616742d485951e8a2ddc32693fd0a821884302876f09aa4ffe39793cba796128a9fec64d26cb10ac3284b6b892e2d7c24c8b6b0b3a16549b252fba5f6477c42c93fb893a126c9c2c07d00414bee9c28f4513fa06a49bd8b77044e098c086849716be15042de88590a5e16a421e8b3125f6110c2228b4d154e3d4c85453e986860d241f85385a70a474c9f2c5310a3e4f6608b81e4a6f70a649bd53858a62147c8e981e2a6f73d145bb53658c02144426c8c76a65f167424b84990b2a13ec0d0860326270d2427f420d8a4e14c40bb820ca0df125c837530b940227d426c89f896e7244448684db120d07265b981c8a0df0f5c2e390eea0270d148094fdb9c5611dc7894b7382020ad61eb8b72839341bc1588fdb033e179c116902d01ba03dc8ec91db056a0a4c94a81c9014204ba97dd0eb0c4d4a8621185fea4970a64312518b8c9617127a0d35f1e813eee2a185b309b6463c7dd4f079a5a0e5c78351878bbe0f747d751098bbe0f5c7d7505d8aca17749894fb58b6614f42a985c91f6a417416282c7230d41767da85b30a7a154c2e491ad22124f643bd4fb58a7a16cc9f482029f5b3eb411d4f319e62116422f8b1c9e632bec22a8af08ed33cc498587689f5f00d401c841296cf203401047698ed22d9c48688d508c623123b4cf310ed20ac4798cb6714ae287c231889f26ba28b25b3cb67057e227c1598b6696eb2d6c31d4b678ed22d9a5b9c5c321dd2d9e7fd889e96b714ac7f04b2d8bb61d32587c369072a446a570c0e50d25294e16a82cf1da5242601c924a8a2324242888a5326ba2cb2288c51116ea2c3c2318ae08a23294c596851101f22422288ca53165a1444570845712122c3c1ee918a96a33c7480492a094a714442298ae093f706f414f900a8c7f0f3497145119212185c2888b75057e18fa288c5110c2d15fe2b086f68a233d1c5b98f9714a60a64154857f13f616ec11385110ba229045874aa3888a3eea4c5c2590252097231fc6330bc22d44529861116ea2b8431f86b50c86191c5b3851d0a56153c2b48b73092a262c14c81b3054e3ebc3b7876726360f1455193a7215a3cc42c08b2d16b615043a84faf83662d9c24a86111ef62d6c7988aa30a864c6c31086cb0b024e9a798c5c706024dec7a64b519e6203dc4844b4f88b6231a3accfbf1f5e1d624bbc3390635130e2e984c291e323c44bb877316a125de319897727622d3a5a1c49326c9185e5a186169e6f3f147d88b4980fe0e1a5a1c8f112ee186c50e47518c2218843b78767265e4f9232fc4930a823ed47bd458b8cbe0a122c4c5890afa160c2c58750948b12ac38d876d1ef527a68ff93bb25a1140624c84970a0125de4bb8b488def1bdc4f485811e6d27a67cc857b0ded25de5a8853d25f629144f4925d053616ec3b7876720ba1c8c79389770372154c29e92fb148a0aa47df8b431ffa0aec47853818a7a1882869c4d3099a0ba494f455b9e8e1952118c22721a60a6c2dd9380838f08c40e382928a4b149479244c38ab6130a97dc29f1fa623c230bcf47169d163630b92fa8aff16342c2857f05324a4e1549291a5224e149498620a05f40c481753f99ffe4e9a9fbc6552155448e0a6912321e14fd626c8762a68715349a14f938a9a) (ReplayFast.packedGroup 6 0x5ce33d8687171246cc5be40938686024c05380ab177e0dec37d8b868127125c24d834306060d7c0b986710cf6494c5df837b0df62e1c04981ed03de1c345c24173892e126c1a1830306be00ac88d817317592e2606783e917a505ce1bd84970686126427f9091030a069c5c48b83004a05cc5e9c3eb17292efe24b849b06860c0c5d6c52f21511bee24b84991f0905ce193927c8123125c24c849b17de0cfc1bd830317020d7c011805b014e01dc338866d204e02440f681730e1a2f840f78f8517c505ce5fb817307d62fc20b9c3290d5600ac93f8be523a62f7c0c99285177609141248be902e62f82340c68117e61bec0394abf98ce0fe45e346fb81160e6c425468181160e6c19280730d021bec425c1110a5e125c28f849b070a0c0c027884a8df72f3c08580ad073614bc24b851f09360e145c0830300b60da403b83410cea2fc4381847907691a0623785a90a5e03b421e805f01160c94056849709361bec1af8303009e0d0c90386810e060edc55f8445092e147c24c859516de18c44258ad7175a2b7255fc497093222f455e8abf158205145d6c4d717ed1bee19280ad076a1bec8139248971f15042dc8fc095db12647bb499198ee2644630437b892e126c19f837a8cf3314c1fd8bc681f70ab407d455981f616742d484991eee104c81883679ee62bb21b0c395072e313a039c36100e62f4a1b0c2871852313462491af177e2eb42198b8f0b5214bc076843d00be147c24c8c4506fe482c1ca84690cf222f452f8ac10ab21a4409a811706ce0d8407882a5186609ec7964b8f98922e3c5df80ed237e2eb402f8433238a46540774bbfa45a31145df80b717d52efe6218bbf188e00cc8f68bd3185211ac91b8beba35e2faa621d22d188a00cc1438c49185211ac7d5805900c62e3c63680b300ee19d4381921918862d2619d8b48a45b0a1c6148c4d890231328d7cc49185214bc2d485310b56147c08881050226051421e838717a630cc8d78291245a31b445b843305322822916d22d18514d960579236a69716742d480350072103a997cb3b0c2d43fe06791e521fe19c288cc345085d2cee24b8499167530a62ca85a907e231240398bd3265e2e3c297851f070e10cc21b853123be044c5f580af08e2475c88c882711ba29fc07391bf1f5631b46148097068a46f2997cc4900e62f4c219852f0b5210dc29885ab0a3e1654088811717d630cc148863108e228d414c8b1e80e701cc0858b8e80e701cc985c10d23bd46ae23891aaa5f700cc8f649778932126c4bb51e3a022478a962c19d03fa3ee2916c487189902760ff809c988f0fcc24c849b07ee0fec62393cf188547460ff8f34a38f00bc0c68660a38b016c24c849b241648b4622839724d2310a8dfcbd3019e2efc8d9c03520fd46c607a8faaa35f147c2ca8630974f02a405a8ba696d714c428f8b6aa317136426b85109f4b15cc7d293808c7f16ec31f50cda19a2fb2635c329064e31aa878c0b11e3543365f084bd17ed305660a8c769803310c2508c00982b305425e8c56a0b70dac78d503b98ee31342508c06909b21345fb5039824a052279dc34903561402636cb8f06d23112620c269252d307680890cc98170a5c52d4bff853a0a644d24bfd8b7a2d4a5e5c5cb1e752eae298851f03c918fe31f876c96d701f40f44b5f833a3ee25accba117520b4c5d5437b86f60c0a5a4c4990936100c18d4a4f97fa128460549f988ee0b724c1c543088e189242cd05b1ef5215e2ce85ab0932127412d873f222521368e88bde90970444082907e908704448ef464b88822cda260c5d3098116f62de8443207516f65908447150d106e297851f16910b0e24e849b235d08362a8855515bd03ee24b8499041a03ec27d90910bfa0d0c143c5a90b2a0fc207dc20d1086106c42c859d0932165442582870bfe192c16184d713f22dc414e913d0eda1aec24c84d713f216f442b82630a4e14bc2d5851f0472089c07d843e858716542ce884b050e17fc325853b0b52126416189f916e216f489e93ff0edd0b0e42582870b2a16742ff853b0aa221341618572909b192c2d485950e92213438d8a030b7a4f2a426c7490e3616a42ca85b927950a1e2fd828718ed212e131851f2316212a161c51f23a614c410a82c29097125c4fa8b65227a1db435d85bb053a125c42685270a5e16ac28f80fb2072293a421c85916be46fa3b5c227053608da20dc41b0d873d14328441b841a125c24c86c309f642442fe8347083631b4630847918e5106e1068499092e1b0c27d91d321220d0c5ff833d064217a42fe84d510b214c428f8b3f10862d1c4f6853b0aa231b46038c5702b63d145a9829d227a30ec3b787230ae6085410d81e5083604545fc441b81d20b3c20d8c4107f209145e546c390b2125c24c86c3167e47145a346c3841a216463b8b6b20ee216424c8497050e2d6426e8b6b109a474c60381930d8610b413846c3892e212c05291b10ed62fe4630813d075a3c6c0418b9c850f2dac8e98c070a5e125c28f84990936135c2508857189a0d0418182710ed64d2a106c59d0b56125c24c8595050e13ec96286c3041a180c997834904b209744c191c7182f048c0a449838932125c27d859d0b2a180c213852f0b5246cc091843724cd1c360d08fb8841b3d1410646c3892e126420ec05300a213fa106c499092e)))) (q (q (q (ReplayFast.packedGroup 6 0x3ee049803f015e212c0548b7b258a2e1461086fb17362bb45c884bd00e6125c24c81d31706128407d812d11ed03ee2ce85270a6216ac24b8499171a0a4c21f88f70136190c07d897c807f02dc01f884b0ab2075c61b840f059230fa207c1ff182500fe24e884b092e075405480730b3a12642ca86fb00f22edc5d184a115da2ebc5ac8bb3007e00dc39f840f049218145d48b5f0bd62b5447d830901ba2c0a207cbb3175e04ec2ce85a9092e2e7c20783f911a20194097403f815201e45ac8aed175e01cc42586fb176e07545d184a1008200fc0528ba5097a2d7c5c384ef16d61ce25c3c1a90a4e14c42f48bb904463d1410982bd0c992d7e5d98bb70b3a125c24c85950c0a2ea42f58b5496b302a403c8aed175e01cc42586fb176e125c0ea8ba30942029424c8345170e2d7c5d284bd10922d625c3c34500e602a403c8aed175e0b8c42586fb176e07545d184a10082029401a8057033a2e9425e8b870dc60bd25c3c14d007e47ea5b5c6a1224d2d7e01b8b5891e300f402088f096b34a3c42b4a4f80e60bbc60084bd149d2bb624c849b24d11bee1a386fa91e323c406b430b85c60c2a541c03d01a923c634486eb0615212e5df8ba700f300cc0318faa80e701cc1f580788d870c947f346c185a630da1bdcc0903aa413a04ec0bf0139090e92c8660833f149c2988499093a067c0c18f6104860334851436187f21062049c0351f5501e60398497093201e41a1809306f62d7c27f409380f2472403983430a3e1bec29881e480f301e4039859d0b5216ac24c8361067e0dec36080350d86024c05280b5015e015c5bd8b871eee4b140d48b5904b1024e039836106f60cfc360849b093a00d40108059092e0c0c1af80790932024c02180e915062e548e982491eee01dc6018c0f21f219c40a69318812701cc1b0837b067e1b04361849b093a00d40108059092e0c0c1af807911e2212c97d91b1176e2ecc5da8b7b01be0cd423d807707e6024c20c484b8936127403980350042016424b833f06060d7c1bd8079093241fc0608f7700ae2bb40c2849717123dd44258b6b006231446298bd5172211ec8ea4b898b3a16ac12c91d310962eb45b548f1806a01cc1bd8079027616742d48499048a23c483f8f7716b3102412348f1a5f604345ac46c380e60d84360803506f6022c5b791de8d8301cc1b0833f092e126c181837b0a621274361808b0d82417c5b7910c8d8301e4054849900e60cfc8e68f3315da23c45e0837b10961b045cd8b95172e2df45c88b8308f60fe40c986668d8301cc1bd884b00f202a424b849b067e0c0c1af805b24a619c43368665204e1b040f6808c8d8701cc1b0837b261601e4039837b067e12648e68f3315da2f1424b8b890d86417c83f4b8980f202bc011849900e60cfc8e68f331782125c24d830306be0dec24e80330182008402b8059030a2e225e2cb7b172a2e5c5be8b9125f611ec1fc808f16fd2efe05a80af170d2e264788b6ba48a19848088077172a11ec5cb4aed98d6314419a8c5491e303a40708bc48d87212c5e08bb717662ed45d18b7b173e2ebc19a80e908f6064c05783f90ccd0d860398b5f15da0d842978497093642a4181804f16de2dac7d5436180f223c45c483610d852eb6018802f18192afe55f8c5286c301cc019836100a6149c96c934501452e2603c8b3b8276122a478cc590276124483b88f1167631da5afc055009a0d82576c497093a05a2541c0e901ce30aa425c02500462e0a360c1851f72413a137c6c104dd1c2e9848c268ab302dc8f34361892e147c24d830327123eaa03cc07902e7044c421409186d23c6a047c0cf207901e6048808f00e62e8424b849b00f20d0c18180330a5e147c24e8173218a0e120b9c49b092e01e41f58bf106860c0c1af849906f63ddc7ab86fb170213fc5f68be517c60614018832701d643c203cc03302e60cfc0608361251e0fac5fb807917c90d861bd836082e705cc01985310a3e15647d5806303c915665f78033093a126c2ac80b30e1515660b992c5017e4bec019849d09361564385d0c5170115665f0802f07d62fc45fb8bef06662f7c0c980250ab23f9c385884b17ca49ec23c8bf290972fdc5ef8be1004a15640a681a900ae0cdc8fe8bec8ab30fac5f880eb17ca06a402b8337219a0bf45e7852f0b5212645f9843d06d210cc5414361975605ce8e98be517ee05cc2ce859507d64bec5f886050bd60d840ea81d302310d868ee851082e7474c5f283eb00f3125c24d833f06060d7c1bd8b8117e62fc497d8bcf00ba01e4338870908da49ea048c08f01222fe2049c6730e1502460398091177202f401985270b3a05248d881211fe218ec2ac40919772051488a8092811f01cc047809100e605cc24c8f7706c11a0662e839118a919fe22d935282e701cc1bd80938226477a048c4991eee0e5c5f6408f80e6126404780911eee2fb2048c073092e126c048833f06f60c0c1af8aed22362e42048c0730116212a047c08b00e61a0404880931096125c24d833f06060d7c88d837b011e2e1c08280ab06f62dfc0b98b7d220619ec3438b8882e7022c8d940958d5a19fa047c37b1736022c0828b7f00be025401e8173011d02561bd8b97093202540f68b5f170a12f40f88b8d175a048c4614bad96fe017c5be870d88660fec349409586f6022c5bf805f012a) (ReplayFast.packedGroup 6 0x383e1eb86b50bc2170c9e3824f1eb12c6614c8750871b114c1c692d91632159485586b5268a465c15288651126383c46484430c4621f2707d2d910ca19146e8c8c5118e4a6443e48d99e8e236258cc38d08a6114425592d91566253c461880903921dcc21f8ad910a62b743228adb253226fa429c2a708860a640f9481381ba20462f393c6871b0e3422a845308d640c44658f4703922894153881310222bac221829903e62b92427c0d91e8648ba423c2dd20961d0a2c4cf4716310e36229845515be114c22a846b2062232c40a89570576037478e81810ace3b0c18a935f01364dba0b6d26309f9004e0178013188d0256613809502d907ce2c481b30c1614f42ab82170c4a1dbc3b387710d661c8c39283c50cba49940f9933d25a20a0c16e82d9015a0e340c693028c1f183c9dc482981124b6c854477d8b761df21b9c54306e5201e0b28bf107e1180e2e1842b0c92175430147e7818e0f0a3e4c33f0785189e7d486268f670a9c8bf43738046009c1a7844506e51df6012829b26e112ae2558f4710a512ae255829d0f9112ae40387e70956211c3d9843f0efa4ef2403c77d0f6610fc3e485bb100e150c310876f0dea374422288288f67213c3d987c90d6f0a6401285bb23fe089c35b484f804a383c21f82990f9216ec1138fad109d12ae2a08f7b208212aa414d30f1051383e14f908a909f0a742dd9381109d3746011802725a912ae01280270b7212aa65ec29d053226525bdccbd16f63a741b28e9096f70dac5bd4cbd997a32ec1b18cb69b2b15a42b281829a630d148034cdb81c60352636c2a71f8531ae2a1936682bb00940ae46c380621b0a5c0c2271701319e05791aa8cbf182c32f4c598a764ba2628c46b205d31362da918c986714ec61940fb805603ea3b5c5bb0ed519fe319867e989314ac8694187830e448a185c3230615311e0c3924e984f02a46134c458aa64f5a621c0a727850576113815c987f006c99942fb8a8e0bea61bc52b26f930ce2a88fec9857182c98d46238b76188a614c60f262d30862da92a49837009c9074c0f806e47a2606c53f24dd2e1e1b280070ce201dc002800b170d1b0e05b86c2981338241668eb09807196c363822722de143c13f4c019e7a056411d4bf186023cda5f5c5d125252fa62f080dd278d071e2e181011f9603dc86b81c71f8918c62df863097cf00e401a85d908463e7a3d4c7a90f1e116c3cc45f181d2039c2f84be1990e0da46bd4bdf9132224422388a297ab0e1c1c2833f1a612f4e33f935308a623a25e7c22303da454a5e2c3fb246d090e01182428e1702a43854bc187ae176482244098bce10225dfc05300a2140a594c5c90b9e2ca25dcc46311992ece1a28cda976302bc91d4ba986560ccc77a4ba79e8e19424c9cf4713252e962ec85c325412e8e5d18e0f059637f25d1c2d71d6d02062a681bf010207925d0c02521d12e7e07280d6972b0eb41d08a1882a307840f3815102d12e4608581111b292e3602b928f035618025c5c0cd00de4a3c3004b89806a015a5c3c02706ca0cac84b4b858a3a14b40f446d58daa0b625c1d3d522792e062dd829b26d5187e2dd861e96ff0a9c94d4b7d8bc20acc8234b7b86d23a3a5b5c227221d2d7e14c857f855a15fa5acc65b2701199e07586668aff06cc2bf4b0387364c8a576c5530ae525f62dc8fee92ef0eb48c748f1878e0e02468c4932055213629e86249097373c71084a11c2521162a681e48e7f3744714473980b6029c8ae93c28be7424c2f943dd87ba015a37dc2a91f7d0f7696c83dd102a00e496c83dd006e00cc01a9223057604dc7c6882108ae051442243dd806600d41ee8413057604dc8cc86fb0ff2117c07c87fe8df7104c22d8463028a2062209c79108c61e3a1eec039006e00d42f384130b5a0f7413082bb0f1e11843cb45eb81823dba2d5c0c1078515660d0833d098e13fa148c337274903ee056924c81570f941f685ae80f313947da403b807e03ec01d8111177500ee07d803f022200ec5f780ad0ab100ee01f80fb022202ac0ea8bdf02162f3c06785ab0a62045c1488be70a3e1654318803b00e60bbc24c86fb109a01e45d0805f15da2fb417185eb0e722f84866814d087e0a6c96f4739893a126c01b93848bd7125c24c849d11fa2d5c097873f219902ae07d803f02222f8c055855980f22e8207dc2870bd603ec05980b11836029c5d892c5007e2fbc2ac80a50b3a16ac81c82608bd715640528ddc8ab303ec05880a7016600fc03982ef0a5e147c24c82870bd61564241897717762e845f18bed17e61bec96283fb06d643341c38a748ab302cc01f85588bd715642ce85a915da104a2accbef090a3182277c52f0a3e0e1a143c07305de0a1a207c3f7011d03ee07d8b910b3a16a424c849b081e126424d831e881f1034123c33b063103ee5be83fb00e60b8c5be80fb172602b45bd92fb16fe033c1c788f081f700fc5c0807305de14bc2d4851f0b2a0e1c90983f0807f010403980af0152212c01f8c2116f61bec9628b9b170a2bb45c882e3097a03ec5be92fb16fe033c123830f1cde473a123caed07f62e4207dc0af007e02a45bd803323da00fc057884b01522dec9628b8518421bec5cd8aed172212f401980730b3a16a429885ab092e12645bf80fb17160a4421f8279171a04b412384092026068c47b84a11705)) (q (ReplayFast.packedGroup 6 0x3d9c1c8802504be198c6a58d3b1a861a9c6e6c4a123e50e467b98cf107220c746e64e9f894222126a0c02d1e3534fe34e8d0388fa050212fc25f04dd27966fc8c9b24ae33da4e5ce291a06495c65247c39a7234fc11a8d408f8308543e187c113d6272c02b853d030a06747f386c325ba0ccc4f285510ba63bd26edc1851d3e376a8d8c3b3075e02244d651af86ca48145c3867109d242628d5c02b19c142fe4ba8ec3075a0e9c9cd90bf14d5467676482cd1de1466627482f6a0ef3d9c6798ddb0cc107ae19581ea9bb741dc6ed4cb585a632d2276c0e3170d137e27684e909be2d528cbc4a125113e360198f8ca32b0294053803300ad3a7e01b80569d1f3a7c1978e8e9a330b4c68c518d85a6332a74ecdef1d0a0b4c73d4e9787ee35926d1c0b31b46017401e80b31d3a35843868e9698fb0ecc1d783a914c131ee63d80af016e32ea63dcc99016637a2053cc7d18f6029a8bfc3ad074e229a63dc0b3015a31ea053cca1014e33fa63ec0af016e02a463e4e879cea0b34743515d886611228a9c64d0c6e04ca89dc3af0752229a744ce79059a3a22891c47108ee3a7288ec0330176015a676c4db26d131e663c8ceb247e33b22bcc13122da04d22bbc14700ad141e2bc85070aed446e23e8ea09f4b14f42d98fa4a21f39ec6f782cd1d150a461a182e7052213c418c51078a4214cc1c2507d9ef616e48834dfd842a41f416a82d11bf925d68ce8975127d43e6281905d00ad3c967fb8f24a1e312142ad466f80f619bc63350e99b76479466b50dba6720282869c0890791431616a8eaca1870b447014eaf85aa3aba851c0cf207d3cce2a485c109653cb67998f2ca1270cec201842ea123087c609507f88d60d9a77eca3f08a6289272fccdd1dfa36fc02e8e5785c607aa377c39124921bbc1854cf3805e00ac6794e559cae39540cb81891cbd395672b8e55031a39e272bc18b0332065472b4e619cc2062473d5077831a06646eb4ddb9bb6062c6fd504f83324c92672c11719c917ce2d9829d04d217cc1014cd5a09e41dc66e836319a941de1b283691df9413e77c8cd906d63c4a693c395071e349a825c6450b7e18a62a586289ebb06ac7ae50478c2206cc2ab92b326790abe0d982aea08b0be40105041867e0f2281cc0a91a3140c6246848901962942817c4970a9214e2809c03320251c4e22487170e261b7c34782f1001603ba815c331011d401e2cc85ad07e13fce01c833d24693fb607490249f9703040198a509f8703341a383c29f7302bc8ea8bb1008a407a5f5c227052e16ec5f54847854e0a5c4234fb79466114451f4f8d817e015a7b9ccf11a7244746c74f578a3a134a7a1c4d71515068601b81a100ad19fe235867e9e6f155c2aa8551129d3cce799845508b22722799c9d508be272a796c9ed13c211444e9497592ea0e844a64ef5a60212fa761cb9521b6290a5cacb9514160e9c5024d159b4a36f42b78dc09957009c012802319551d563aa845b08b222ea1b3d03106cd19fe33f845511790d9e1b38c511641300e2e48a3696ff20243bb4b6d8ad2465a5a0c2b320012be607c843a84ff089c14b827e95b716bc1f882ef00e52b662ea933892e714fc1d68578855f155c7db41c38ace070c157818121c63fcc0338212838f0ac40e349018846107c30b48ed835206940f0436181ca0c9c1b048d388f603a437048098536300a255c54925050e3619c927282db0e3468a816d09562024469845d11da24145208b0a91db4b6489d82bf056621bc480843f2532221a469c80902da0e3468a8add22760afc4614809871a3454565838d1a2a2d0425592d912e6117457c88ed039210fc94c89e4895705b41c68d1509562d1430b86450ee623b2255c16d071a34542f084ab0c921dcc31d851d27822412255c16d071a34545b6913b057e240a0b6c8d3071a345456d816d08ba17a49a2852d0c364b6450e880909562904583480994822572255c53d0b662c64761416d95b64d1429682bf071a34542558ad902da20245bf8ec39f9210fa5bfc53d054e3b0a56dc773071a345496c8b7f08ba2b2c3248ada96ff3bd457c89731682072429e843f16fe279277ac64914822c22469c38d1a2a4b64476886f120214f446989030c92431c15282b3087e4a6c44348d3871a3454461845d11a624042d9853d25b221bc77a852d163210fc805829527021dbc8378723256223da58cc2a716313bd62f08643232e0a9458c843e9d870a649ee843303e53ade13488789ba328c458a89632532274257ecf4715f934562b29197268a42ac96c8d151ba2191c32488751146243c4859299111937468558565268a34548cb92d9113221ac479864511de185c94c88829a2b1ad415290ab0aca465c9a292d90bc234546e8845d10ca224c46281b30532155c10b853d21861b2c3b793a71c1f16049c04dd1919e219c45d88950c920a6446b88d50b6614f43a84d15a5b215949a291970d6a0a9424c85e10c2a0f5c7078eb70b5e16c42e38ec3083e3f3499d8253048a0c4c96e850509aa01440c280a31a2a227c4308b8310f1345614c8dd110da21c4439886510be14ec2aa8351044e300c134909f0cbe1b4c16d8433036a397404a8d149ba30a646e881b306a2158c3a8865f0a7a23e2761c89910d622fc47581b305320d442b1865e9d6f383c30d86b5215617841278fcd0ca9) (ReplayFast.packedGroup 6 0x39c61a8ee31cc62f7c8238d048dc702a46098d188db7073406291650ad2087c88e86a7857a084a350c2d31da91a2e01284a1065e470a331c63904ad058604885f50bf610b421585f70b8618541f283eb1d3e198c7bc809102c210b4215868b1baa351a345c3eb0c2a170c2fb85f507ca3a7c655842d085600b407186a10d1637546e746a1806e06747c68d31232a33fc70f8e131ece3284332805b0ce24852345cdd51c42387c7098f6719423764250836b0db5198e6ea8df682c317ec216842b0bee17a406281d51bb6042c08b83911a8e373c0b08df6872302245d941619b32380c06782350d15056e8488f8c81f700bc0158ce281230e6c32285f50bf610b4211842b0bee170c2f4861507ca0fac74f928b02c203ec05f8f8d22ca061496e815b070202441c886631ae2322c6424663865602dc01680e1170e4934663869d07610e461cd83811d7e330475e836908fa09be7a18a8881230e6c1c080b72516039c0488c8101ce02dc1cd8d7d1aae321c6bf8be10f8200bc1998243021a34da048c0e7016e00b4607809104de02741668eee81230244086809d059a0b4c768409188fa00b407380b723ee36e464883330121056e05f916525ba3e340c2928b0216045c0ad83911ae235a46a68d6f1ace128423e89af13c50e4605b802d01c21a84013832b0722198c71d8ecd0d4e3972350c0e1016e3afc71b8e5b192a40520adcf8d030a039c0ad87c1167a0e4619580b704bf0d8c003825e82b7039c7c68185017e02dc016815b004e0cac92686650d3a097c1c883ad1836425c170831705a63b7a1c8c0e70281097e23e916082b700b407383910dc6009411a825e81f7058430a8e9f25160e6c07d83810d422e84274815b11d635a2274ce3b03263b320adc47d06c626b454484e902b638f25d0c047008602dc0c881991ca6392c657847d243649d2350c39b07024a2c3508ba11ae232146b48c8b9a9a35bc1b484a108fa2a225d0ccab016e0e6c01680e111d60cac5c380491952331c66486e509424bac17b48eb81c200b405b8ebf1c6e3af41998ba11a7d1a86655839b070202dc94580e711d61a84640c32b170e32346408c8b094211f464bc36315111a866738c871afe35f401586a091d7039c05b802d11d6303e926869d1723039c05b8477028123ae01680e7016e23ac0868c0f0cca2e4433883ad08fa33449298d1c981f0ccc1698ed89723039c92248eb91d609be77d8cd104de36da475c02d01ce02dc23e91f71b7233bc64886a1a09e19c492b426f8666491a07dc1610c2a3a7c08580c5026203ec0c28f8700ae07342b482bd181d03ee0eb80c5251603ec1378d071a9a38dc71d802b01c22e42137c26f1ae235a46b784a108fa23aa137c02522ca4b7405b802d01c209bc64a832b0cc21a845c88e5d224e3b325c8c0b71721325675f8eab192e3af2137c0e1005a00948b280b7192a0cac33086a104de39746e68ecc992b3af4137c47d110503ee062916525ba075c94580fb04de32546a78d551aa6325e23e89ae992b00b43718c9505a6390a64ac0b701ce2e469268d3e8dc70b4c71f426f91062e4423e826f004e392207dc0e703ae031405b86e3172208d46728d731aee03ec69f4b91910611f459ec2d31aed1f061698d728dc7009407380b7005a09bc11a8391249a1a7434486e31b62033c66d46e381ce0ec605b8d02872302dc76b8dad08fa47da137c02d01ce097e13780b70f820ec47f341618c2a3a7c945839b072202fc6ed916525ba05841c0825f1bf2326c6fd8dc71bea0da4250939b1511097e945825f0d5b038c1338cf284bf32ac1cd83811ece4a2c12f8b3d0dc61ab463f8b871a852cf664a8dcb01662e1a356c02d07360e047b382350dc63bd433180490cca1ab43728671167a380408687c2967b2e1c1b18c9705ee329426b90fa8f87327491e8d968dc702cc1d983af194a32742508a8884bf0e6c1c08cf304be0ecc1d789ac82c30e6c7b3811702c237e46fd8dc71bae37d425083630db70bdc37186a78d4e449a0b0c38901c605821c4c39b1ece35246a587c31ee50586085839b1ece4a2c0b087c30db6374c6e58dc31b1e372401380cf135e0ecc1c449af935e135c14e8b44935f0a7459e46db87363d9c11a8b911c0e381470080cf09420d8c25686db05ed05861cd8f672362097c6a58d391a76350c012814d238e1284350816084bf00b412f8dcb249a09ba12fc39b1ece097a1c8c6151d3e0e444f289af1ef306440cc8dd29d3f47840d193610e4126be67c928b13ca272c13389ae99f300b48d549e587363d9c6fc8c9b1bf627946e38df506d219c42509098939732ac1cd80a71ece012433286e50ce2272c77a8e9f19f22e1c64a4ef599462e1c70a4cf999f23a7e64e925719f526be655839b014e3d9c67989af005a3a7a4d7c39b070237e464d8dfb1b8e26bc6fa4e9f81c63de2679c39b0702352463f8d4b1a72350c4d7c369094226ba1c8c10b018a07540eb81311bb64a2c8b292dd1d3e1f0c1c88df11bf6371c6fa84a119e30a7447e439199e60e6c7b380e319e202b41c88025046a01247038e051c021b9467cc4a106c60bda678ccf1046a33e274fd28b1dea3a7a8b2c037033a015a77ac39b1ece4b748d88ef501c635246a58f739a7234ec6a1814d09420d8c0b0916505ed3a7e6fd8dc71d3e37d277accf30736))) (q (q (ReplayFast.packedGroup 6 0x41dc84b86a906c61cfc17a44a199f6385470984691b2d127e05b9038879309cc93b84fc85130a2495382bf02050bde0c290f91bb5064e0d590f88123156c024c5c30bee10ac211842d0bf617d4048804907d6064c1e4866305ee0d7c24f82d70f8212841978cc91ae219bc76646418d32319a250c3811e9a0d7c30a88eb0dc635c45de84a11a9a0f9432085ae91d7009c642802d01c2425c60d82e1062e330a3e0c35f1d7e33046b486e306521f0475c46e381c2350224fc3811e9a0d7c1e48615093e37d45f28c9b1bf60f942d784a11b8e1906765913089430cbc2509286893f0d7c1e4849f0dc6002c63f86410d4f0bc417082e3062e3512003c0070d4e416a005c027005a038c60d9097000e0b84005867100ee0c5c64f449f86be350c24f86e38f82384224fc0e3005a3c6c64e42f78b8617dc2fd809107d6064c331842b085a01241e4849f05ed198e0cb818f032a198a24fc5fb085617dc24f86e306560cbc4d7920101820b5c66488eb1a2d26be16b8ec68dc71b8c90080c105ae330468888eb842e1ce2442ccd30ade333a24fc49f110a0efc16b8d710ade35aa442c3bf01c200b4442905b170e0b5c762488585ae3314256c56f1991127e24f88851ad235fc073856f1af648040608ce7005612b2442c02d01c21b8c90080c1095a0b5c68846e385ae3aec352c56f1d7d127e16b8cc085ef10ac1f585f705ee0efc7b342f78bee10ac2fd804907d6064c21683c901221a942fa85c30c2a1b8c4428bbb1a9615bc6a3920100a20304670805b07ca16bc6a4836b242a19c436f82f7093e12848988d38910b3dac44280e3033a0efc6fb4885805a2e1c82d8e1f240203042568d008dc732942b783bf19411a9670b856f077e384a256c05b004640da1e4c0a5016a02e405883c71941064e1f58049012217ec2168423085617dc2e183c90d4a064c1af85c3027e1b8c25687c19ed244ca371c6e301ce1f040138007183619c44758885212d23ae016800500ee320a442c2e1001601dc18b8cb88f8332dc6a08d5e8dc732646f28d3d1bda00b4071832f1e350f261f58049012217ec216842b0bee170c1e486e3032732cc6ef8e731ab639e473b8023005a0384197921b03261982371c42b085a024402483c907d617ec2fb85c3027e0efc37146e5996e3a448518da08dc72dec1d980e704be1b04276810d02aa009c00390970ce2002c03b8cb48d83097c0168005190635846b191af1abd097e12f8e8e89db039c5bd84ed004e001c84b869b0ce2002c5c88077197513b665b82431b410ece64c8de51a7a3d9c2768de88327064c1d946a78ce2452a352c381014a0f1a1d9c3b31c5d12b62568e9306463a62256c32f06523a321e4c0a5079231ea09fc3b30d81012604886450bea17ec2168423085617dc2e183e507d6045c024813f0d4a12b469790c48d4b356c7398e791cee00b407086a70d170cbc01380b706c611f40a086990d361aa48cc8664827f170c2fb842b084610b42fd85f50c8a02441f283eb022e012416b813e846b12742d7413f8b8617dc2158423085a17ec2fa864501220f941f58117009204fc1d9823505a634bc73f423584be08d21d9d1a71ca9097e19583331d2508d6073815505a6056e05b825f1d0104fe94586c10d4a056c34586c101ce0554250813f07660d7c8dd82d31cfd04fe052813f046a434c73f46c18322066471946a582b602dc07381550d160ecc1b182d31d011a2e1698e3087671284345802d0f8e08d46ae415585a639f2024cf6b009206746978df6809301240aa8d2f2185012630a8d3d17c637ac01680e30b5e1a946f68de5065e009c1b183b30092306c84b868b0dca379c1708dc505ee0c6c0a9849f0aca46821d9cde11bda44041d9911d0d82066c96e91b102ce26ba360cde51bda4a2c6e284a1046a278a353cd2f1ce91a966f48f5521a5198e72a91a71c7912b62b78eae833b377c2b78dfa82c30b4c16b8e7e82b74bb41698e8282ab15bc97640918bea17ec216842b0bee170c0488161033a05540ad83eb1baa0e466b58ec71d7638e46628ec5005a03841978193015e416a166cd6b1d8e3aec71c8cc51d8a36ac01680e1065e064c057836b0485056e2e185f7085a17d4322819d0bf610ac1f5928b0216045c1c88ead1d8e3aec71c84a1059a056c09842cd99e222120cec61507d60f9474f4183865e43dc893415582c2024432285f50bf610b421585f70b8617a41f283eb0cc63754655928b01ce05546a88e4d195a391c727802d015e0cbc0cc921b0cc1055630a82cd033a45948e585af033a05541108183049a1ad2166c0e7059a1a940c880e705a635d40168ee319963b5405786c0859b06440738295021a0a7c0e582cd1b0a35ec6c38c891ab20cbc1b580af005e3c6a166d2dd01ce0b346dd90ff19ad0b36016819107022a640738215095a02bc37186a705991b8e0398c5b0d830dac34542cd815e185416685ae895b039c6678c931962449c06784ad0d3d0b3616680e7044a00b479b85750e8e1b1c3608cb11b3a428c73546c1829a341480b93a7087d1a9e2b4821f1f1a1a9a331c5f707d64a2c0b080910c8a17ec216842b0bd2042c08b83910cc60b4c7204663818a459407386a50d82076c0e680c522ca1b6c33146a583223b9473682350d49198e04486150cc614e4873834b0dc6304c54c813105a6) (ReplayFast.packedGroup 6 0x20c00281e107d600143e0804900161ad427d8091090211ac041800703b2011c086813309d636ec8eb8cd6808f043402480830f820244240800b0d6a00141f5800709f611ac12f83ed027e07640d0400789f602e438983b31ece04340ad80690ade067424f8ca50d5a001a002c4150092020c3e08091083e1204214864700160fac1c08193008e32ac35a84fb08d6043404e83c907221a848c680af02821a6434d901100ea01ec002836b11ee3c4204ec2cd1f1a027410f93b2859b0e0435a813708d1064e35a84fb02660274051c4691095011e1f587c10092002c35a84fb012212043898083070210a4051810d008e382c6fb82c51c05011e02386a681471ad432384290902107c02484150266489404e8b550db5027605f8f8d043e028a023c067017e3e3410f80a08017024421484810f82020c024841507da0f941f58047001602740c9413f8cc6137c09f8e7883b307641e44193967a191c1c08a9908d604640c984d50a0a13ec84e8559030a12ec16683c902821a5c334866f23ae32b487d8cb0859b2cf4166804501c2039c6428d6f1a6a1aa425042cd967a0d7419582cd05ae36a46b48ebd214633021aecb3d06ba12845c386a5190912866d48d69248e33021aecb3d07020b5c5bd84ed0fea1fbc2f987bc859b1b946af4193967a0d7416683c902821a64808813f11ba12840c9413f8cc604fa250c4e721d10d760ec86370c2a4f942d7825f0342093472a425f84be0cac1d283ab014e3ee425041d981c2039c6ad856f1ae1068659e81930ada2e1c2568cb283270b5c59e86c109d9029e4428cb68017011c041800b013b04340f0400b80921f04048804707d610a420f8083090202e41c080690016141427d909d0ab20144053809c82b7365c64e8d4321463852053c317003a4b64050409d8c6604c41ae8f5f02b5002e05c8f67001501a66cc8e1f1942428c6a3400b9ed632ac0ce85450d5a00b400540478106024424083eb070232ac1f283ed0c8e10a420f846b0f82012420a928d11ba064c034810d013a029c18e81d907920e4435081410d320684023819109be486c66b41a18d321a6c80889af11ee068433241d98c8e23ea034d28d0c72185408c81d90f8601a4425c13109d60c746958f05072e0e223e1c3810c7218545aa8069857e01a2354d217207d01a60ff885700d1064e1f580490f820244214928d09023d9c1f283ed010623743898193013a029c3538e1f194237dc6a38e1301c6001e1b580068d4f33e44f286ad1395064e1f683e500921f040488429251a2374041848107d60e04323841f08d6105491281931b32387c6508e13109610cc1b58a8083271c4c9468f67070232ac0c98b55017e459435386ad001600bc0168d3a8d4f37d46fd8dc7232e326a005cef50cc2404435487c306c62e1c353800b19352d56098846883270ebc0598c9d18fe328c0c98c8e967b02d463d40b998f602e40588ca0935f00b4015800518f123ee15f846891ef137c273866491d7007408143b39ed631ec1d98dde91bb4b741268f58915f3fd425c47c18b8e0fac85a479d8a7a17ca275c79d11f6136c47b44e9864a2ea2273c4e709d613745aa419189d206440cc8e528f3722b43cd88dc8f3b13949f1479b888a23ca39fc441088e239a389c4fb1ef2137c6fd43c981c2039c6b5408381060124139804d1fd6185403e83ed07ca045c7d5823f07911b8e2f0868a8107022404146db9c3e37dc6cc84330d87220413488e48d4b02dc01680e1249a329a041c10b01051a2e05d806321b64452337cd9d21f6366a2b6c6a51ce506861918f048107020c0248f470341151669e856f1a95127e6f5856f1c51068605d8063222a02848a993388327033c21987128107012404184290ab505869d18f748107042c041415b842e21941d0886282ab15949a240838122191c240841f08d6064c1f580490262489404181a1022e0fb40aa40fb805a03ea0aac15b21f206140aa82d505ae085c6b38d0f277e369a0aac1551cea39dc5b48e7306c622aa0aac2d302c2489c0aa415b882a469424f831d12124b740c2817902b6085c432886708ba21a20adc25f02aa39d46ad8e791cee39cc01680e10d150556073815505a6056c0b0449fa682127a0d0c08302620244323848103260fac0248633082a045c1f682f506ba085c2b785450ada068487c81a7216a13ec7af8fdd10be17cc43945458ade4bb40ce44a19b7215bc6da446987120e84250435d9b2233d42348dea85ef140c27d81a70a890bd66f490c31bed064e062819322ca095a0c9c10b03250ba605b81410d361a7433286c31751064e02480c507d63d1c32a819305ea107c03e8639244a0fb40ed81d5097204c40629165039a075c9008615082a4b7417b8f87009a3eac29c835d05d2127e32a846b071212841d0849f0cde0b4c68983971d8119be6d78edd178a35d224fc0a9093e0b4c68944a1916a22c44578c4d11510e2646488c3118e21f45e588c085ef03148b292dd03b612e420a821f05ee015a17ac10b05e90bde3ce87910f461e3c626879a85eb01241f580c505ee45940ed81cd03ae01f431c920103aa18543198131244a1b6c7c3804d03563eac29c835d05c20ba425082f50712351c0718df687130e240718df91b2611a467b42f599f20bd46a38e1f19fe38646cc805f0e190bd60138f672276)) (q (ReplayFast.packedGroup 6 0x18f61a293de8c7347448078f348c6f4e8c2ad4629891e10a49ef406b9d9e01ac75340b18162368a2fac0b101663a8203ac07503c117ce29e926d270116fe1cb8d288af3414c879456f80a230da2b6c0050ee5156e27580691e29156680892148a070d2428181a724a913a62748ea68a8b15442ab886e8a634464282c3eb070113b66c68d650ade3622274ce59097a3a6a273c51d2739137e0a6801289930b1474544af85d20ca2220c4ad0fee110441944ad8fc621042228826894316fc316449f9bfa3a72062c0c5171911a645a84db11610f261748f131cbe3c2a1d9c37f19aa2ec2005c6150bc2002c31e439187da18a21bfccbf19be15bc66c435d809e10ba194cf131d4a15bc78c431d9f063a9a18dcfe901dd0bd610b926485d31e6c39f88b7088622aa167c0bf17190b3627a805685133d6c6f7425f88fa4c9a038c35700e1094628f852f06fd09361658de080d345fc03483a1117d01ee174807b248908d62b4863926ad08361ac88ea829f053c6ca41dd9bba0e020edc0e7183507362a492bc835706ac7c641af8a3e14c40f441a1839a076c29c419da68a037a0c9c5232179058627284db1525056e19d831c827f44fc21741398c2a4b749a08f690991046e2a6838480fb08bc7ec40678aa60832002c005084601f2024c5c722c50016002848500ce046c024861507da0f941f581112746477c03e85f502921cec2d780512262078208fc9b51356110c4d640a78a464c42024c11b02b6001402485f5014e0afc321851d0a5a04e40f3404982b617d499c8005209610b421185f70286029c242821522ca088c96e81a30956046c95a9339028604ec1e38161054a047c414922500923cdc54c85750e9e19743a3865b0e921cd416e813f227a0a5c0d0413f827e32f414c901912fa266a0b0c643170a04e6083868b0271012602380491d85056e00284850caa3c9408dc1130009029e053807d0846037a053c00502461ad4090811b006a185403e8423085a17d49e2852d0a56149c18e83e507d6044405582ed00e24d7a048c217108d01f68788004800f476406e842e800b001c00286150482178412284fd0a4e02aa03dc32f06523bca033c5f7222101264238974800f0014003804922d9001e0028049000e037a024c41f0846156a003c0670d6a064c1f5816107ca0fb400280350c2a178496c84fd1fee2df412c8e9f0a5a14ac8428225226201540288f47063a0bb49af805901ea01f409a81e7070e022c14a92010122001c024807b1ece384c70f8d990d523282024c4e912ea06bc10b804916f6448c3ef4007882a10ac003919100f7056c743400780f606bc053856f000d029e54c8b7b014e06743d587f30d6e1f420d7c1af0ade386c6528e571c2d06be6f38de51cae32620c9c5f700e9056e16b82cf1d65019e033855b02b6001420f916c82b70fac03386b502b613ec2e388ae82b7019c2ad83e507da0fac94586b500ce001401a8615082a11ac20f84810852191c06f85e125b213f47fb8f370a5a14ac293837f063a3f2417685af15324d7c112825101ea15e404586e3012e32ac08c8057052a06bc10a80a7033a15d43a3865b014602e47638e211b76335c07391d6814f3cdc05385730e921d1c39a865b02b627cc4e289ff13ee4fd44e840a78172029c0ad876f0d661c8c0c982a721e5067654c8f37033a15cc3a487470e6a196c05181a113d2263c4aa898112c631344c3419d817244f42dd876d0ece1aec1e2823904d206741d0894323fe283a0ecce891bd9071e67f83971c31068621f8a31149a4f84511419d95aa254c6368a20832710fc94e899c82b73dec10189f081f714f48c780a281734f4c7388b56814f246c272892080cf001401a86150bee10ac211842d0bea19141f5928b014e1ad49e2851d0a56153c2938569063a037c0e3815b15320f9405582ed086e09449af80f5026a018c04b8cab0232015c14a81af042a01242ba87470d8e196c05c80a300ce03ea05cca99017204fc3128f7b163626744eb87c710a501260238b9512ea211c02482a7006200bc733415b870e0dfc04283c680cf47fc033413f938a277c22e89d081f725544b1845d12dd02e648d8f7b124501265ca897518fa2a6402489e8814f108c8b68004814716ec9c040679462288c22e8a3c80932e544ba9297217e039c827914c800b01240028067010706941394067800a01241f580670d6a01d40b0825680eb0d247f2406787d6001404180490c2a18e431b83ed07ca156c235841f090210a405c8f7520be028c08c91df0b5e054c8988289234206140d181a7003a0164033831b012203ec03d813f03b2050434c869b2022199403a8027014d04fe04883b305ea067424f85450ade038c652905b1c2d028e30a80050c6e0fb41f284150092020c1f5855b083e120421480b90702191c7ba8639021a073c0ee9113057e097429c81532262468402881a720ea028a05cc6370c72185424b85af02a602e408c91a5095e069c281806d20ba0a2205cc6150c6e125c2d78639039e077481792bd049a312204ec721226208d2048cb3d017101ee27384e91e0a0c8c77b4069a2fe22b2023d35b074e4e62003c2cf05ae3ad2002c005008e012404191d923b609cc27e804d000d011e0248083000a3fac0f08049000a3fac30a93e500170fb41f2823e800f147429691bc800b) (ReplayFast.packedGroup 6 0x8fe11f839e8ca71e6c3e0462f844e0a5c3a9454b8eaa152c31746318552227a317c62f0c62194a3aac36721661f441b387550ca21fd49aa8e0925ca3ba407483bf1dce0cc405b90250fde0efc7738ec317d64d6a3fad06316a51d563e8865126aa1fd43aa8afe8feb3ba406f87f387ee35e23f7c23f16991f4632887208e9f228c14b888c8e431d3c39047c384d243aa3e0c7c108ea11dc78647c19c4a11cc70f47aba25628aa163c7ab058e0b146ef47ab9be60b446f1479d8b8642da3cdc46d08e211bc70e474f88da11c4713473fa3523eda390ce2b08ea3c5a12bc25721c90e7e553839f15c91c4e00d92ad01411b9e039836b06c62e4a372c07305de022427746db94860aa45a646b7868a49ca353c073065e0c8c62a42578d921aec3ba417782ee095a31bc8e30c27114c46245e3854e21c22b7c08b02764cda2adc2a905562182107c099041d108615393a6880b13c479942f791660e7c46242a3982a2122003c2a3000d0b3e929911f188502fe01982ce800f108c32a8405000e02fc17b8fdf2156075c0e9852b0d4e046c2ad42f7800e02fc39d84231fd61954202842109d6240403482f71d91108600380bf0e76108c32a83d7080a410c275935285ef09a444140bf8846287420280bf02264d742118655000e13ac0eb83eb19aa2984548846114fd02fe086935d080a001c14a811308461954210821509d6240436080bf03563e348b28f4d05ee178c9c684cd182615ba17bc06719da3c646e08fa508662c7a11fc2f7047e0e9c53644ed872a0e3c67e44eb8e263f6a257c53d1f4e2132202d15f000d0dfe29e926d10990ca62cc8258861f16844a642f7875a08fa144c6e7061d07769d5890e81af1a5c34c86832022449406b406b819e473a003c637000e126424b806b1322108c27d406b800e01cc1778637068a108c035811509de4842035cc7317f24dcc238932e800f045c211828900d60ca40ee8421080a0ffc31b800709aa424c20a83eb07da0dfc30985c505ee44a47ab4329821a18dc0358289065207741ff800708720a8c174428982260774035842305460a2408b84d50c6e001c20a83eb06ff335445a88b70f3a21ea144c11700d60774151863709da001c1f9837f021a12bc218828901c2345402e869283bb01ac08b850480d7001c7ce83bf068a108c08b83d707d60fb4299806b0d6e151c79e81dd070e4af40258fb10bc64d82035c423068a3d341f683eb07ae045c31b8007078e453c8ed806b09d614cc2f1809d0c511ade8a790d48cff2f4c9a9867f11951a9605481408c5b150483e45358a7a4eba290c461177113e614c92aa833712045d9413f89f204fa0a7c19b029d0dbe29f836e8a070d145c54243815e090a1d9c5511f750e462f1937e847f2b441d08a90800f108c1c881170226043413991d9000e48848ed804d07ae18b41f6914f13220ecc11f81328767148429a91bc8723045c08983eb0d4a043431b842307da0ecc28180dd0721140e8558fdf0a3a1ada1c8c10d0d4a1b6c1f58637072203cc66a86e51c5633746df85031fb64752372c3b309aa3354372871388de11c471146e592022ff47da8a8e876733541948d1505120ecc33a871508e245721c8c63707211b6e35285048d83037409846a58c7203740868113026114ce2908533070d1a2e336868f0cc710cc0774643825218f65d1910e8c7303046ee4637884618b600286528007000c8e746298a9a415a2d0c5a108b611544a545a192e2114c4ab4161a5ce129203ac16100e915b6961856d08c2117c55b456d958a118c57941679f363e84576404982ce0122298c221043e015a281c0e701c235ba1e4cfb3087508462e88b6a827f059c25540b1822e127a03aca9f152d002e058808901620014234800b027e01d41f590ab0d161a9c31e86290c6d01d60858074827f0444058c3eb000a42ac345800b0d4e02c409f86290852123c1e48f4d019a18e48b290ab09ce18ec2d0835f0422198a234c77301bd0f261f5862909ce18ec2d08429091e03348b29155044608462a6804d03461b0209fc3eb000a42ac345800b0d4e4464298863722aa04fa058c3eb000a42ac345800b02b6487c05886390702335435088a6816345540a2813e80eb45549a8400b801602241f680050016045c316810b244a01d42b6868b2156190c354848f095d01d6088800b8ada0fac3458005215601d428184e7070213bc90f800b042101d600293b1000a42ac34580750c8615b41f580b1068a0f0c8ed8211a1564e8c275806a81630014855868b00ea15b41f5815b091e08442178321016241a435240b1891e48941e440758d160014855811300ea15b434590bb08d60414002921f01be0fac855815b06520dfc68a80b108d2017477f836b242a19d438a915c88d333542344643869244445df86428d830e1c29b81571f611ade1a492bd09f516ae1a285aa8b7f16fc781468b800a15b434590ab02b6418489f863908563754352468b800a1adc2b690ab02b61754345842b085a34bc35246b78d6e0014826852d0a3a04340f346b7800a4134295843b0a3a4f042b683eb09ce10ac1df82e900d23c4a356ca23052e2712354c3450fcd1a9e1a48f488ab701242ad46a58d42021c45f46a19a4e3c1a337c10f093d12e60b284b88cc713ac7168d3319be02a45e746458b7617ca321c3c3091d))))) (q (q (q (ReplayFast.packedGroup 6 0x384843806a81270fcc0398b490126314c03186e9072e2ed20c8c287093a126c0c8819b270a067a0cdc19b18e5067e5d591d3107d064614380c500f61404638809d265d031604e849709323cec1a4920d107d01ee04e807305de031401b8039064a01ec1438481048e0d7c2778bf906f6067c8e98190848f01ec06282338096013c1e141dba69602741928039006e00d424c8c711822314c55f83b6833b027424b84990fe21fa426c87e480f7031403982ef04a200d401d809d064a00e401b802908d6009c0ce81ab00ea1b9c1b1837b17de2f0c070807a835700cc01c807305de094404e832518ba2edc1b186810fad06760628033007200d42ce85a90cf213b47d787f8818b3d1414380c509022fe40d7819d050e0314297851f0932126c0d5831903560ef403982ef09de0d7c240852f0b5210dc1a28497093201947a98185033e474c7b08c1517ba40ec11941ab89020d1403981ab06d61f9c5ce41ab813a01d49b9419f807e01cc62b81db1861067614380c5090231ca062c2870932126c0d581af033e01cc1778251013a125c24c80c517ee2fbc5f68363071e299453184d914d101d604e8499092e01d454a918b153903160d7819f050e11ac247841f007e02740398527018a1b9c1b18065189e2f5c5e28bc3033a1932062c52f0b5210dc03982ef1896094404e84970932031462e8075048729dc533845d1509031604e8073092e1264062807518aa0b8c90c86fd05e108ce2198b22818b0274039849709320d8c0628a95153a1bfc8c586df1ca231520d7c09d092e126427d41ab883e4f3a0cfc2870932126c5f9803f033e123c1238c5318b60e3c638846b0356027420f800b0c9906ae03982e3013a125c288830d09b22b4a0cfc09d092e126479d8349183e483416b8c2c818b0d8c1dc40bf895a110481984470fb9027604e88430226027605f91eb013a4fec8ef40bf817e0a1c2ce85950bf617f40d491d3018a0d14066819f0a0624240c8c07305de125c24c903b0545031614385fb0bfa250c0c882870bf6474c04e8595017e167421680c483232fe463b8c6118e611f441d40c5818a06ba05fc287017e02742fd8c18817f027416a8bf8813b01cc17788f50fda3d14143809d017e250c0e984990936108c9e785a3022e17ec2fb819b0d4e0644373811f0586074c14a849709321f8c5448a8b14e22a3c53f8b6f1ef6174c30583cd258a1db452788d1185e08cc6024191821a01cc5f98c5b185a06445cb8bd901ce0d9412140bf813a0a1c4a18bb31286147c9e0809d050e16742ca81ab0c0204347f8842d017e31cc3fb82e883570a1c4a1851f2782027408b8349035631cc373810d16de3fc43f1844108861f7204ec07305de23d44a18287013a1ade1a283c70d6e012c5b748f5822e13ba3f6c10d1fe102764ba807305de09444a18287084602742fd883f16e6045c37388f51e8a0b0e328800b154a1fb422182c3150923d624b849904de2a3204ec97500e60bbc128859d092e1654300899118e6027408b86e711ea2a524bac499050e125c98981a727c9250e215828691f7118c22f87fe91eb01cc8288c068b4723d49628bac813b01cc177859d0b52168c24b8595034a027216acc2305aa30ea47ac03100562eba280cc5b08ee2fca1dbc4bd10350c96027804d0a010bde47a82a9113101a617b80688317062c730430d864a0c3485383b680d301a447748f7800e002a0f3c1e12706079a18ccf65063123ae4088ba517820cf45c446ef88b6115456246659d423a6c6868e950dde36922dfcb3508a62ba22cbc3d715b60fc49c9840a861f0c3c2d0896708c225ea206c5910b2e1032200cec3055208fa1fec40107f9000e01686970d361a0c001866489db16fc1c783951a45071e27681c68fdf4b34166c4f3059915ae23f902a898b13142b5423f847e1fba023d35b08d6011c86541518a9a054246ed155117f2b6432a48b589ae2c9a392c34d0a7e1c92429c4d510a522c627a860482c314ec0b044f789ee0bfc79948af915e118422f8ab4915f2b0c2318af0910b4fac22f84611291130626a84c090af16cc2dd89ce90a73d34333484b8856122a403c5c308563cf418088069093159c990475b8eb64c1a31ad3bb26790ab60d982ad0c69199e05c8b5c82f305e427a92cc85eb06cc15382f48bdb3cf48528165050912fe2e491b887531b2c21043078b8217fa0c4c53d0b66136c2e593811f4a1dbc3b687370e461c7498684bf0ae24c1c2f68189060e0ea433346b98ede1c8c39b85cf097e0e3c99143d582b212aa1e9c56702fa134a142c54d17e1083e2b3820e846f1c046cf401389b6172c24a86110b6e09a41138a3705624ae43ae83d307aa1b1c35c8285046e06dc0da8012856316dc8c141f3854e07ca149c3db216d0406158822d02020a4c2ed902c8fe71fcc774484789b63e923a0c5b327021dbc3b687370e3a136c3a083f50bd921062eb85c1230120ce22e8acc8fef04d412281308feb0a9c5c047d198123b4a0c5c18b032a3962149c5c321ae08b485782928e9f1d3c3e0c299053a21e217bd17f05ed01c60e28070858f14f4864424d858e37fc1268df082c7294c74282c91d15055e0b181568f373f1485b80208eab40a488144b98a9212e23a9c5410b7229122c5c5bb044e162a1cfc59f07e106fe2a681931f9e0e1c0df81bb2089) (q (ReplayFast.packedGroup 6 0x3a8c74d832707ee023c6d240599bde3a94246848f00b20fac74a810b197e319c1b58c1d0d3101666d280cf1bde3a942198059197e319c02e831a80b33a946d284331bde034c61280590d523c8409988e300160bd2099c1330262304c102820705590166070846b184a0fcc035910b0d261a143468d0d00b21a4436780f108ce0aa47a78e8b040a081c15685aa87df17d402e8369222e01da1bcc43300ba2b82036cea51d4601b46b283f7021632fc0578c670d2e1a643419011225a473a036cea51d4611ec1b0813b091a1e64612810b01be32fc1f980af1fda0cd4198832d064e3a9c7508e951d360b9c203914506f201b41f783188b2b445465f436182163a94751847b01d204ec65f80af02821a648088595091a0d8468692530b2f0d7c1df43618d361c240938d6506c20fdc74d80d706be0e322cacea301d23a9423d80af02821a648088ea10662495c7f68d0d024e3a5a2c5c58b1aca09142c6c10d02c5162e752810b07d632fc74a86411d4a0dac808921b24a60cbc6868fcb1d4d15e67528ea308f6049c68680a91fd9158e05b80a91d42404c6864561821632fa04fc0a5013d14e661280e901ce03847518e7b1aca0ffe06f824b04820fb41ff82868a6b11c4352452f87d63a8c23d83272489149e0de829f20163cbc07b80ff0cfd10be1fb8fec856f0fdc6b6428b853e06f43968fd103460a2c0668057211644fa145c2b7051614d429381bd053e459c07b86190e5a054c04483811e8e0fac1f782f11ee2165c4798883119e0a743f942b78a6a0a7c95d8ba685173d1c29a829f0a4e0a2c2178561056e1942217c089053e42cc7e885270516459c07b852f0a6a158c29c838105fa19fc7ef904d0e7610bc390456381ee0adc33f4561853e3f44293916701ee14d429c85610e7613aa2b0c539053e42cc7e881bd0e5a149c8b380f70a6a3d1c0d186510c6e088c00280c90ca514e629a91411fa114d614f81bd0e5a3f440d180890a6a15dc7a982fd070114d614f81bd0e5a3f440d180891ea642e41c0452f8a560a7c293828b21523f44100829f037a1cb40d180cd0445149e0de829f01124ef488645258f5a1ee423087b08a3f0da48ea451b8d2e1064020814085d70bac21c4501884e002a19bc5f104da0b6a181c03520d5067e1eb8bc10bd224042e18303033e0a441f843038bd224045e083d70a52170c80483f1066e3ddc181884104924b3a277c2a70af210821d4c29903662c642be858118520ea2271c5b92701137e4808301213512be98a8b46895b14fc979449d82b21daa15cc551108d0986213814504c10a3e2d985c90a2d0626454828f031229f48ac8a6f08c22972147cf47057229f44fd92d9051d126e2b49344857326a47a38a7b0b760a7453882b9140e0a3c11382a9252220242e7874714ea44e426a8a770a6a297215ccf9711510a3e503893b0fb229ec1478a7318da29da147ca7b1276281c1478a79057231044d442b9857224ea147c93b051e0ae610b8a76851f0ae414c828f04c64a5c4d442b98532135453b926b0e8e0a86363865b1c1e1082147c5c114560a3c53e857f0a7a29da147c00b14ed06260c48a790c9229dc0058f5083131dcc1478189256a281a147c28f0936281a147c2b9051e0a84292449b9e8e06260c492d91275062653d82990bd21f6c3ec8a5d0ac64d142b28a7514ee19542358188893317642e1849787ae0a1a227c49309ca1c9a220c2a51e710f7e2e5874087874f3480642f5a4ce0f0c933852108be22ea015c07500560bd2130c7570b5a179c06e82bb27160f7c0bd8260886f0a6414e899e88370aa48d643fd892a157428d43e795c6085c4aa43e387ae4cea1e1c52111790ede5d29065035a23aa1bdc461119100a601483fc834300a40d0407d805201f21aec029225502ae01480aa865700a490e432580522cb218cc0291e810c36014858c80db00a403642f180520f9a0fcc02903f10b5e01490ce85ab00a486b42c380520f8a15ac02921dd0ab60149134854700a43a64289805214e2143c0290b5d09ae29e932284ab00a415a4251931e26344c393b5035d091e2a984ae833b067448642378b9609ac27185ee841f172c26d823727e507ce3ad81af8b9606ba0edca8707422b220d7c55126e906ae89c843e833f00a43d5419d91720e84465419b82d61d620c8c02904a905e614d858a82e7153440340c78ac20ab2062c221041d02fe1ed879c807f155c01f409d89063e72049c56702f101ee19591ae80eb0a640f9407386420bc2032c547233d00fe1538f7e8077009426f402982e6027424c807b007e00dc01c832500522fcc866883d1e8a215422386e50fd100a63728029007e01ec01d804b009e067403283c70dcd019601f802900f6042c7a28ff1017d00a601f807b013a076c01483f306b900ee04e803f064a012c027807b18e20f1c0d54029813a0c9401c86a7006a00ec01b802900e6009c5e38c1118a631c4070818d05c612f41448658807f01cc177803f08363eaa01fd3fb007e01ec14386b723bd00fe032803f27f61b9c03a403f80ca01ec039849d093606bc5fb803f004201649fd8b9b06d601dc33a871508e2027424b84990c2e2a2454589ad1796113a032c28700f60274039802705de2fcc01f80c518e20cbc0c8835f04a213bc1a29119018e01941f9805717b206140498bc7005a) (ReplayFast.packedGroup 6 0x4752058c089004501ee011835f004a098c75180eb00f6359402c80b100b237bc23a91d480f70094011835f04c601ec6f780e320222ec4058c0b1197d038e01280cf01c501ee067807a81c71a1466d40d78a3e3a92011c023197e009406b8def01ce014402a800d1d4a0f04750911b0a3d008e01280d71bde039c076802300aa3a94238843305d60034411882514fe061402a91bb157a3a841d1839d2489035e012805902b6359403dccdb00631a14348820702b603b403d8ea480473a6c0118da5006237bc01280591aca033c06b80e3197e3a9434286910866060c0928e8b022a03c413c8e8481c7009474d80311bde008c6d280591aca038c752805d0e19035e02c8cdb1ac900c6011802501ce36940998e9b00a201540068ea50062343406b83c11d4100c60188cbf0046369402e802501ce3a6c08e870d1ac90476012813b04c605c206bc2e120524922018c0250276098c05840239d36009413182051aca038c08e80230cde32fa011c0251d3608146b280e3023a37bc06b8ea50062061401180af06d614bc74a411d9aca041c08e8cbf1a1a0e5c1fd884e840b009413180590c8504ce74d802504c604cc02c82050c863692102c0591bde00940738ea506be098c0c2820508e201646f791d5028232fc34e86ed048a3a5412592191d410916018802706464912102c0591bde02a46868171825a18f2099cea506be3a6c0128c251aca038c0b88def01ae369423891d5178a32fc05b81331d41035e6b28def004a038c13183fb01ae3434095863c81af3a94054853501ae15820b8c0251aca038c74d81711a1a09146d283fb072e0364344867d245e0812122c1711d4a3a6c0c1cd0d00be00946b280e30e1905c60128d6501c63a9474d811d1b4a0fec06780d90d0a1a44103807b9b4a017403d402fa4a20e3c74d4025830a014402a8e7b1ec206940d681711bde060c122828d055a0c6c2748ea1016e38d40128e59005e0034752911b248a03a475183eb07da0c7496984b7099e2ce218dcea1016e06b412281a51c6a009402880551ec239640178185001a3a9488d924501d23a8c1f583ed1d2a0c7425b8c96855b39ec0b88def051a3a8405b81ad030609140d28e35004a014402a8f611cb200bc0c282ad1fce1a74170c3b11d490ab6028804d00aa003407080e91aca3a8c1389092851b060c02a800d1a5d093e0858da4849700348e042459d4e0034199832f1d42470474a41839cf605c46f78cbf015e069471a802500a201547b08e59005e06b4753818504963a8c0c1832f03170fac74a4183830a39ec02880551ec2396401781a51c6a00940b88def197e02bc0c1818b248a07ae2388ea4831737bc07082451ac9060e0b88def197e02bc0d28e35004a014402a8f611cb2053401781ad1d4e0614745818b1a1a060c6b281271b4a092c75183eb1d2a07ac33886a3224d092e074833508ea49120c1c1ad034a38d40b88def197e02bc75380e103063a8c8fc868903e30fdc06c418381c232fc05781ad1d4e014402a8f611cb206940c28e35004a00bc1f581831d2907ae8f28cbe831702bc72c805b241219ec355916a82e3044c08888ec82b701646b280cf015704146d2407b8cc6369202cc0591cf601ec0898e85049e132203dc0591cf6309403d81231ee204440558253197e3a8c7528e59031603ac01780230246003460b8f9d014a02f47508d0d206a495a03dce8b00b239ec08982c51d09016661281051b4a00341228e8b00b20ffc08982411d463a94742828d04f211b444c4059824234341228e8b049239640f881110e7232fa006c0591aca00340ad8ea301d639ec122815b001a3a8c0748def028a01ec006815b1d4603ac73d80e91bde01646b2811304823a14146862b0e9d056e00681eb1bde039c73d80591aca309419540ef81be359203dc07b020a37ba03dc07b07e601646b2800d008a14e420f857880f701646b2800d246237bc246848f01ce162c73d400d80b2359403d8ea3055a37bc0068da5091e056c094858b0c7900360ad846b055a37bc006817101de34320adc0591aca0ab40ad417181521d54352400d855a01646b2800d02b74e4406f400d801a03be02c8d6500f63a8c15680ed05c23a9421980ef202603040968035184a056c1208249049629440d284d109d21c4c1e482c325160c74591415b855a18f2077c12d080648ac00e91f11f9618f2006cea500f63a8c21980ed055a37bc02c8d6508d6343409a805f0d4a0e5c34b8e9b0d1e19a4201815b01de12ec1298245001a39640c5817085c3123c156c07b1d4607ae20f8059055a359203dc0591aca01ec0f582ad828a037a0f5c0591aca01ec20a83f3091211ac0f5841906420cd480d8ea7034e044408981e083d701646b28c25020a3a946d2843308d61c1438386dd0892112c30d81eb1ee204440898cbf1d0a0dac74a82f1045a1d3a0f5c66b0d1e0fcc752843300b23594235812301e2119c1548e8a811f07c472c82490c7901ee20a848c80b3023c02c40779d420cc40728da507e60fe474d8111197e17d402e836900ee19d438190a107723a540f5807b05c24a7c753408f9d4a04146d280cf011e3a8421983ef040f044465f408f88d6120c7518ea501ca0fdc0478e95065a103c6d2903d001e1b841b58205820e32fa047c08f05ce034c7bb93872481023e082846b0906))) (q (q (ReplayFast.packedGroup 6 0xa6440486d30eba0cdc16c82db082e28dc79480b5066a4cc206bc2990f660b642c08b590da5030e2db85b513e5030631a91fe816310ec21c852b0b3e18ea055cb5b22a219247f0852b01564d1448740ab9fc214ac856807b0156268c52a8a23142209a429f83a125b24d1449a92d7267a085c36a40ab9fc214ac91280ed00f64b649a292d7111a09a412b90e502b20f1436882d9042a44dc08780a6813f135c0b040958376006c5ad936c811f2ffc605407f97fe280a03dd1590e9d01de18489d080e732f44da405f852a12849aa40118022016c4ff8ff90b89016e02d805f13b901c68588355067e02248a78dd505f6054202dcf8914023e044d0888b00b6273c99f89c30a222484036c53d0751016e22e89c2802300447c089a080b315441d3934d082100460088f4713fd004614c801100b6185a008c05f13ba00447c48a008023222c0a2805f13ba1f2c3e68511000a122c1cd80591366111486f80750ede248437a93390022423a02cc05f00b2277202fd15911150046177801080b7222c2358f47143a193a02ccf4713fe270c02c8461140101664e187cf051626847fc86150a2214f400283a9124215a40dc82891116051499c801106ea122a02ac40b081a0f5c9ca909a80a306540cc8572808b108c0054043a7f21882012cf47004900c62f38ffd0302159c8be81c5072100964798527113223bc441913d0ece0f148ff886b004a489496c9352805f01fc038402591de220c293889911e644f43b383c523fe21ac14d8227004a14f4076909f25b20bda012c5bb110500462c8839e801f088c006c00d002237bc007802f002237bc0828da51d4a009475180591aca0e6c23c80772055009675280111bde003c0068f9d004a11bc7504025802237bc007800d004a00be7ce8ea0804b0e6c007800d002237bc01788ad06d2009465f402f802237bc007800d0a0a009606181488023003c00680111d46009465f802f1d423a9488d83690a0a22b2017cea508e200447518345004a32fc057800f0a7200340a08699202200bc9299146805f3a940128cbf00223a8c1b5818a804b093c01280111d46003c29c802f1a1a017c75283eb1d2a00c40f58141022e1a642ac8cbe80633a940178d0d001e14e40068e8503d618ac07687990e16058c47982a50c3a220c94d88991e3e3f44174402f805e3a8400785391d4a446c28f8594805f0044751800d0c7100960578cbf001e02a46868063013d0046007801107e60fdc0774011882a11d4006800f0022233a011c68d0d061c3c28d4011801e0034752806d01e648e46d2400f804a37bc011800f06c23692007c0111a1a010c75080251bde00bc65f80312022008c751800f1aca00345d8835f071a3a6c1fc847526c9010e0118ea3066200946f7847f005e32fc057800f085e3592017c02f00463a8c0078e96805f010c346870f00463a8c0128def001e3594070802f1b4a15ac750824b1d2a3a94196847b083100be011802e8087003c6b280251bde01ac12740318d0a008c75180251bde003c6b280e103e1008e011802503d637ba011c0111a1a008c01890131d4100c60088d0d004a37bc0188da502561632018c0251bde003c6b280e1006232fc8ea8365031500c60078d65002234340128def004602ec88e890906823a6c74a83fb245239bc035400f802234340128def004600c42b190131d4211dc752800f01764474484832106823a6c74a838f05c60d8c1da86ff0dbe01ca007c0111a1a049c6d28025025a00c46f7802320263a8423b8ea50866158c7458cbf0a3e0da41f780451762003c338866d0cea0fac36f868f0e061c5474a80f1076a113416482f304fa0e4c1c5865e8063004468681271b4a00946f78ea301d211d40218ea10062035c65f40319d46010c75083310062004468680251bde11d4019800d1fda0fcc23481170a95010e01880111a1a00946f784750066008c060805706420ce474d83f51fd900c60088d0d004a37bc0198023001a029405b80571d420ce419f8e9b1d2a3a941fa82e30b2e234a008c0251bde00446d28051025235940708ea50a6a1a6480880310152010a028c0111b4a00942c68dee8087042c1f58ea5197e3a5402d9214806300446d2802f804a0d846f74011804a0044076808b0261004601780251bde00440739148802300bc152801101da00946f7800d1d4a489429a847108661a5c34c868f0dba03c48ae844b26b22752017c01101da022c0128e8b011e04ba008c0251bde309c33d8687002200bc6b24011802200946f78c270062092473d4031a04e1a5c0128def01ce00c2008ce5900a200946f78c270cf61aac6238e350dbe008c021804501d20254751814b00220fac0b492431d2901460128def184e409c34b80318a6a3a92017c0e12209009602c8d650046009475181051b4a00c46868033017a404c48480571d423a6c1a083fb1d2a48a436c871f005e3a92018c0251d4601646b2802300620fec74d803906764a52018c08b020a00947518031068a0d0419d86648063008c94a810500b235946d280cf00723a6c1cb80310d12036a018c67d0dd648bc924830b197e3a841258e94804b02ac02c8d6507ee033c0188b9e8047008c6d28105004a098c0118da5021a127a011c05100aa0034011807b016237bc08883eb11e102c6011835f004a039c0588cbf03d6) (ReplayFast.packedGroup 6 0x3df47a383bf042a2a3c5a58a4726c62b3c754853f0c2215541a6874704be317c125873d052a09dc04682c11de1097e45f865084973d1c7be8a4703da3b9c0eb823703fe3bc4154915516a502367be8f47011a3b9c0fdcf4726a902360f68ec3047e10049b19379058e0a6437b8ed3036e07ec0ff8e651a361ce40568ccd011a075433d8e450d56311a11bccd90e7234b200cc2990031084e84d8f771f3d04f6133813d05b506062b381811e3a092c1098315013604aa0aec5d9131503c6213848a811f02dc12f406181e203ca021cf7b0ece0f14141876d0e3a1dbc39785b9054e150402181b30aba136411b865f0c5a4aa403082e502b901fe047807e854304441c3428da3c61982142cf47148d016e2dd85b300b5094e146817582fe05d44964085810a00d20bfc17f1252094c495845d124d094e1508253126e4ddc49a807b122a05fc49485cd1fc242b449385230a6e2494795876d0e3a28dc26a89310466139421f892f0272171c17f84b284a705fc4948463124d05fe156817f125a05d4159817f125a0a842f489310c36111c1d683b3087e249c22d93f7126d05fe150817f124e186c2f486330c9a107c230892b01e248920bfc92712620a842d9893707ae0adc20f933b060a17a40f9843f0d6a0c5418985650bbe3f3430a85550322094c48a85c703324b74142829d09aa4a340bf80fb07220e840408924856f0a841348914856742b449242a190c20acc49482a126ba24aa150c933054224dc2308926856724cc15089370566116449642b392660a841598929124e118c49b42b394822182156cf4712690a8649382a1125a412430189310a0219240a442a1851a114c495428da2b221820bac92b08a6249a0abc17502ad07460e8908285170aa4450428982560b0a142c56504f34b749ed90fc84e7155c0d9844e84e33e7408c426188aa1184530425788d63cc459884511625093e07c875e8497037497e42498a7a0a641538075042e08d4369874705ba11f499e423585320a82119c53d0b664e3c18487330e6a07cc32d874927020b446cf42078aa20a64423420581c2408c06c41f180720b5a0bcc217001901c60d981788007000c03841eb800617b20e3c003051506fe0018260835f000c1e14199800640320cac0030fdd063600182cc82e7000c0b9418b80064a3a0c2c0030f35060e00181be82e3000c298416380060f220adc003256d01f6001807c8297000c2bb4149800640c2099c003050904c60018502825f000c94a412d80060c62032c00300c904ae001935e8253000c1f0412780063d4a08ec003254d040600190b280df000c037405780063c8a027c00304e10136001901c8097000c398403980063ec2010c003004100d60018056802b463c101400f8a764eb2001c015001e000c01a811d08c21fe201ac11d0006052440b400f80060fcc0a488fb0007013c025804d009600540018815001e120401c803508161174410404f8466000a026d0ad1071012e96c804b001e049c0018015006a121c324864720ba0e6c0268235268901363cf87870a8a1e943d18781053216cc00cc2170be5003e00c874b0ee61e04007879e8033006400a804b009a013c9c88821244604bc41c845d1029006600a804b009a013c0a29222802b000c025804f078d000e00180150032012c026804f07b9006600c800f0a4a45643c0403381ee040200cc033101900560018014802f107c0054015802a005c00c803316ce1d2c00787ac824f17841598126806700e401986a0824f08b481640378e8a4e7a001c12b20ba04a4096800310a204740028133103611744154003809601340958129009e192487c8033007204b4098803702960e5c1ca8e69024e06340b1815b0606121427681c70152038429a800309c21374288416380720fcc22e83f702e23c020a5c04b009a04ac094804f0c9243e40198039025a04c40a5838f02c60fcc22e83f71a4205c6005879f025e20c20b1c037006600e40958129025a012c026804f0c9243e40a5838f1a1234940c68333026211ac0ad8303090a071c05b80e1000605020adc81d09b6207a0a5c039006e00cc0938d0b097a347a098c033006a04c41cb838f19d504c601c8033006a36041ca8ce8825b012c026804f0c9243e482e8039006a202c406880f09b6047400287f90f7e09cc13482b71ae104a6094878f0252201409591090ff211448ac87fe825304ac01c8035025a04c40a584570252102c8ac8816825304c422b80050251052e3cb918708ae1e42098c82722b20092096c12b007200d4229845d1032177c901412b825a04ac22e815b1e8e04ac0a5812d026200e40198819088613b2098cf470261056e095812d02b60474230882082b704ac22e812c829704b4230885c82573d1c09581318606107c5f3864e825704c40a5812b104d052e096814b1072118c40b414b825a012c026804f025e488c2318790829304bc2094133a44a0414245413188d604ac1b3412f806600d40a293a8825b20540968805025e1ffc08e9159082504be40a811d08be1fe2096c81508d604ac22a87fe8257489407c87a8825320748c38830824f00e40198f05072e34aa092c13b05b9047620f8302801f012c02681ed042e003a08ac555274103c6082848c81df238c47284e511bd03ae89f8f4881c7136c0d787010a0d036e13485b30b9a)) (q (ReplayFast.packedGroup 6 0x4d142968ff70c92079404193450a5a191c4fd8145057e04d437181190bc24ce47fd92f71fee07940ac86490d6a022c14a806d00ee47d42a7852b04b2010411285ad045e0074010809700860e6c240900705de0cfc25887c9006a01240a781d90c8a214a0a7c5110b6e08ec35e86bb0e5e1db40718f7b0cce12a2071ca4b09de25fa021c48b070a002c21483eb0a2207345bd8aa5153a250454a87eb0086283200ec01d05da3d3c85c40778a5a053c8f781e480db051432389fb0c9200440d0800509160e6c03b843f137e24744ec806d13ed01de15c80e300ee27120d0c9cd138211744ed41958aae155448c417784c60a54169824c8243175c268405389e6014c2b38849032a0c440be802081af048406b8177121106464b7845312a9063e51e84531445060e30b86ef0b7d060632485011ea1023e04793c882df16cc9c088f8814f42a404480a682af109c7a840af815e3c740e081c5258d053609582f082870a949b64095812a0472091c7a104d21e0a090c5e721ea096a088d3351149042e14e864d001103a62e1828707ca1812070cbfd0b7a192c55640d78bce3e3a06acf4d0602151c7eb8387068e34ba067c5d5060d032e269929f099902f630882ae8177085c06b40b78b8e137a059c089030502be15d81808153186c03d40a186a645ea04ec1bb02ad004e14b801280d7184415840678abe1ae2031c42d00690176452829b122501062c88328807b11549f64023883e0152004c009019600f46bc80cf0082008c02e8eda8047008c01e8d7907d63ba41f4806680bb00240888ccd00ba3bac020803d1af2033c345803d1af22a0c90a40419dd61a143488009008200f46bc80cf00ba198a011c00901963bac0118edb07e6002401e8d79022233341b5805d019e10cc34a402387d60024020803d1dd20fcc0048d79020a36cc1bc8eea801338240598e0900c6008c01e8d7901c2050434b86990d0640448fb80d51b6600240858eeb199a48540504023807a1fcc7748e09007a35e40708023173e01ac0048db302163bac6668c67015e456a031c0b700c63b9a01ec09d07da0f9401e8c3d06ba06443e8409d813a00f406e8773091a45641b34063987a02d405780a91d0a333468d806318260ddc1be81f8813b00f4704809d016711c4775409d81be00f49c88024807b027477480bb007a3b9c239810501660e3c1ca8ee11a36101c05e812121da41d421e874b09124d4a059c1051b660274774803d1dce0cc423981111dd633341b480b3203e48ea01ec03d1f3a037405d403d807a032e0828db2807b02ec07680f31dd6032c01e83b7086630f40888145199a3dc407482f11db60dac45540e9848203a201ec35f013a3ba405d846b1dd610cc1f984490e2e1c643848673007a48ec020c111199900f6020803d083102ee05d80de820f086414640bb8246048468d9231013a3ba42348eeb1f8e3b4c23681450222050c666934f161e07b477382cf06be0dac8208eda813b02740a280bb01bd03a63618eb08177107c04eceeb01760374012846f013a3b9a05dd23101be04843b98d1b07d63b6c7758111199a49e491983971dce0d9c770834505d502861f58eda80c7018c05d80a1029a17ac7708107001a077c722818f017644543e485ab077e03a476d414d8372041c00680bb03c644543e48edb029a3bb40cb85eb0b560efc77080e99dd211ac0a28e09016a03a4122414d868e069c88e4107817607547228c131f8607b40fe8eed0f9217ac7328edb1dc20534893912102dd019e8508ee0808f0efc7a38f7d008e4b643288067020e068450f900514a906867a381a116ee116c57141a1842a06843b8865d200a2b9414c82a905b20b7415d826308ee46720d0c5430341041e553845b14cd019e7be8f47042a019c083876f0ee21c8c32e81ff140a284429e811483ff080429e811514da0a642a982a913f215d2083c0671efa3d1c10a810703fe0806556845b14d507fe29e925d197a269c4db8621022a0aa40ebc57b0b0246243a24107942244f44ca40679efa3d1c03387470cb6041c0eb8a23227a265a0ebcf7d08a6116c22b8a3f26ba28ca083cf471efa019c3a3865b03ae0eb462f8c630a7e041c77881ff069a1cf413b827d1dce36f408484ea83ff14fc15481a115d5075e29f85530aaa08fc51281a1888e492a033c215273e25cc98a8066820f0eb46328f4703da08540ff82011a5a08dc39c81d703423b9c1a581070e8e4e7c14c823e820f0eb462f853f0c221bcc1b88447047e1cf413d8dbd020e13aa11fc5530aaa2baa046c08d1586114455a408d88a6115c5784047808e279c0238f7d14862b3410a808d03f60b1c7a3916f0ee2197411f88dd169a11842318b1d15f6108c951423f8caa185c13482d922aa1b6a023c2151efa02340fd82c7047e29842aa824b0ede1c8c02385748497028c4d64047858e298497f84d518fa0e942aa8f7d14161f7c3f081fb03724cb4545826f09b6152430b80470bb61704941916f02b21db43b886bb0cba1dac15682630802181499f800a847f08547be808d03f60b1c12588011006097c3b787710e4619741338c7d075608fc156849b08010ab616c82dd01ce0144922423f8aa6154411f8acb05821ad2133c5070aea13542a891391595097e05189ba8497085475487470cb64e047bd80a300b6278c27b8170811b) (ReplayFast.packedGroup 6 0x182215ccf4720d90ade7a3906285673d1c57a408b9e8e022a158cf4716c90abe7a3885a855b3d1c4b742a19e8e248a146cf4712c50a2e7a38a22850f3d1c55c427d9e8e232213dcf47138909e67a3887484ef3d1c573426f9e8e2c52136cf471695099e7a38b1e84bf3d1c518425b9e8e268a128cf47166509367a38a3c84973d1c4f542459e8e2d12121cf4716a509067a38912846f3d1c45142319e8e2412112cf4716f108767a38a8e841f3d1c567420d9e8e25e2103cf4715b908067a3890a83ff3d1c4aa41fd9e8e2c2a0fccf4714b507ce7a38b7083d73d1c58841e39e8e2b8a0efcf4715d507667a38aac83ab3d1c5bb41cd9e8e2b1a0e2cf47166d07067a38b2e83773d1c50141ab9e8e22320d0cf4713a1065e7a389de82ff3d1c4fb41779e8e29aa0bacf47128905be7a388b682c73d1c4da414f9e8e23f20a3cf4715ad04ee7a389f281fb03f4086810880bb3d1c02e888e81fb04241ec915702020834075c0fd01d50276117809c826b00547ef90ab0a3a14ac20f83e31eee051c24482a11edd008e7a3846b2336008c20f819f01160182091c123158a114455b4129834644c2091c45708a62bca07cc0f9021104462ad8110816b02d44474109864a08bc0b140378aa2498401b40eb82560c92071c0dd015e084a06dc5e7092d02e615482ab02e90126177839b22f21cac28340418092010205bc4d509b602aa05ac2a910f100be07a809b005d02ae0d5817e811f239c1bd89128117193400a865480db01b430b808b169e2442045c06d0c2e022c1d388c681173d1c4878011227a1dbc391806d0caa14f499e808a80db01dc047806d1fa9023e0088f47011e243c29e806d122202ac47288a1044e0a6c2dd828b17d6427c97888d6815701b49f38910811f243c14e829f001101de7a3890e80db231c00a806d002e1232036c06d11ca00547a3890f0a7a01dc86c88a10752022e3a5887280ef0424004829925762282036c0152156240c7a583590016235c463831f06123c2406f83f71b0501262d6822f0251010e13c84fa8083179c186401da5b2094a00ac01513f6191c32492d9003a010c0bf889f0092296496b841f07c602ac4d18305008216dc13481f302d901264fd80430c92005400e889f0a7a4b640bf821700b6107c1f1830500920a7405480111332083c0b640498aae085c9c085f30ee20e6c32e8fbd02760b7c75b88a080870054323804312164b6400e80430092150c2a0806d0c9214442d9801500ee41ec99489b080ef150414c89ef23fe3ffc0b7406d928241ec4bf4049802a4b640218871002a4b6402185e30091010e00a86470c92010c153821700da14f411a929b0d621d1c008803f25a2081c0b584d525ba221a036c6490c8e005400e804300da14ec29f846b00ee4a644f9907b136901de5b080b7155101b63248647002a0074021806d267a0e6c446809102763ef2036c7470d8e47fc4464043a5b2217c96c8297044e010c89e85bb0eda1aec03b887280874b6443a401da5b200543238649003a010c036885f10ea44f42dd876d0d761c743be886710e61dfc13480db260e0a9435a886e80db010c15382170aae01b4008888d053214f42d98235017617cc7d286b10da61d1c091878500a209b4047802a80db4a648ff86cd0ee244f448740438a22178c021806d121501de134823880db16cc994888880934a6c4444043931a247c3db87b512be0a642dd826910121734369875d066e0b6416d8a371e5202d40cb83350439010651e9349133100764fd8015113e192432389fb002a4b640bf88a1114621e400e9349260a10fa00ec8a11146227c44a823311250066854808907020d5c1a9814c802b192400a801d01da0afc35a89fb003214442d982bf1ff6178499c8a4100860124516895f160e0a649ee85cb0506150c2a086c903120104580404980da012422e8a1e80db11744a8404985320f342e685b327ba0a9c285822708ba2702021caf1105e25ac4168a39054e036c4ed40418e3a07aa00cc015057e3fec3238ae3165e290422e8b10802b007415f8ffb0bc24ce432386490d6a27ec00a8a411ba2006422e89df12de2ccc94c8a3c8033271457389552532288a00ac0ed028a0afc7fd93450a9e178499c8a410a7a002c245839b003216cc02084db002a15c43a4871d260e0b14169817701d63832020c53d087e4f744a7896908ba257200cc53d008601044b68a3b00b60062021c53d1442254c153929b0021010622e8a2f0752258200ac53d002900760a282bf1ff64d142a7852d0bc24ce47fb86470c921ad44fd813525ee1b8c08c8295003a08540f2815900820014245839b20e6085c1298043002242044b6898512c24974113863e8087010c29e805b0c421dbc3b687230d7615c43ba84db1239010e4918963130e4ed42db82690b9a136c870404182b227ec32386490a2206842db8269047a1af435d87370eda0104128927114a90106288826902b23cac7bd804100ca090a020ca4b12fe0a9c118401d857e192435a93451fee051409a86e313f604642f093391ff64bdc03b82950116153c036801d1fd644fc0e98f4904b212d411280410a22038c2db80430f863dea021c9fb0c8e2954277898c808327ec3238649000a122c1cd86450172141c3a487470e6a1b1c12891ff144610fc3b18a30803b051415f81350dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x10417788e9211e3ea4551408580ba01c6179824080bb01a4038805d215a148202ec05d038e01c2032c08500c901e6054938080bb229402e88db00e201a485688e9111e14f48b7876d0c16089c2dd83cd25c6241c3b383c50d761dbc60088ff23fe0bfc98a887680e301a403c8143033a11744748f3f00d2223c2dd845d11d214f42aa88a500ba45bc113876f0e4615d410a92251fc2047407685230a5601c484f8877054a30fa116c53d0c4e30320a1c07901ff118c03440fd88c2220203cc8db00d211844668fe106b614ac29b922501da14f408e80ff10fe22542dd8071044e0a6c84f814310cd01a6116802500d222ec03c8459119501e607e822d118a0094045808680d3231416d829d045a009413e830d00f242b45b688a700d221942238c6a80f309f414e88c5119603f4463906f00f2230207ec0fd061b0a744fd822d0cfd0b6e186827c853b224c11680250f1a1e2c13e829d10ca0924462429d853a4b64465429d918a224c154827d015214f4116802508aa22f443e85bb17d6089c84f92f1117508b614e823b11960c441558865038608b430c8313093241bc16d4313853a08ec4658311055621940e188c3045a09f405488c511760f7c463832505e90c4614e823b119608b430c827d0152231414788c7093222ec2e88517061b16ec43e429d84fa231429e8893053a232c00a82650e960a94432929b10f90a76449887d118a09f405482a9051e231c29e8b5f10ca11ac2dd8beb1f8222ec46188111782024c0cf83130296049c425426ba15a0bd2119c0a91ef6197c2a08b8f0ede06cc7c888e10e4621a42e4913911ca135427984f511c609ac0a5839b01e104d613181350bb64f4209ad2cb21560b542468269026a06ac444888710fa08cc43f410981da0422080c2a726b102a614e810101520c3414a8fd311010c360548295061a3f4c14e846110f90c360548295257602a414a8fd3053a223a08fc11f088a111c4ea410181520a54080403d807a3bf2183c08b0ee502a621b8299053a02a45ff830713361f0400bc015002e3d42054c299053a02a4185c461132d0c1e14c829d132e0a6414e845301510c0e2af900284df25dc7f741338b8e0c0425c813307e1048e0918b17060e0c0c517826f0022215c288853d24ba15fc3b789610e4606e40918b17060e0c0c517826f0a7a15fc4b0855305523f04584932d11ad0c1e1818a2f053209ba058c0150161048e46b812322b22bca091c307002a185c2188122860f1dcc46b43039f2e235a16ac06d0a210ae651c822713b5099600a9000847700545a041db802a04d49c841b7884e005409a848c815302a44cc415f9122057c50981b7141211545058a4108be06220dbc891140a4d740c4815f08c6284a0afc89102be4564504415f82be28120dac0151ea1057e2298a0b023700543b9410ba0c212341298217001a029e0648606807727840e2829d0076071c14f8a870a86029c0858b31001203442e1811b211625c208dc1c5227a1dbc391905925a2098c26a917105a9042e01d829f02160712053c03b037a0a7c220403b838a16ec51f811b0362143c28981b312e22cc489e876f0eda1c8c38e803b166a09a498380a681a310ac5d3403b80760714598913d0eda1aec3b78723147e046c0d989710a26143c0d88227053a16ec11d815901a2135489c84ab116a2caa068c1c501f615cc10a8f93150e0eb42158b2080770714598913d0ede1c8c51f811b036625c4289850f036200ec053cb2b265a23a201dc1c5147e089c2dd829d166244f43b686bb0076098c11c403b838a2cc489e876d0d7628fc113829d0b7608ec0e28a3f044e046c28785bb053a057c84f8b31227a1dbc39b876d036606dc289815900762bdc0e2811b0a1e0a74598913d0ede1c8c28985c302ba135407d85730736085405381da80770ae497180d1079e170c01d84c11455057e0e28b31227a1db435d876f0e461cbc51f811b036625c40da81b70a26143c0d88227053a16ec41a883705720a947fe8b2b06062bdc97183cb07a20f3c2e186570d3e0fc4177823b047245d4132815e860728fc08d81b312e2144c0e28b31227a1dbc39181b10a1e0a947fe8b2b11d21db435d81bf16422b2408a83a7275e0b2c00784d50ed60f54593411b838a046c3b7913d1661046e51f8227038a0a742dd811b02b22cc47d6913c823728fc11381c5053a16ec08d827f0d921b343b886211ef6150c5938a870d76300208dc723147e0a94153897103722cc41818b2b092a046a181c1c50a7a0c0c7fe411b838a44f43b3853d03720a742dd82b90aa249841a58ac918562a1c0448845042a17cc1cd811a86071554564407b820201ea0fdcf2d03f60a5c39f408d811a2c744198afa85ff15543978723094a15c497f815907360854053409d8a9a02241c383810072027409342fb81ba362a04fcf37013d0bde7a38dd0811f3d1c04740739e8e01ca0c8cf470321063e7a3818e85e73d1c838410b9e8e042a11fcf47047d05767a3815c81873d1c061407f9e8e01fa03dcf4700f50bb67a383e685d73d1c9cb42e99e8e214a172cf4720410b8e7a3936285c33d1c3a741dd9e8e077216fcf470d5903867a380e085b73d1c1c4411f9e8e047a169cf4705d10b467a38a1c84573d1c11542cd9e8e2a62164cf471fb90b1e7a39066858b3d1c83942c39e8e) (ReplayFast.packedGroup 6 0x16ec113812d213e10cc17a88690466238492f88de80bb01b4020800311d201dc22288b9111e01a42dd808d0a7a44f402e876f20f623fc17f84d509ca2e9416a4077800623a4036888f00ee089c46d841f008202a4860876d0d7616ec09a823880ef1174034406d800619fa015c0a905520a3a001c275008202a400185bb044e023429e913d0ece0f148ff802b00da044443b909f051e033a036c02b0082000c046913d0ece0f1404280f3012a03b415290e480574b640018041011a44f43b383c523fe1db435d877d0ee219743b787230dea14f411385bb01521dfc015909f04fe03b428985190162009409e806d1e42218a036c53d088e0eb49cf826f06da0dc410d80768057010489e8767078a47fc3b686bb0ede1c8c29e82270b7602a41528265004a01a408a93af059613543b581590056218c223822d05de46d4945886c805708540d78f928007023400181e304ea0104054888f016a041c147877700da1b1c32d81090ec9000e0158041004a111c43d8003021a3c82015c0c7008202a442687671e4e00ac42f80ef020f010429e82750152223c05a8f9b0af6161c2e8909f25e221fa015c041015221343b383c50ede1acc29e8b5f050600ac07680b10f4d031e02080a9109a1dbc39186b30a7a0094063933d00560e6c1d690b10f11033e084806c818f009442f92d9009a223a03bc32f020d01060ce804100ee17240e080c702ca3e62063c08d018e08dc06781c3033d033e13c80c7046e033c0ce804100ee45cc837814e818f1dec0e0804100ee067430681ab09aa031c034808d09ca07740a791391e9a09e40b781b30e49031e0ce85090a2a06ac26a8495046244e413c80c704ea0b820d5c7790e3a010403b819d180606aa0e0c19d0abe01a20cfc7790e3a067402080770b92077451b81aa8083067c2ed82a30b320104046404d88b601a2020c04d033e010404241ad88c201a20cfc04d011d05960ce82a50552437411b407b852a01ea053c0a70c0e03342484143811a155c0ce82d500d216cc1d38217026702a42f9412f81522162096c0a91f81029608d80a4818716cc06140bb854e02ea080c0a905bd03de05484e281eb02a442640a187b6028204bc5db009e0962046c097011a290407a4097812e03d408d808c81eb01a407b843101ea09f407a808d03b6235422e80f681eb023407a93b701ee10c43b9816481eb023400a80f702860054520809781ee10c40b2408d811a040404b80a597d20b4204bc0f7014a025c22a89fc812f070407b808d0202025c28880a5088607242d980f514ae0a6c11387c3218103d622a80f6814b03dc5a684611599025e04680970846170c84d4097811a025c5d39064812f023408084230b8617641eb83f3174e2e941a181ad025e03747cf82e705223fcc0528097025a31bc5fd8bcd18ea11ec102409781ea025c92d4101804a184c07bc0f702664d744448101121a067c13a8768833f07042dd80a9113e18c411392910b9214448568811053a116c0cf41018382222496c89fb215a21c444f8101116504ce07b85e711c629040998b31057e2fa4115413394822c7422d8ac281ef075409980f7163a07ac51c89fb04ad07ae0ea81c1015204cc07680f7163a08043b383c505064c7412b40f7838202a457889db0b7607ac3b3826d147203dc47141eb83823dec3108b250a8607aa099c1d515e202340e080a902661d9c7bd8b2500722a142a186210b76276a099cf2704da28e411d90e302662cc2136c3c504da2cc42318ac284db09d40e080a904ca0af44b582b9084102360ea808c840307047bd8983164a07ae01c8a8483ab07540f541e38bc2078a0f5d15911a907568ac81d51e7e24340e0889f17d622220eac5e103aa078e00a8b7483ab27ec0128457053904ce2e8822912d50196152826480733d3401c8349026500e679e8f4d034e019401c4165915e4b0457240399e7a059401c80d4838308040e081eb03c6118422981d503b609b2100c20126ba07ae0f581d5059209b413282bf04010b2623582c883d707ac23181e2859307ac0f1845704d90ad622f8a1484d70eb41d38176831b063489c4241883e0bd2101c08b001901ce039829702bd06760268240827f1794265411d9222022c0a2939122b215b207fc0a9002a080c2a08543117223fc83d826a81fb02a400440cf91b2013407f8240809b4b6410082c9023a067407e80150a020034067813f227e0134037849081fb00940ce80fd0e464b64164820100d20e9c28384d504f2155c9cf8f4d02dd067696c82c901fa1c8c10082790aae053c29d8575033a005401283a700d1067610092d904f203f435982c90e46155c29d857309aa30cc0ce8230823b4b6404580fd0d66080413c811d09aa07740ced2dd0aca05ac01f8fe3046d047696c807701fa1c8c13c820125a214fc0b792d904f208040e38237253206aa07ec6cb25b209e44fd823723fe06aa077c2bd04c901860ed841f01fa16c42e185c705aa022c030827d011e0b3405486210ede1c8c07788b918b223fa077c2d51f6a118407740fd83b6010413e804103b60f5c047811d01520ad407e411d83b6067408e88b881fb03f4179826904c60b6c16a42f381fa16ec89e876d0d7608e41138461112d0b6e2e185d9083e181484d8291178109f6471814388c2243208ec11d0b76223a08ec41f2136)) (q (ReplayFast.packedGroup 6 0xa54008853b001e00e4044854d001a06e4049856703ca05a489881591eea007c00d83d3099a014c26a802905de1d4c253871b0e92013430a9107160606ea026c499062d00a604485330932032a006c043006a00ac14a800f0022170c01c80890a9a01347ba800d09ce0e1c29991a109a631240a98029213500360ac85c305de1d4c1508217001a001402b805d09aa4b3409085290932428202ec53b094e1cac9684057a26246dc458404d81120132021c08900860136314884505f20662021c0350056071c0078011007202242a681591eea073c021804d09ce0e1c1c083550a660d2c1ab8353073604ac24c8057013a2e9c02e82bd0415017602e82a12346027c48e405d8a76124c99e87470e8a196c05e80f704b5001600280d080af170c84685ff11ee3cb2026c2f905de00ac01c8159006a0a54008853b011215343a9817f00ba1544253871b0e9215c41cd9389220e0532021c1a7083a013402b8347070100d62ed800e805742b400781c70166085400a8011011200ac4cc819713c20a6407b84f905521dc4076865d024a0462015c1c7001e005401a804300560c2c4d2402b802216e40e3800f002a02cc015821500be271c2aa813300060e6c032c1450915017e27c80ed255e000a021c1bb08c209ea01acba70012017c03f80a908aa065a015c42b08462e9c004807b03f500562e1803901121754022802b002a07840a881a50c0900ae0158045017e175404480c90c2a00e42a68105033207a40d18129044600d4178838107764ce4138402b808a02fc2ea8615038e00e4044854d023202cc0cc81e9221a04a400d82a305e2040c1c0801726724502008c0390056004485689d6805700e44f1802b13ae114c4de402b801e0f6436b93cd01d5004601c89bd001e10ac00181b508c227d2007c039038e0044007813b133a00ac4fa804313c6012613282bf0005010e09d8011005627d404587c70f8a09243a5891a801f00e400880c3038e139429d80430092003c0ac84a50e361d2403280110116002403d807f01723082032c1c701121534868808b042a0024576807e808714ec00884e50072030c0e380890a9a0a540458043212a12941778159070e0e041aa862906960e6c16282150a0e1d1c32d862104b609ec0cb827305421d2c23081ba80870a5429d84e50e521c6c79387490eda188412d92d105421d2c20d81ba801f14ec00884e50072030c044804902b23dd4252871b0e92003c1cd90a90702064c897821525ba367c97f89be801f0044272853b02b2129438d87491eea058400785070a9e155c10a8043268e4b7448e404989ca02240f0934310520854024406183723c7489c84c7018a3d748b4405d82fe135c09d404d834e13fa020ca1712961fec3fe8248804b057c3e98a610faa092449c40158a9a02240f390548007023400a800313f609540424015808202a40458009053e000e0018015004a017402688a480bb000c00e8003008221e489e876f0e46005401282170a7a045403440158082000c43c913d0ece3c9c3b6871d002a228402e8a37016e08a49a480651149017600185c90b9a22940ed8894802b10ac020800310f244f43b8865d0ede1c8c29e80a9002a229402e82ab267a4f241cd8b3a80bb000c00a88a50bb6010443c913d0eda1aec29e825300c2226c92f843f00ce135402e40678b82010400188790b7602a48b1860502b2098c11e406180060054452887900c2000c1298015114a154c0208879015210fc0558f1d0126135419e80fb0736031a030c041227a14f426b805d80ce01a2027c1ed009d005600a810a809f029c0bc400380da013c04a80030481013e02e80b500ee01b404a805d000601842a6808905260bd406d909b1eda08bc17e8f7702b6066403e804f0ace1312030c06d012a000c034806105e9031e0a5848a80ef0104054805d00da031c2d28593019e037c001846b01de03cc22283f1012a122c19f804f117221ec03b808c809f0ef417a808b009e0572079c113020a10cc5e840ef987231a40868113022e2f6c5fa932b1731037e215808a819f017403680c7012a010426a80cf01de236c06f841508560b542d985cd232603fa06fc8db0b4a164c02080a907e20bbc06f862d11fe0c0445c844518d20fdc5e440ef80da0254067841f09aa164c02e80410152022c2fc82db213605cc177862d11fd033e0d680c78006025401d806d00ba022c15485a70b4a166c2c9804101520234215853d0afe0fc443482ef019e13542fc80c701be4bbc12e819b11c1033e0209139110223842dd812c818f010405484d50bf218b416d817311bd01b6036809580ba000c0208015004a02543c98795011a092496c8868816b170c045409580ba005405a405d80ba000c80082a50e96033c04a885f011a010429e83a900d10256001805d0e960104054809520020a94067860b0b76089c0638867079a02349c0876d25c605b2063c0c70081033e020888110d2031e94d80b18a7a023204ac04100ba1d2c0018095218e0a9406388810b7602c2063c05d03b602d6012845300d1025602e81db004a1d2c00180948163076c02080a9110221a411391ff0c464a6c36482d30a821aec60088de812b01a4319814308a621a202ec05d00da0234020802b05aa176c84693d10856052203bc0410552154c054853d0dee146401582d50afe) (ReplayFast.packedGroup 6 0x3c436080dd0bd64a02007c0a901720a3c29e800f16be254c0ab8884801f02a41478a2102ae0ad2004c0a90a7a003c00d84430c4a1dbc391801f003a155c10b939f0011007e7be801b08aa00540078a248037003c00a801a803b3e5c129401b815200fc14f8a1880130024012400f802a003c4dd8455138d003e00a80a90146089c3b383c50842003c4ab84551299003e0548015007e06e405480a30eda1c742dd82bb003611540078ae9082e09a49838abb015e2b7a007c2bb001e06e415d801b08aa00742288aba803b001c06e85db0b86084a00dc0a901461dbc39185bb0a7a2b442a982a91ffa04b45654015a2b202a430589fb002a006c00e8017137628642dd80a3044e1db43b383c508422534160933f15620f3497186b51595007600b8abc803700544fd91590152006c00e8767078a005c4ea8a35044e1084014401d815214f489e80350302275200dc017014a00544fd853d08ba28a41d492d912b5005601e83a70aaa27ec00a846b11ee008c01280a9001a16ec05180fb02661db426a8215042e1aec00d85d50b86181400f826302b21dac00e403da5b227ec011802522b200f200ac023004a005407e403d80120102011c0870116175499c83ad0a7a02a422386250ede1c8c99e915910260e0a007c0c50319002623580a9001e002401f8015802a022a007c00f001a02242a684430c3e1dbc39180390a7a00f41298453267a2e0c1cd84d503a20e040118a1b05fa000c26b80a5027210fa01ec00d0886187c29e87f50046000c2288453014a2522011c767078a003c21885a123fe00f2009c0370026008c2c4845703bd008e02f8037002611ac5d380e1004a0eb423583bf1e25004e01b823f006e090c0118a41006e008c8ac81c50b120f34009899303f2009417282170086124c24a857d0b060ac40f985e503764a6431782250d6213c47c5840502d64bd2021c1b322b2071429f860f0d9647fc0dd4013804600dc1219159038a07e40dd804901da010c0f69159038a0abc05781bf03e6004c11240498576090c8ac81c5028a4bdc021c58908ba077a011c0370486010c01b8023011d010e03880378006010c0248025008a0afc27e92d90d6a153c026820f040e456414581ff0366184429f802b05da00da026c6b5009a013c12f915908a20932027c34d0d6a14fc22b828d03fa1254823404d869a14fc1428afd041a091430881b3092a0c241fe92f90e7a1be43a2873307323aa40f784c280930294001402b869a0d3c0e6402580060234015802503b201240c492b502be4cfc0ba82170aae058c0398227012215bc2774049804a012410e845702ed0126012802b00920762021c0170005009600180570006013c012802b009a2a4402180f908a22a1a027c189009a00ac012800326ba038402185d90152170c21189b721821d9c1e291ff01c6251a026c003009a00ac012808d009e26dc92e8767078a47fc4a3876d044e16ec02185c3000a000c8ac8a870c160fcc1e692e316a22a82027c08d0a7a010c001802500564564543860b02ae06241e6842b009e26dc4a385bb044e49740dc8a6d0ede1db42aa872325c64cb45504043800600940159159150e29b4012802b1556010c15385b3015202c43a84043804a00ac4a3804315220134012802b22b22a1c1e68aab0b9a0aec02980611541014e012802b155616cc3058495136e089c1348bcb00d6163c54d84d50d7e171c24e916280870094015805300860622029c025005602bc1278a6d08a62a1a012c08d000627ec029801709360092029d1590936017403c8767078a27ec0af801700a647fc49f8453127901764fd815f0b760c1c0c08053922e047c3de87bb00e900ae007802a809b29040c4402b805601340c4845f08c6297a026c04d02be0aa402e818900c6019c02e818902be014c22a845b000601a45328fbf0eee202412789aa80d3057c02980af14d224e425f8b7f134d019e02e81891026000a031c26114fe017e9ae800280bb118c22c8a6080af3e5c0af405380a6087422d817680a701340c4846302ed01365208002809718542b482d6808b09ac171404388ae29b201fcba7001100d602d8620805745640014029a5b2259a00fc29303323e4a00dc30700050066128800304ee046c229861680231174091400f837a3f24001400d8112003c2e18035001a006400882ef070214cc037801b08560eec021401b974e457c2ff40118032003410a802b052a071c008853b00361354316825b03760aa457681670e9215ec38d84a28037003c006801b043e08840318019006a170c2ff8ba7024e003400c8035001e006c10f822100c6170c2ff8ba70c0a02241c082fd0096122a00dc00d006a003c2e180890a9a007c00d8005026242a41c09389220e0d4c144401f8032003410a802b052a071c00884d500de42a41a58c45003d006e007800d227e006401a85c30c0a17fc0d4804b174e049c2454019805600340e58215006a0a540e3800f0022170c044854d0c2a011400d913f00860bbc01481b722820062014c1950a7600a42b987490e8e1d1439a865b0d5e3dec12d82a104f6068402e803f27c2061a021c381200e0334037818b01d100a626a84d70c0a04e40bf843f123a098c153812e803f14ec249862d0ae6096c15080bd0e89006e015800d0c2a074c2b492ad03e1003602180350056))) (q (q (ReplayFast.packedGroup 6 0xbc025854d01120e1c15d82f9025600840bd8fa3002900668ac8f7d0002009c00c8013003e0ada013c00b00020054007800105d2022c01c84fb06be07b40448cdf059e34cc2a683d71ea2179c2048bd5004e476483c402781c616647ca40238b861764071401f9026002c0078ba7000201141df8f0f07ae0fcc06e84091b123ddc023802d01ca036477c82030d12009c196821b04323f9a00ccf51011606fc00c401b9efa004a00cc0010016456400ac2b303be162422e803a800b159c04580050b86175c05f80cb02fa0612007c0290002002c006899303fe118c146935d08c20ab2005c00d014a002c0da800122b24b640c8820c801b0034052800d002a290400081c9001e07e422d828a802b00349ae8217000200545d3801925324a5c1319065030500660dd827b08c2065a00aca410019004610b81b30586077c0f980130076090c01c80590a760ac2006c001003e00340088f97002a077c009802325ca314400d4015854e0b1c17587770d8e47fc00a827a801b007c00089fb22b2002c0da803322b200044fd80370bc20afc018801925320032019c18f050900c600682a7036602fc10b8557052e47fc94b92e104c616b41179007263e04ac84482fd09623e14040401f82aa004413a8001003e09ec08082870422077a00fc1550022000401180f920fe007a011c27503da0bdc00a830303764a64112401f82aa004400080f90566006e15381b30c2209d42ab807f0486004c0dd874302e61b2c5a182b0802b0a9c0d9877b0eee1c8c363889d04fe006a008c0011f2e0a2c0008f9703f2118c12f400f800200267cb8284800302a400493810ede1c8c000855522b214f400884631f2e0054018800f051e116c230801f0afe28ec4098a26803f259c5208884802b118c2aa853d1f2e005409684610552289c520845b1469005621f93ef08c22ca44098aee802302a400493810ede1c8c0008555002a456429e803b08a6007c00881331d5215cc1cd8025038e022401c838121060bbc17e8023259200cc5b18b3f08560192019c0a90a7a135c3a9843f02b20ea47c981711311008e054801500124e0400085550a7a1dbc391857302663aa401281c7011215341cd838105f2450c9c4910709aa00c409f812b21421264520861712f64a645244011800200248ac80150076114c05493810ede14f410b8023088a009401c801112f62cfc17f84d7095d00468ac80150076008c2228025007215340448217042a007c00080a900124e043b787230aaa14f4520803303723e4c7ba803105761d8410582090142450c04c809b02560e6c1dd80fb012e4b24008403388ba2592018c1b92659008e10b80010012456400a803b08a602a49c0876f0e46155429e845d0046009401c80311482259458281b905fe135c9968b0c8063456400a803b000202a422e8ba7007e2bfc003805501a60bea011d159002a00ec00080a900124e0422e83510ede1c8c36286f50aaa14f41d0822d095a0dc417784d50e724e8c1cc8305004625ec57f8b3f230a135c5a34023815200249c0876f0e46000425684d5002a45640118965160a316426b811d10924afa011d3b71782022a00fc0010012456400a803b08a602a44f6800d004a111422e822d13a60bbc9db841f016a426a004c0010012005405484530b7616c402d801b0a7a1114230862513da1dbc21586f5181a1174177909b13a500262dd8001002a456401d805b001200cc4cc40098b7216ec4eb805b0b0215ec2d88555015214f45af82a90dee46247cd85190de21d1400685490ef6009436283a106de1ce41cc8463060a2f044e440018012456400a80010076154c054853d003e2af49c084590ede2abc39181c9142e010415482bb006204b45604009a2b20054000803b0aa602a429e8009003e4e043b787231efa0aec50b82a90dee04b40d88ffd1581007e2dd89b88013051423580a91296003c10b828f00462b141cd80f1137216ec004400f9f2e02e2004c0a927021dc432e876f0e46154c29e8f910ba211944ac866b042e4cf49e4869717220b62000c00f0002002400a801f0eda271c2dd860b1efa289411382bb14822aec1e692e300c22b7a014c2bb00c1007e89e89c6801f002400082bb001e051401a92f700c200a43bb865b227a007c07a4035801200040dc82bb001e154c0a2853d01da00d43a387771ffa00a40df80dd011604dc07e848d0132043c21280d7091e05c404188450b5500d605486c70cb644f403c8581132e0aa4140402988be285437d8ab2803f111400dc00d0049003e7be80019f2e005400789570012003c235801b042e155c054853d036608d415380bb0d621b4c3a3805103ee07d416e85750ae602b407383330282491434b80010ced006e00a8a24801f456405c8553001202a429e800f0116006c00f8215042e007437b81b11f26056448c85bb0146089c7d6401f81720514054853d003e15fc011839b01e20ad2011c5530a7a4cf409987450af645da00fc553028a02a429e801d110a03c41cd813303ae15d200dd1590012003c04580b90aa6051423580a90a7a0094222845f0c4a1dbc3b886f50d661c8c32e83730036091c1bf82d905ba0e6c19983af00a2039c078924503ee1eba00dc025088a0d3c054853d0c4a1d9c388915901723c9c7cd8585086a03b422f8009001e022c0a282171292) (ReplayFast.packedGroup 3 0x4e0088001004a0d34006801d08b6006a008c00f0002004422d81ba802309d4000801108b6004a008c00f002e0a5c01f8275000a00049728011002a0c3c003c017000e008c00c400f802e00044fd803722b2002c286834b06a2065c133824d074e030402582ac800b003c1a5800115f200ac012850d000a09ec01081df13f60a2c02590a903fe0e6c060402180020d2c57c801705850016007834b15f2005c0008351000a0b0c01d4005802e0004007834b15f20d4413383a7032e00ac012850d13f6177412680c1055a029401780051ec5007e7cb828a802f000400b91591482005200cc00100320d2c57c802b004a)) (q (ReplayFast.packedGroup 2 0xc0008017000a002413d8207000e27ec01b800b051614341a580d5028e135c4f4804b03fd001e0008009003e000400481df002e008400681ff04f60a5c003803e8013001400b8001001e00441258243048a173c0048297007e2dac1068007800e0ada004c001002e0024008c0010022004c9728f97031d) (ReplayFast.packedGroup 0 0x11a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27172 : (runProg 6 (evenMask 217) (s27172,get4 s27172 0) p27172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h74 h78 h86 h91 h96 h103 h106 h110 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s27172 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4525 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1164,(R Z5416 u90 90),Z1164,Z1164⟩,⟨Z2223,Z6374,Z2223,Z2223⟩,⟨Z3100,Z7445,Z3100,Z3100⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4944 u15 15) u90 90),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1470,Z5681,Z1470,Z1470⟩,⟨Z2497,Z6750,Z2497,Z2497⟩,⟨Z3390,(R Z7648 u110 110),Z3390,Z3390⟩⟩,⟨⟨Z639,(R (R Z5047 u15 15) u120 120),Z639,Z639⟩,⟨(R u106 Z1755 106),(R Z5803 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2716,(R Z6942 u110 110),Z2716,Z2716⟩,⟨Z3692,Z7818,Z3692,Z3692⟩⟩,⟨⟨(R u91 Z961 91),Z5301,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1972 u110 110),Z5970,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2918 57),Z7272,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4056 u15 15)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4620,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u86 Z1211 86),(R Z5539 u103 103),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u106 Z2270 106),Z6486,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3180 u64 64),Z7477,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4976 u15 15),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u78 Z1536 78),Z5701,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2576,Z6787,Z2576,Z2576⟩,⟨Z3489,(R Z7677 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z736,(R Z5205 u90 90),Z736,Z736⟩,⟨Z1818,Z5822,Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z7017,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3754⟩,⟨⟨(R u68 Z1006 68),(R Z5337 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2033,Z6042,Z2033,Z2033⟩,⟨(R u121 Z2938 121),Z7335,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4109 u15 15)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4668,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u91 Z1370 91),Z5567,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2350,(R Z6598 u64 64),Z2350,Z2350⟩,⟨(R Z3261 u111 111),Z7525,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5006 u15 15) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1599,(R Z5727 u103 103),Z1599,Z1599⟩,⟨Z2635,Z6831,Z2635,Z2635⟩,⟨Z3585,Z7712,Z3585,Z3585⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5254 u120 120),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1859 68),(R Z5843 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z7192,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3808⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z5369 u90 90) u103 103) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2078 u103 103),Z6206,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2974 121),(R Z7397 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4923 u15 15),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u91 Z1393 91),(R Z5656 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2415 47),(R Z6670 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3351,(R Z7587 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z551 4),(R Z5031 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1659,(R (R Z5747 u103 103) u120 120),Z1659,Z1659⟩,⟨Z2674,Z6902,Z2674,Z2674⟩,⟨Z3637,(R Z7753 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z888,Z5282,Z888,Z888⟩,⟨Z1926,Z5860,Z1926,Z1926⟩,⟨(R u53 Z2821 53),Z7232,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3861⟩,⟨⟨(R u86 Z1123 86),(R Z5396 u90 90),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 Z2126 121),Z6298,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7424,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4535 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1176,Z5524,Z1176,Z1176⟩,⟨(R Z2236 u111 111),Z6402,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3104,(R Z7452 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R (R Z4948 u15 15) u90 90) u120 120),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1485,Z5687,Z1485,Z1485⟩,⟨(R (R Z2501 u110 110) u111 111),Z6758,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3427,Z7658,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5051 u15 15) u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1782,Z5808,Z1782,Z1782⟩,⟨(R u53 Z2722 53),Z6964,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3727,(R Z7826 u64 64),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z976 4),Z5306,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1976 u110 110),Z5986,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2926 57),(R Z7282 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4073 u15 15)⟩⟩,⟨⟨⟨Z88,Z4629,Z88,Z88⟩,⟨(R u57 Z1253 57),Z5552,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2279 106),Z6502,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3205 u110 110),(R Z7484 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4993 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1557 32),Z5705,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2584,Z6795,Z2584,Z2584⟩,⟨Z3498,Z7688,Z3498,Z3498⟩⟩,⟨⟨Z743,Z5226,Z743,Z743⟩,⟨(R u4 Z1828 4),Z5829,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R Z7023 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3775⟩,⟨⟨(R u68 Z1013 68),(R Z5354 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2040,Z6058,Z2040,Z2040⟩,⟨(R u121 Z2942 121),Z7345,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4676,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u91 Z1375 91),Z5571,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6614 u110 110),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3296,(R Z7542 u110 110),Z3296,Z3296⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z5010 u15 15) u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1609 32),(R Z5731 u103 103),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2658,Z6837,Z2658,Z2658⟩,⟨Z3593,(R Z7722 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5259 u103 103),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u68 Z1864 68),(R Z5847 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7198 u110 110),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3828⟩,⟨⟨(R u117 Z1069 117),(R Z5382 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2082 u120 120),(R Z6220 u110 110),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3000 57),Z7401,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4293 u90 90)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4929 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1407 32),(R Z5660 u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u47 (R Z2425 u15 15) 47),(R Z6676 u110 110),(R u47 (R Z2425 u15 15) 47),(R u47 (R Z2425 u15 15) 47)⟩,⟨Z3357,Z7612,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z564 4),(R Z5035 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),(R Z5751 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,Z6910,Z2679,Z2679⟩,⟨Z3644,(R Z7762 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z5287,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1939,(R Z5864 u120 120),Z1939,Z1939⟩,⟨(R u117 Z2847 117),Z7240,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3874⟩,⟨⟨(R u86 Z1127 86),(R Z5400 u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u106 Z2176 106),Z6314,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3052,Z7428,Z3052,Z3052⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4549 u103 103),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1180,Z5530,Z1180,Z1180⟩,⟨(R Z2240 u111 111),(R Z6434 u110 110),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7461,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z304,(R Z4967 u15 15),Z304,Z304⟩,⟨Z1498,Z5692,Z1498,Z1498⟩,⟨(R Z2506 u110 110),Z6771,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3443,(R Z7663 u110 110),Z3443,Z3443⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z5055 u15 15),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1794,(R Z5812 u120 120),Z1794,Z1794⟩,⟨(R u53 Z2726 53),Z6984,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3733,(R Z7838 u110 110),Z3733,Z3733⟩⟩,⟨⟨(R u4 Z984 4),Z5311,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,Z6002,Z1984,Z1984⟩,⟨(R u121 Z2930 121),Z7295,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4088 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4636 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1279 121),Z5557,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6530 u64 64),Z2295,Z2295⟩,⟨(R Z3209 u110 110),Z7502,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4997 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1591 91),(R Z5718 u103 103),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2602,Z6812,Z2602,Z2602⟩,⟨Z3538,(R Z7696 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R Z753 u111 111),(R Z5231 u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1836 4),(R Z5834 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R (R Z7033 u64 64) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3784⟩,⟨⟨Z1023,(R (R Z5359 u90 90) u120 120),Z1023,Z1023⟩,⟨Z2047,Z6078,Z2047,Z2047⟩,⟨Z2946,(R Z7358 u110 110),Z2946,Z2946⟩,Z4224⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4696 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 Z1381 91),Z5580,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2402 47),Z6634,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7556 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5023 u15 15),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1617 32),(R Z5737 u103 103),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2663,(R Z6859 u110 110),Z2663,Z2663⟩,⟨Z3614,Z7733,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5264 u103 103) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1885 53),Z5851,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2807 53),Z7209,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3833⟩,⟨⟨(R u86 Z1110 86),(R Z5388 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u57 Z2099 57),Z6256,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3011 57),(R Z7407 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4373⟩⟩,⟨⟨⟨Z225,(R (R Z4933 u15 15) u120 120),Z225,Z225⟩,⟨(R u91 Z1429 91),Z5673,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 Z2458 47),(R Z6694 u110 110),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3375,Z7634,Z3375,Z3375⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5039 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1734 u42 42),(R Z5792 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2694,Z6932,Z2694,Z2694⟩,⟨Z3671,(R Z7786 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R Z941 u27 27),Z5291,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1948,Z5868,Z1948,Z1948⟩,⟨(R Z2880 u64 64),Z7246,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3879⟩,⟨⟨Z1146,(R Z5405 u90 90),Z1146,Z1146⟩,⟨(R (R u106 Z2183 106) u110 110),Z6330,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3075 u64 64),Z7434,(R Z3075 u64 64),(R Z3075 u64 64)⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1200 32),(R Z5535 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2264 u42 42),Z6454,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7468,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z315,(R Z4972 u15 15),Z315,Z315⟩,⟨(R u32 Z1504 32),Z5696,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6781,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,Z7671,Z3470,Z3470⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5197 u90 90) u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1814 u103 103),Z5816,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2735 53),Z6995,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3746,(R (R Z7851 u64 64) u110 110),Z3746,Z3746⟩⟩,⟨⟨(R u4 Z990 4),(R Z5332 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2000,(R Z6016 u110 110),Z2000,Z2000⟩,⟨(R u121 Z2934 121),Z7301,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4096 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4648,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1311 u10 10),(R Z5562 u120 120),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6556 u110 110),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3246,Z7516,Z3246,Z3246⟩⟩,⟨⟨(R u4 Z353 4),(R Z5001 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1595,(R Z5723 u103 103),Z1595,Z1595⟩,⟨Z2611,Z6822,Z2611,Z2611⟩,⟨Z3564,Z7705,Z3564,Z3564⟩⟩,⟨⟨(R Z757 u111 111),(R Z5247 u103 103),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1851 68),Z5838,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),Z7188,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3794⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5365 u90 90) u103 103),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2056,(R Z6098 u64 64),Z2056,Z2056⟩,⟨(R u57 Z2951 57),Z7375,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4252⟩⟩,⟨⟨⟨Z175,(R Z4720 u120 120),Z175,Z175⟩,⟨(R u91 Z1389 91),Z5584,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2407 47),Z6654,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3325,(R Z7577 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5027 u15 15),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5743 u103 103) u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2668,(R Z6873 u64 64),Z2668,Z2668⟩,⟨Z3620,Z7746,Z3620,Z3620⟩⟩,⟨⟨Z864,Z5277,Z864,Z864⟩,⟨(R u117 Z1914 117),Z5856,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),Z7221,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3854⟩,⟨⟨(R u86 Z1117 86),(R Z5392 u90 90),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6278 u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3028 121),Z7417,(R u121 Z3028 121),(R u121 Z3028 121)⟩,Z4477⟩⟩,⟨⟨⟨(R (R Z253 u14 14) u22 22),(R (R Z4938 u15 15) u90 90),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1450,Z5677,Z1450,Z1450⟩,⟨Z2465,Z6714,Z2465,Z2465⟩,⟨Z3384,Z7641,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5043 u15 15) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u106 Z1743 106),Z5797,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2707,Z6936,Z2707,Z2707⟩,⟨Z3686,(R Z7807 u64 64),Z3686,Z3686⟩⟩,⟨⟨Z950,Z5296,Z950,Z950⟩,⟨Z1962,Z5872,Z1962,Z1962⟩,⟨(R Z2885 u64 64),(R Z7256 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3883⟩,⟨⟨Z1158,(R Z5411 u90 90),Z1158,Z1158⟩,⟨Z2198,(R Z6346 u64 64),Z2198,Z2198⟩,⟨Z3096,(R Z7440 u110 110),Z3096,Z3096⟩,(R Z4520 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4527 u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1165,(R Z5417 u90 90),Z1165,Z1165⟩,⟨Z2224,Z6382,Z2224,Z2224⟩,⟨Z3101,Z7447,Z3101,Z3101⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z4945 u15 15) u90 90),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1471,Z5682,Z1471,Z1471⟩,⟨Z2498,Z6752,Z2498,Z2498⟩,⟨Z3422,Z7650,Z3422,Z3422⟩⟩,⟨⟨(R Z651 u73 73),(R Z5048 u15 15),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R Z1761 u66 66),Z5804,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2717 u120 120),Z6944,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3696,(R Z7819 u110 110),Z3696,Z3696⟩⟩,⟨⟨Z966,Z5302,Z966,Z966⟩,⟨Z1973,Z5974,Z1973,Z1973⟩,⟨(R u57 Z2920 57),(R Z7277 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4057 u15 15) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4621,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5540 u103 103),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2271 106),(R Z6490 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3181 u64 64),(R Z7478 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4977 u15 15),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5702 u120 120),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2581,(R Z6789 u110 110),Z2581,Z2581⟩,⟨Z3491,(R Z7681 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z737,(R Z5206 u90 90),Z737,Z737⟩,⟨(R u4 Z1822 4),Z5823,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z7018 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3756⟩,⟨⟨(R u68 Z1008 68),(R Z5338 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2034,Z6046,Z2034,Z2034⟩,⟨(R u121 Z2939 121),Z7337,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4112 u15 15)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4671,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u91 Z1372 91),(R Z5568 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2351,Z6602,Z2351,Z2351⟩,⟨(R Z3263 u111 111),(R Z7527 u110 110),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5007 u15 15) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1603 u96 96),(R (R Z5728 u103 103) u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2639,Z6832,Z2639,Z2639⟩,⟨Z3586,Z7713,Z3586,Z3586⟩⟩,⟨⟨(R u78 Z786 78),Z5255,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u68 Z1860 68),Z5844,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),Z7194,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3823⟩,⟨⟨(R u117 Z1064 117),(R (R Z5370 u90 90) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6210,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7398,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4925 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1394,(R Z5657 u103 103),Z1394,Z1394⟩,⟨(R u47 Z2418 47),(R Z6671 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3352,Z7591,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5032 u15 15) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u1 Z1663 1),(R (R Z5748 u103 103) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2675,Z6904,Z2675,Z2675⟩,⟨Z3639,(R Z7755 u110 110),Z3639,Z3639⟩⟩,⟨⟨(R u86 Z891 86),Z5283,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1935,Z5861,Z1935,Z1935⟩,⟨(R u53 Z2822 53),Z7236,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3866⟩,⟨⟨(R u86 Z1124 86),(R Z5397 u90 90),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u106 Z2164 106),Z6302,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3039 121),Z7425,(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4536 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1177,Z5525,Z1177,Z1177⟩,⟨(R Z2237 u111 111),Z6418,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7455,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z281,(R (R Z4949 u15 15) u90 90),Z281,Z281⟩,⟨Z1495,Z5688,Z1495,Z1495⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6760 u110 110),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3428,(R Z7659 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z5052 u15 15) u120 120),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1787,Z5809,Z1787,Z1787⟩,⟨(R u53 Z2723 53),Z6965,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3729,(R (R Z7829 u64 64) u110 110),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z978 4),(R Z5307 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u47 Z1979 47),Z5990,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u57 Z2927 57),(R (R Z7289 u64 64) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4077 u15 15) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4632,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1254 57),Z5554,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2280 106),Z6514,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3206,(R (R Z7485 u64 64) u110 110),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z340 4),(R Z4994 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1562 32),Z5706,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2585,Z6798,Z2585,Z2585⟩,⟨Z3501,Z7689,Z3501,Z3501⟩⟩,⟨⟨Z745,Z5227,Z745,Z745⟩,⟨(R u4 Z1831 4),Z5831,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z7025,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3776⟩,⟨⟨(R u68 Z1015 68),(R Z5355 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2042,Z6062,Z2042,Z2042⟩,⟨(R u121 Z2943 121),Z7347,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4205⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4691,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u91 Z1377 91),(R Z5573 u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2371 u14 14) u42 42),Z6622,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3302,Z7544,Z3302,Z3302⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z5011 u15 15) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1611 32),(R Z5733 u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,Z6842,Z2660,Z2660⟩,⟨Z3594,(R Z7726 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z811,(R Z5260 u103 103),Z811,Z811⟩,⟨Z1871,(R Z5848 u120 120),Z1871,Z1871⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7200,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3829⟩,⟨⟨(R u86 Z1104 86),(R Z5383 u90 90),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2083,(R Z6230 u64 64),Z2083,Z2083⟩,⟨(R u57 Z3001 57),Z7403,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4301 u90 90)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4930 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1412 32),(R Z5661 u103 103),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2454,Z6682,Z2454,Z2454⟩,⟨Z3359,(R Z7619 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z566 4),(R Z5036 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),(R Z5752 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,Z6911,Z2683,Z2683⟩,⟨Z3645,(R (R Z7765 u64 64) u110 110),Z3645,Z3645⟩⟩,⟨⟨Z917,(R Z5288 u120 120),Z917,Z917⟩,⟨Z1942,(R Z5865 u120 120),Z1942,Z1942⟩,⟨(R (R Z2857 u103 103) u120 120),Z7242,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3875⟩,⟨⟨(R u86 Z1128 86),(R Z5401 u90 90),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6318,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z3072,(R Z7430 u110 110),Z3072,Z3072⟩,(R Z4499 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4551 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,Z5531,Z1181,Z1181⟩,⟨(R Z2241 u111 111),Z6442,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7462,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4968 u15 15) u103 103),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1499,Z5693,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6773,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,Z7665,Z3445,Z3445⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R Z5056 u15 15),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1799,(R Z5813 u120 120),Z1799,Z1799⟩,⟨(R u53 Z2729 53),Z6986,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3742,(R (R Z7839 u64 64) u110 110),Z3742,Z3742⟩⟩,⟨⟨(R u4 Z986 4),Z5312,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u47 Z1985 47),Z6006,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u121 Z2931 121),Z7296,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4089 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4644,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1290,Z5558,Z1290,Z1290⟩,⟨(R u47 Z2299 47),Z6538,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3211,Z7510,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4998 u15 15) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1592 91),(R Z5720 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2607,Z6818,Z2607,Z2607⟩,⟨Z3540,Z7699,Z3540,Z3540⟩⟩,⟨⟨(R Z754 u111 111),Z5232,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u4 Z1837 4),Z5835,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z7036 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3786⟩,⟨⟨(R u53 Z1038 53),(R Z5360 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2050,Z6082,Z2050,Z2050⟩,⟨(R u57 Z2947 57),(R Z7361 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4233⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4701,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u91 Z1384 91),(R Z5581 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2403 47),(R Z6638 u110 110),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z7562 u110 110),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨Z493,(R Z5024 u15 15),Z493,Z493⟩,⟨(R u32 Z1618 32),(R (R Z5739 u103 103) u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2665,Z6861,Z2665,Z2665⟩,⟨Z3615,(R Z7740 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z845 65),(R Z5265 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1903 117),Z5852,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2808 53),(R Z7211 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3835⟩,⟨⟨(R u86 Z1113 86),(R Z5389 u90 90),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u57 Z2100 57),Z6262,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3013 57),Z7409,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4469 u103 103)⟩⟩,⟨⟨⟨Z228,(R Z4934 u15 15),Z228,Z228⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5674,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u47 Z2459 47),(R (R Z6698 u64 64) u110 110),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3376,Z7635,Z3376,Z3376⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5040 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1735,Z5793,Z1735,Z1735⟩,⟨Z2700,Z6933,Z2700,Z2700⟩,⟨Z3672,Z7797,Z3672,Z3672⟩⟩,⟨⟨(R Z942 u27 27),Z5293,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1949,(R Z5869 u120 120),Z1949,Z1949⟩,⟨(R Z2881 u64 64),Z7249,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3880⟩,⟨⟨Z1151,(R Z5406 u90 90),Z1151,Z1151⟩,⟨Z2189,(R Z6334 u110 110),Z2189,Z2189⟩,⟨(R Z3078 u64 64),Z7435,(R Z3078 u64 64),(R Z3078 u64 64)⟩,Z4505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4604,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1202 32),(R Z5536 u103 103),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2267,Z6470,Z2267,Z2267⟩,⟨Z3158,Z7472,Z3158,Z3158⟩⟩,⟨⟨Z321,(R Z4973 u15 15),Z321,Z321⟩,⟨Z1507,Z5697,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6782,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,(R Z7672 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z732,(R Z5202 u90 90),Z732,Z732⟩,⟨Z1815,Z5817,Z1815,Z1815⟩,⟨(R u53 Z2736 53),(R Z7000 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3749⟩,⟨⟨(R u68 Z999 68),(R Z5333 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,Z6022,Z2030,Z2030⟩,⟨(R u121 Z2935 121),Z7314,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4100 u15 15)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4652,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1313 u10 10),Z5563,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6566 u64 64),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3258 u111 111),(R Z7518 u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z5003 u15 15) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1596 91),(R Z5724 u103 103),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2613,Z6823,Z2613,Z2613⟩,⟨Z3566,Z7706,Z3566,Z3566⟩⟩,⟨⟨Z758,Z5249,Z758,Z758⟩,⟨(R u68 Z1853 68),(R Z5839 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),Z7189,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3801⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5366 u90 90) u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2067,Z6174,Z2067,Z2067⟩,⟨(R u57 Z2953 57),Z7386,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4265 u90 90)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4729,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1390 91),Z5586,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2409 47),(R Z6658 u110 110),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3331,Z7580,Z3331,Z3331⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z5028 u15 15),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5744 u103 103),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2671,(R Z6877 u64 64),Z2671,Z2671⟩,⟨Z3632,(R Z7747 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z879,Z5278,Z879,Z879⟩,⟨(R u117 Z1917 117),(R Z5857 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2818 53),Z7227,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3858⟩,⟨⟨(R u86 Z1118 86),(R (R Z5393 u90 90) u120 120),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6280 u110 110),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7421,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4479⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z4940 u15 15) u90 90),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1455,Z5678,Z1455,Z1455⟩,⟨Z2467,Z6716,Z2467,Z2467⟩,⟨Z3385,(R Z7642 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z633 78),(R Z5044 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1744,(R Z5798 u120 120),Z1744,Z1744⟩,⟨(R Z2713 u120 120),Z6938,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3689,(R Z7813 u110 110),Z3689,Z3689⟩⟩,⟨⟨(R u91 Z954 91),Z5297,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨(R u57 Z2914 57),Z7266,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3884⟩,⟨⟨Z1160,(R (R Z5412 u90 90) u120 120),Z1160,Z1160⟩,⟨(R u47 Z2207 47),(R Z6348 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3097,Z7442,Z3097,Z3097⟩,(R Z4521 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4528 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1169,(R Z5521 u103 103),Z1169,Z1169⟩,⟨Z2225,Z6394,Z2225,Z2225⟩,⟨Z3102,(R Z7449 u110 110),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4946 u15 15) u90 90),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1472,(R Z5683 u120 120),Z1472,Z1472⟩,⟨Z2499,Z6753,Z2499,Z2499⟩,⟨Z3424,(R Z7651 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z5049 u15 15),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1765,Z5806,Z1765,Z1765⟩,⟨(R Z2718 u120 120),(R Z6945 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3725,Z7821,Z3725,Z3725⟩⟩,⟨⟨Z970,Z5304,Z970,Z970⟩,⟨(R Z1974 u110 110),Z5978,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2921 57),(R Z7279 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4059 u15 15) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4623,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1235,(R Z5541 u103 103),Z1235,Z1235⟩,⟨Z2273,(R Z6492 u64 64),Z2273,Z2273⟩,⟨(R Z3182 u64 64),(R Z7479 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z334,(R Z4978 u15 15),Z334,Z334⟩,⟨Z1553,(R Z5703 u120 120),Z1553,Z1553⟩,⟨Z2582,Z6791,Z2582,Z2582⟩,⟨Z3493,(R (R Z7684 u64 64) u110 110),Z3493,Z3493⟩⟩,⟨⟨Z739,Z5223,Z739,Z739⟩,⟨(R u4 Z1825 4),(R Z5824 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z7020,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3757⟩,⟨⟨(R u68 Z1010 68),(R Z5339 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2036,Z6050,Z2036,Z2036⟩,⟨(R u121 Z2940 121),(R Z7342 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4116 u15 15)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4672,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u91 Z1373 91),Z5569,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2356,Z6606,Z2356,Z2356⟩,⟨Z3291,(R Z7530 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5008 u15 15) u103 103) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1607 32),(R Z5729 u103 103),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2645,Z6833,Z2645,Z2645⟩,⟨Z3589,(R Z7719 u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z788 78),Z5256,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u68 Z1862 68),Z5845,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2784 117),Z7195,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3826⟩,⟨⟨(R u117 Z1065 117),(R (R Z5371 u90 90) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6214,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7399,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4926 u15 15) u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1405 32),(R Z5658 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u47 (R Z2423 u15 15) 47),(R Z6672 u64 64),(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,⟨Z3353,(R Z7596 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z555 4),(R Z5033 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1666 1),(R (R Z5749 u103 103) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2677,Z6907,Z2677,Z2677⟩,⟨Z3641,Z7757,Z3641,Z3641⟩⟩,⟨⟨(R u86 Z897 86),Z5284,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1937,Z5862,Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R Z7237 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3868⟩,⟨⟨(R u86 Z1125 86),(R Z5398 u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6306,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7426,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4540 u103 103) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1178,(R Z5528 u120 120),Z1178,Z1178⟩,⟨(R Z2238 u111 111),Z6422,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7459,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4950 u15 15) u90 90),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1496,(R Z5689 u120 120),Z1496,Z1496⟩,⟨(R (R Z2503 u110 110) u111 111),Z6762,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3430,Z7660,Z3430,Z3430⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z5053 u15 15) u120 120),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1788,Z5810,Z1788,Z1788⟩,⟨(R u53 Z2724 53),(R Z6981 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3730,(R Z7833 u110 110),Z3730,Z3730⟩⟩,⟨⟨(R u4 Z980 4),(R Z5308 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1981,Z5994,Z1981,Z1981⟩,⟨(R u57 Z2928 57),(R Z7292 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4079 u15 15) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4633 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5555 u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2282 106),(R Z6518 u110 110),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3207 u110 110),(R Z7488 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4995 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1568,Z5707,Z1568,Z1568⟩,⟨Z2598,Z6800,Z2598,Z2598⟩,⟨Z3505,Z7691,Z3505,Z3505⟩⟩,⟨⟨Z748,Z5228,Z748,Z748⟩,⟨(R u4 Z1833 4),(R Z5832 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z7026 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3778⟩,⟨⟨(R u68 Z1016 68),(R Z5356 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2044,Z6070,Z2044,Z2044⟩,⟨(R u121 Z2944 121),Z7354,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4692,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u91 Z1378 91),Z5575,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2372 u14 14),(R Z6626 u64 64),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7553 u110 110),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z5021 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1612 32),(R (R Z5734 u103 103) u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2661,(R Z6847 u64 64),Z2661,Z2661⟩,⟨Z3596,(R Z7728 u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R Z5261 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1874 53),(R Z5849 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7204,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3830⟩,⟨⟨(R u86 Z1105 86),(R (R Z5386 u90 90) u120 120),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2095 57),(R Z6232 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),Z7404,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4303 u90 90)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4931 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1413 32),(R Z5662 u103 103),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u47 Z2455 47),(R Z6686 u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3372,Z7621,Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z5037 u15 15),Z599,Z599⟩,⟨Z1706,Z5789,Z1706,Z1706⟩,⟨Z2684,(R Z6913 u110 110),Z2684,Z2684⟩,⟨Z3647,(R Z7768 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R Z938 u27 27),Z5289,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1945,Z5866,Z1945,Z1945⟩,⟨Z2875,Z7243,Z2875,Z2875⟩,Z3876⟩,⟨⟨Z1129,(R Z5402 u90 90),Z1129,Z1129⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6322,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R Z3073 u64 64),Z7432,(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4500 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4552 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1182,(R Z5533 u103 103),Z1182,Z1182⟩,⟨Z2242,(R Z6446 u64 64),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7464 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4970 u15 15),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1500,(R Z5694 u120 120),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6779,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,(R Z7666 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z692 78),(R Z5194 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1805,Z5814,Z1805,Z1805⟩,⟨(R u53 Z2731 53),(R Z6988 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3743,(R Z7842 u64 64),Z3743,Z3743⟩⟩,⟨⟨(R u4 Z987 4),(R Z5328 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u47 Z1986 47),Z6010,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2932 121),Z7297,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4091 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4645,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1299,Z5559,Z1299,Z1299⟩,⟨Z2320,Z6545,Z2320,Z2320⟩,⟨(R Z3233 u64 64),(R Z7511 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4999 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1593,(R (R Z5721 u103 103) u120 120),Z1593,Z1593⟩,⟨Z2608,Z6819,Z2608,Z2608⟩,⟨Z3550,Z7703,Z3550,Z3550⟩⟩,⟨⟨(R Z755 u111 111),Z5233,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u4 Z1838 4),Z5836,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z7177,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3787⟩,⟨⟨(R u53 Z1041 53),(R Z5361 u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2052,(R Z6086 u110 110),Z2052,Z2052⟩,⟨(R u57 Z2948 57),Z7371,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4237 u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4704,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1386 91),(R Z5582 u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u47 Z2404 47),Z6646,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7567,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z5025 u15 15) u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1620 32),(R Z5740 u103 103),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2666,(R Z6862 u64 64),Z2666,Z2666⟩,⟨Z3617,Z7742,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z851 65),(R Z5266 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),Z5854,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2809 53),Z7213,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3837⟩,⟨⟨(R u86 Z1114 86),(R Z5390 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2102 57),Z6266,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3026 121),(R Z7410 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R Z4471 u103 103)⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),(R Z4935 u15 15),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1447,Z5675,Z1447,Z1447⟩,⟨(R u47 Z2461 47),(R (R Z6700 u64 64) u110 110),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3380,Z7637,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z627 78),(R Z5041 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1736 u42 42),Z5794,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2701,Z6934,Z2701,Z2701⟩,⟨Z3675,Z7801,Z3675,Z3675⟩⟩,⟨⟨(R u91 Z945 91),(R Z5294 u120 120),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1951,(R Z5870 u120 120),Z1951,Z1951⟩,⟨(R Z2883 u64 64),Z7251,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3881⟩,⟨⟨Z1153,(R Z5407 u90 90),Z1153,Z1153⟩,⟨(R u47 Z2194 47),(R Z6336 u110 110),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3084,Z7436,Z3084,Z3084⟩,Z4507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4608 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1205 u22 22),(R Z5537 u103 103),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2268 u42 42),Z6474,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3178,Z7474,Z3178,Z3178⟩⟩,⟨⟨Z328,(R Z4974 u15 15),Z328,Z328⟩,⟨(R u32 Z1513 32),(R Z5698 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6785,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,(R Z7674 u110 110),Z3472,Z3472⟩⟩,⟨⟨Z733,(R Z5203 u90 90),Z733,Z733⟩,⟨(R Z1816 u103 103),(R Z5819 u120 120),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2737 117),(R Z7012 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3750⟩,⟨⟨(R u68 Z1002 68),(R Z5334 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2031,(R Z6026 u64 64),Z2031,Z2031⟩,⟨(R u121 Z2936 121),Z7326,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4104 u15 15)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4656,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1314 u10 10),Z5564,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R Z2346 u110 110),(R Z6568 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3259,Z7520,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z5004 u15 15) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1597 91),(R Z5725 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,(R Z6825 u110 110),Z2623,Z2623⟩,⟨Z3568,(R Z7708 u110 110),Z3568,Z3568⟩⟩,⟨⟨(R u32 Z777 32),Z5250,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1854 68),Z5841,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),Z7190,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3803⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5367 u90 90) u103 103),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2071,Z6190,Z2071,Z2071⟩,⟨(R u57 Z2955 57),(R Z7387 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4732,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1391 91),(R Z5654 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2412 47),Z6666,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3339,(R Z7584 u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z538 91),(R Z5029 u15 15),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5745 u103 103),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2672,(R (R Z6880 u64 64) u110 110),Z2672,Z2672⟩,⟨Z3633,Z7748,Z3633,Z3633⟩⟩,⟨⟨(R Z885 u22 22),Z5280,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1919 u103 103),(R Z5858 u120 120),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2819 53),Z7228,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3859⟩,⟨⟨(R u86 Z1120 86),(R Z5394 u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u121 Z2121 121),(R Z6290 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3036 121),(R Z7422 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4484⟩⟩,⟨⟨⟨(R u86 (R u78 Z262 78) 86),(R (R (R Z4941 u15 15) u90 90) u103 103),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1461,Z5679,Z1461,Z1461⟩,⟨Z2469,Z6725,Z2469,Z2469⟩,⟨Z3386,Z7644,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z634 78),(R Z5045 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u106 Z1749 106),Z5800,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2714 u120 120),Z6939,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3690,(R (R Z7814 u64 64) u110 110),Z3690,Z3690⟩⟩,⟨⟨Z956,Z5298,Z956,Z956⟩,⟨Z1966,Z5962,Z1966,Z1966⟩,⟨(R u57 Z2916 57),(R Z7268 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3954⟩,⟨⟨Z1161,(R (R Z5414 u90 90) u120 120),Z1161,Z1161⟩,⟨Z2217,Z6350,Z2217,Z2217⟩,⟨Z3098,(R Z7443 u64 64),Z3098,Z3098⟩,(R Z4523 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4533 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1175,Z5523,Z1175,Z1175⟩,⟨Z2230,(R Z6398 u64 64),Z2230,Z2230⟩,⟨Z3103,Z7451,Z3103,Z3103⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4947 u15 15) u90 90),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1476,Z5686,Z1476,Z1476⟩,⟨Z2500,Z6756,Z2500,Z2500⟩,⟨Z3425,Z7654,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z680 78),(R Z5050 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1771,(R Z5807 u120 120),Z1771,Z1771⟩,⟨(R u53 Z2721 53),Z6948,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,(R Z7822 u64 64),Z3726,Z3726⟩⟩,⟨⟨(R u4 Z973 4),Z5305,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1975 u110 110),Z5982,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2922 57),Z7281,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4068 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4624,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1242 57),Z5551,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2274,Z6494,Z2274,Z2274⟩,⟨Z3183,(R Z7482 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4991 u15 15) u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1555 32),(R Z5704 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2583,(R Z6792 u64 64),Z2583,Z2583⟩,⟨Z3495,(R Z7687 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z742,(R Z5224 u103 103),Z742,Z742⟩,⟨(R u4 Z1827 4),Z5827,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z7021 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3763⟩,⟨⟨(R u68 Z1012 68),(R (R Z5352 u90 90) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2038,Z6054,Z2038,Z2038⟩,⟨(R u121 Z2941 121),Z7343,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4117 u15 15)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4673,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u91 Z1374 91),Z5570,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2362,Z6610,Z2362,Z2362⟩,⟨Z3293,Z7540,Z3293,Z3293⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5009 u15 15) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1608 32),(R Z5730 u103 103),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2649,(R Z6835 u110 110),Z2649,Z2649⟩,⟨Z3591,Z7721,Z3591,Z3591⟩⟩,⟨⟨(R u78 Z799 78),Z5257,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1863 68),Z5846,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2785 117),Z7196,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3827⟩,⟨⟨(R u117 Z1067 117),(R (R Z5372 u90 90) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6218 u110 110),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7400,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4928 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1406 32),(R (R Z5659 u103 103) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u47 (R Z2424 u15 15) 47),(R Z6674 u110 110),(R u47 (R Z2424 u15 15) 47),(R u47 (R Z2424 u15 15) 47)⟩,⟨Z3355,Z7598,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z563 4),(R Z5034 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1689 65),(R Z5750 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,Z6909,Z2678,Z2678⟩,⟨Z3642,(R Z7758 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u86 Z903 86),Z5285,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1938,(R Z5863 u120 120),Z1938,Z1938⟩,⟨(R u117 Z2845 117),Z7238,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3873⟩,⟨⟨(R u86 Z1126 86),(R (R Z5399 u90 90) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6310,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7427,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4544 u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1179,Z5529,Z1179,Z1179⟩,⟨Z2239,Z6430,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7460 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4951 u15 15) u90 90),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1497,Z5691,Z1497,Z1497⟩,⟨(R (R Z2504 u110 110) u111 111),Z6764,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3441,Z7661,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z686 78),(R Z5054 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1789,(R Z5811 u120 120),Z1789,Z1789⟩,⟨(R u53 Z2725 53),Z6982,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,(R Z7836 u64 64),Z3732,Z3732⟩⟩,⟨⟨(R u4 Z982 4),Z5310,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u47 Z1982 47),Z5998,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2929 57),Z7293,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4080 u15 15) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4635 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5556,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2293 u76 76),Z6526,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3208 u110 110),Z7501,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4996 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1590 91),(R Z5717 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2599,Z6804,Z2599,Z2599⟩,⟨Z3536,Z7695,Z3536,Z3536⟩⟩,⟨⟨Z752,Z5229,Z752,Z752⟩,⟨(R u4 Z1834 4),(R Z5833 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R Z7030 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3780⟩,⟨⟨Z1018,(R Z5357 u90 90),Z1018,Z1018⟩,⟨Z2046,Z6074,Z2046,Z2046⟩,⟨(R u121 Z2945 121),Z7356,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4219⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4693 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u91 Z1379 91),Z5576,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2374 u14 14) u42 42),Z6630,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R Z3313 u96 96),Z7555,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5022 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1614 32),(R Z5736 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2662,Z6857,Z2662,Z2662⟩,⟨Z3613,(R Z7732 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R Z5263 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),Z5850,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,Z7205,Z2806,Z2806⟩,Z3832⟩,⟨⟨(R u86 Z1107 86),(R Z5387 u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 Z2097 57),Z6234,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3010 57),Z7405,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4304 u90 90)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4932 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1418 u27 27),Z5672,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2456 47),(R Z6688 u64 64),(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3373,(R Z7622 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5038 u15 15) u120 120),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1712,Z5791,Z1712,Z1712⟩,⟨Z2690,Z6924,Z2690,Z2690⟩,⟨Z3651,(R Z7772 u110 110),Z3651,Z3651⟩⟩,⟨⟨Z940,Z5290,Z940,Z940⟩,⟨Z1947,Z5867,Z1947,Z1947⟩,⟨Z2878,(R Z7244 u110 110),Z2878,Z2878⟩,Z3877⟩,⟨⟨Z1135,(R (R Z5404 u90 90) u120 120),Z1135,Z1135⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6326,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R Z3074 u64 64),(R Z7433 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4592,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z1191 32),(R Z5534 u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2248,Z6450,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7466,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z309,(R Z4971 u15 15),Z309,Z309⟩,⟨(R u32 Z1501 32),Z5695,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6780,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3469,Z7667,Z3469,Z3469⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R Z5196 u90 90),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R Z1813 u103 103),Z5815,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2732 53),Z6990,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3745,(R (R Z7845 u64 64) u110 110),Z3745,Z3745⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5329 u90 90) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z1995 47),(R Z6014 u110 110),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2933 121),Z7299,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4092 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4647,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1310,Z5561,Z1310,Z1310⟩,⟨(R (R Z2342 u110 110) u111 111),Z6546,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3244,Z7514,Z3244,Z3244⟩⟩,⟨⟨(R u4 Z352 4),(R Z5000 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1594,(R Z5722 u103 103),Z1594,Z1594⟩,⟨Z2610,Z6821,Z2610,Z2610⟩,⟨Z3563,(R Z7704 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R Z756 u111 111),Z5234,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1848 68),Z5837,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z7180,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3789⟩,⟨⟨(R u53 Z1043 53),(R Z5362 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2055,Z6094,Z2055,Z2055⟩,⟨(R u57 Z2950 57),(R Z7373 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4239 u120 120)⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z4708,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u91 Z1388 91),(R Z5583 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2406 47),(R Z6650 u64 64),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3317,Z7576,Z3317,Z3317⟩⟩,⟨⟨(R Z515 u15 15),(R Z5026 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1623 32),(R Z5741 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2667,Z6872,Z2667,Z2667⟩,⟨Z3619,(R Z7744 u110 110),Z3619,Z3619⟩⟩,⟨⟨Z859,(R Z5267 u103 103),Z859,Z859⟩,⟨(R u117 Z1907 117),Z5855,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),Z7219,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3841⟩,⟨⟨(R u86 Z1116 86),(R Z5391 u90 90),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6270,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3027 121),Z7412,(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4472 u103 103)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z4936 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1449,(R Z5676 u120 120),Z1449,Z1449⟩,⟨(R u47 Z2463 47),(R Z6710 u64 64),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3382,(R Z7639 u110 110),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z628 78),(R Z5042 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1738 u42 42),Z5795,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2706,Z6935,Z2706,Z2706⟩,⟨Z3684,Z7806,Z3684,Z3684⟩⟩,⟨⟨(R u91 Z948 91),Z5295,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1954,(R Z5871 u120 120),Z1954,Z1954⟩,⟨(R Z2884 u64 64),(R Z7253 u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3882⟩,⟨⟨Z1154,(R Z5410 u90 90),Z1154,Z1154⟩,⟨(R u47 Z2196 47),Z6342,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3095,Z7438,Z3095,Z3095⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4612,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1209 86),(R (R Z5538 u103 103) u120 120),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 Z2269 106),(R Z6478 u110 110),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3179 u64 64),(R Z7475 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4975 u15 15) u120 120),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5699,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2560,Z6786,Z2560,Z2560⟩,⟨Z3488,Z7676,Z3488,Z3488⟩⟩,⟨⟨Z734,(R (R Z5204 u90 90) u120 120),Z734,Z734⟩,⟨(R Z1817 u103 103),Z5821,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2738 117),Z7016,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3753⟩,⟨⟨(R u68 Z1004 68),(R (R Z5336 u90 90) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2032,Z6034,Z2032,Z2032⟩,⟨(R u121 Z2937 121),Z7332,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4108 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4660 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u91 Z1368 91),Z5565,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2347 u111 111),Z6578,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3260 u111 111),Z7523,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5005 u15 15) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1598 91),(R Z5726 u103 103),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2634,(R Z6828 u64 64),Z2634,Z2634⟩,⟨Z3570,Z7710,Z3570,Z3570⟩⟩,⟨⟨(R u32 Z778 32),Z5251,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1857 68),Z5842,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z7191,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3806⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5368 u90 90) u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6202,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2973 121),(R (R Z7394 u64 64) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4272 u90 90) u103 103)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4921 u15 15) u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1392 91),(R Z5655 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2413 47),(R Z6669 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3341,Z7586,Z3341,Z3341⟩⟩,⟨⟨(R (R Z541 u73 73) u76 76),(R Z5030 u15 15),(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5746 u103 103),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2673,(R Z6883 u64 64),Z2673,Z2673⟩,⟨Z3635,(R Z7750 u110 110),Z3635,Z3635⟩⟩,⟨⟨(R Z887 u22 22),(R Z5281 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1924,(R Z5859 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z7230,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3860⟩,⟨⟨(R u86 Z1121 86),(R Z5395 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2123 121),Z6294,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3037 121),Z7423,(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4485⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z4943 u15 15) u90 90),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1469,Z5680,Z1469,Z1469⟩,⟨Z2472,Z6749,Z2472,Z2472⟩,⟨Z3388,Z7646,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z635 78),(R Z5046 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u106 Z1752 106),Z5801,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2715 u120 120),Z6940,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3691,(R Z7817 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R u91 Z958 91),(R Z5299 u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1971 u110 110),Z5966,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2917 57),Z7270,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4055 u15 15)⟩,⟨⟨Z1163,(R Z5415 u90 90),Z1163,Z1163⟩,⟨Z2219,Z6370,Z2219,Z2219⟩,⟨Z3099,Z7444,Z3099,Z3099⟩,(R Z4524 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27172 ok27172)
