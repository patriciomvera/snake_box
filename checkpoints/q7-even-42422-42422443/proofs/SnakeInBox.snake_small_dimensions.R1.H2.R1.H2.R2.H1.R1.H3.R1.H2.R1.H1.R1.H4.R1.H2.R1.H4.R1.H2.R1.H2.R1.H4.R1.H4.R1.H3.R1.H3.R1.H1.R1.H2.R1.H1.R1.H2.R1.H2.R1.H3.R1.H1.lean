import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s34171 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260753) (lf 7010591487311040937996) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1080976069681348684) (lf 104466221760574) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 837765192095219756) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 9150666026733141884986) (lf 2056429) (lf 2056429))) (node (node (lf 1646745) (lf 3441023) (lf 82473304375316) (lf 1646745)) (node (lf 26941189316623) (lf 1080989262411497477) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 1135030259721961516) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958515) (lf 9298167937122211463254) (lf 958515) (lf 958515))) (node (node (lf 3422740499) (lf 98964972404780) (lf 990893083158052886) (lf 3422740499)) (node (lf 103916265447573) (lf 102258474139676) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711885015) (lf 9298167915131978907694) (lf 16711885015) (lf 16711885015)) (node (lf 136905775325369) (lf 1022435872601735188) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102265185853586) (lf 1026919677798285319) (lf 14764605472) (lf 102265185853586)) (node (lf 4228309039) (lf 9297942726354516951070) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041039229092) (lf 113255738097718) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522845) (lf 138003206340696) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138823) (lf 3375461) (lf 1044956069225103372) (lf 1138823)) (node (lf 1035923583015338118) (lf 1080977169192976462) (lf 108864805060676) (lf 1035923583015338118)) (node (lf 13758980235) (lf 112155286749228) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 1008918473160212556) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 98965106622492) (lf 7231862348601457147924) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 1135043453861691397) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832836805) (lf 918829986595913774) (lf 14832836805) (lf 14832836805)) (node (lf 2023603) (lf 1117024657037197402) (lf 2023603) (lf 2023603))) (node (node (lf 10182728842672787832836) (lf 125353251864620) (lf 120956614082586) (lf 10182728842672787832836)) (node (lf 93696104703966975552176150) (lf 927853678659469340) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6107586587) (lf 8412553066105004310580) (lf 6107586587) (lf 6107586587)) (node (lf 25502392436) (lf 1022425977399590938) (lf 25502392436) (lf 25502392436))) (node (node (lf 18144022421519) (lf 123151745204229) (lf 855787294299766820) (lf 18144022421519)) (node (lf 12752191664) (lf 7527109338470707314718) (lf 12752191664) (lf 12752191664)) (node (lf 8781695141208057757862) (lf 138546787336246) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457325) (lf 811088) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1351813) (lf 3457387) (lf 84671925010446) (lf 1351813)) (node (lf 11879653541) (lf 1135024762902249558) (lf 15571058792) (lf 11879653541)) (node (lf 121509793800333) (lf 1080966172666970156) (lf 121509793800333) (lf 121509793800333)) (node (lf 925807) (lf 9150666036628746534988) (lf 925807) (lf 925807))) (node (node (lf 81605370723245044590043142) (lf 126450682527749) (lf 12617678868) (lf 81605370723245044590043142)) (node (lf 16174686383) (lf 95660598984732) (lf 16174686383) (lf 16174686383)) (node (lf 5973401683) (lf 8855274920576303972398) (lf 5973401683) (lf 5973401683)) (node (lf 16712114405) (lf 9298240003512342544486) (lf 16712114405) (lf 16712114405))) (node (node (lf 963853893275631750) (lf 927837189676056622) (lf 891797393983979546) (lf 963853893275631750)) (node (lf 136901614280873) (lf 123151745499164) (lf 136901614280873) (lf 136901614280873)) (node (lf 6107619359) (lf 8855401024664405458996) (lf 6107619359) (lf 6107619359)) (node (lf 3514795) (lf 1022408385884373028) (lf 3514795) (lf 3514795))) (node (node (lf 87421577519247) (lf 963872583764852794) (lf 12617826342) (lf 87421577519247)) (node (lf 13758931139) (lf 927828390697353246) (lf 13758931139) (lf 13758931139)) (node (lf 108807751488355205353373736) (lf 8486421110491804434490) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408183) (lf 6493920523659648335884) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204817) (lf 3408249) (lf 828740402130911246) (lf 204817)) (node (lf 12550758539) (lf 1026943869269082208) (lf 12550758539) (lf 12550758539)) (node (lf 130855776895174) (lf 117653784674348) (lf 130855776895174) (lf 130855776895174)) (node (lf 62129856913457) (lf 9150593980134220103758) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473615) (lf 86870344810526) (lf 990876590483390486) (lf 3288473615)) (node (lf 837768498751226002) (lf 963865983540641820) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068102) (lf 8265105211006091182126) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 974903) (lf 1022398488803180558) (lf 974903) (lf 974903))) (node (node (lf 14563877015) (lf 1135002772535476270) (lf 96762392346656) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 1135033558256893980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 927843783054671926) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 1044959919931719728) (lf 3178773) (lf 3178773))) (node (node (lf 10625756950164750401552) (lf 1116994970222804999) (lf 108863462883376) (lf 10625756950164750401552)) (node (lf 127008023060679) (lf 1134993975838195742) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 9298122885732774887482) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195205) (lf 103363488514060) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3227993) (lf 103363488907276) (lf 155655)) (node (lf 8412526037914533249156) (lf 963883575726948357) (lf 13154877508) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 1026916379263352876) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 927853679464792140) (lf 2056431) (lf 2056431))) (node (node (lf 1006739467) (lf 98965106622469) (lf 693635711844433940) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 1117018059967332359) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107586627) (lf 1135032458745249836) (lf 6107586627) (lf 6107586627)) (node (lf 811091) (lf 9298276023513268551766) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 102258474057733) (lf 855766397941694486) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 123151745204252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509721) (lf 9150666020136072118318) (lf 123709622509721) (lf 123709622509721)) (node (lf 136904835801273) (lf 1022401787874983958) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888236565) (lf 1080962875541815348) (lf 1802272) (lf 18143888236565)) (node (lf 12819325087) (lf 8264952079822667284510) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 117653784674358) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 16845881406) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3506533) (lf 81373390077966) (lf 1597579)) (node (lf 3825541159) (lf 1135020364721520718) (lf 8560262135479863541828) (lf 3825541159)) (node (lf 44535388921925) (lf 123151745204268) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 1117004865827717196) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 112155286536197) (lf 7010510426915794632724) (lf 80999653353768227677749252)) (node (lf 26941189365777) (lf 86865042718748) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564237461) (lf 1008901980485500974) (lf 14564237461) (lf 14564237461)) (node (lf 1859795) (lf 8855464099248444571744) (lf 1859795) (lf 1859795))) (node (node (lf 12147957909) (lf 131948911886341) (lf 6789149501329412243482) (lf 12147957909)) (node (lf 31339772813337) (lf 963883575726948380) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218701) (lf 7896125296833490157620) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104127525053) (lf 1130522264061280282) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214846479) (lf 125353251864630) (lf 107763145932836) (lf 2214846479)) (node (lf 13356277955) (lf 8486340030305348829214) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 1117015860944044086) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440943) (lf 15235481688) (lf 3440943) (lf 3440943)))) (node (node (node (lf 319495) (lf 3408241) (lf 972855590743441422) (lf 319495)) (node (lf 15637815465) (lf 125353251864666) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 963882476215304236) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927727) (lf 8486466157483194499150) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198713999) (lf 136347495137285) (lf 990899680093700116) (lf 113811198713999)) (node (lf 1080961229026295952) (lf 117653515894812) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 65426915254343) (lf 7896125293534955274286) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072821) (lf 1130488178260787212) (lf 2072821) (lf 2072821))) (node (node (lf 1677910037) (lf 95663551791109) (lf 1044956070164627482) (lf 1677910037)) (node (lf 1116994424494424216) (lf 136347495645212) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 712735) (lf 1026919677798596660) (lf 712735) (lf 712735)) (node (lf 3227913) (lf 1022435873675477028) (lf 3227913) (lf 3227913))) (node (node (lf 855771350710796430) (lf 102263641817146) (lf 104464745218086) (lf 855771350710796430)) (node (lf 125907840344261) (lf 9298086841542593069086) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803303) (lf 7896134307331279798330) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178809) (lf 666609716033650700) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1187975) (lf 3187075) (lf 104463134605326) (lf 1187975)) (node (lf 26941055082509) (lf 1035951068658057312) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855776862350) (lf 1117010363385823276) (lf 130855776862350) (lf 130855776862350)) (node (lf 13577312605488510795824) (lf 9150666037728258162766) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957261) (lf 1008893184392282119) (lf 103364159602710) (lf 5435957261)) (node (lf 11363446580124630417428) (lf 1080959575597105180) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1108004270018969750) (lf 9150548926545760272430) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712130791) (lf 1022425976594284558) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878684850667668) (lf 837768490630152197) (lf 972878680487821344) (lf 972878684850667668)) (node (lf 9224227823600260169882) (lf 86865042833438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 1026922976333217846) (lf 1876195) (lf 1876195)) (node (lf 3326229) (lf 138001327259704) (lf 3326229) (lf 3326229))) (node (node (lf 11476967587) (lf 927853682350473292) (lf 14765391920) (lf 11476967587)) (node (lf 127008023109831) (lf 9150593953745941037086) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 1080966172667232314) (lf 909421) (lf 909421)) (node (lf 3162439) (lf 6125057699778824273932) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 990896381021896716) (lf 548875)) (node (lf 56628540203047) (lf 113255738097669) (lf 1802428) (lf 56628540203047)) (node (lf 15638012101) (lf 837768490630152236) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 9150512914241415659596) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 138547391594503) (lf 828743699054985236) (lf 10403029131)) (node (lf 105015240155279) (lf 1117019160351539302) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728659) (lf 1135043453861691436) (lf 1728659) (lf 1728659)) (node (lf 2023669) (lf 1117015860944044122) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 112155286667271) (lf 118757322850326) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 138546787041308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950553) (lf 963869282075590708) (lf 16711950553) (lf 16711950553)) (node (lf 9187586568371679461560) (lf 1022435872735952918) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1279039888305635340) (lf 1135006071070359604) (lf 91270471270436) (lf 1279039888305635340)) (node (lf 12819341497) (lf 837756396002263070) (lf 12819341497) (lf 12819341497)) (node (lf 108203214782563297027211302) (lf 1080981565829988406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162407) (lf 16845930564) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7305586271203111387150) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1008923973335646294) (lf 14765572166) (lf 7046766629)) (node (lf 12249124497688531386436) (lf 136347495350316) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177957) (lf 8855446073854818779212) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174300680324) (lf 6040027141) (lf 7010591491709087449108) (lf 79174300680324)) (node (lf 62125695672361) (lf 963857187447488540) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443285653) (lf 1116988373153005614) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 9150621011627589025888) (lf 2007157) (lf 2007157))) (node (node (lf 84022336846697872777953286) (lf 138546786959365) (lf 103364428431386) (lf 84022336846697872777953286)) (node (lf 66524279119913) (lf 1117005965339246620) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510305359) (lf 7896134304032744914996) (lf 6510305359) (lf 6510305359)) (node (lf 1139548160517701820) (lf 124805575901216) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2080595991) (lf 136347495350279) (lf 127554355527716) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 7896125284738862252062) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 1117024657037197366) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244337) (lf 15571116136) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3539313) (lf 90169483231246) (lf 1368199)) (node (lf 3020251171) (lf 131948912263173) (lf 3020251171) (lf 3020251171)) (node (lf 1695823) (lf 1035940071326973996) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 1008919572671840334) (lf 16175194319) (lf 16175194319))) (node (node (lf 6420178585566483398790) (lf 138546786828295) (lf 108861583835156) (lf 6420178585566483398790)) (node (lf 3557187603) (lf 126450682658844) (lf 3557187603) (lf 3557187603)) (node (lf 5839052823) (lf 8486421103894734667822) (lf 5839052823) (lf 5839052823)) (node (lf 2007221) (lf 124807187365900) (lf 2007221) (lf 2007221))) (node (node (lf 2214797333) (lf 1008901983103090734) (lf 792723697592205344) (lf 2214797333)) (node (lf 1414164371814629402) (lf 1080987063388209180) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510288929) (lf 1135006070466101300) (lf 6510288929) (lf 6510288929)) (node (lf 3195149) (lf 138001327112230) (lf 3195149) (lf 3195149))) (node (node (lf 104464276177038) (lf 1026922976333217797) (lf 7231952435987167510576) (lf 104464276177038)) (node (lf 1630279) (lf 8855401012569777553438) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 8855364999165921312826) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 82472767504396) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187973) (lf 3416479) (lf 108861181181966) (lf 1187973)) (node (lf 90673421184014633310388236) (lf 1117015861816655968) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192783) (lf 126450683035692) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 1026938369496268886) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9731956877) (lf 1035914784640122910) (lf 6125057705276382412822) (lf 9731956877)) (node (lf 11363716797751741415444) (lf 918833285130780700) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 66526963769417) (lf 1035923578652672046) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 16845488142) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 927840488210939956) (lf 118759872987168) (lf 50031738724379)) (node (lf 16980091061) (lf 1008893184392396830) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 927853678659469366) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 1044959920468590648) (lf 3277079) (lf 3277079))) (node (node (lf 8338730055520019054755) (lf 112156226453511) (lf 855785089639366712) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 9298185920734395400222) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 8486511182484352008250) (lf 909387) (lf 909387)) (node (lf 3342663) (lf 7231862344203410636812) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 108861046964236) (lf 1138821)) (node (lf 783718705347707014) (lf 1008919575289135182) (lf 1044956072580546622) (lf 783718705347707014)) (node (lf 6107537483) (lf 98962086723628) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 8486466156383682871372) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 95666571690012) (lf 972858889278324756) (lf 11476787339)) (node (lf 131404458746023) (lf 1135033558995271782) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564352197) (lf 8264952088618760306734) (lf 14564352197) (lf 14564352197)) (node (lf 2007219) (lf 1117018059967332442) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 8926216236) (lf 828746997589868570) (lf 1220629)) (node (lf 31339772698647) (lf 102260621656092) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 1135006070465806388) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056379) (lf 137999044313114) (lf 2056379) (lf 2056379))) (node (node (lf 18144022454295) (lf 113258757996598) (lf 846777896021721124) (lf 18144022454295)) (node (lf 104466222612656) (lf 1026907583170396190) (lf 104466222612656) (lf 104466222612656)) (node (lf 131407143297191) (lf 125351037190198) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326247) (lf 15235334214) (lf 3326247) (lf 3326247)))) (node (node (node (lf 303109) (lf 3309929) (lf 693632410088325134) (lf 303109)) (node (lf 11342766245) (lf 1117010363385823237) (lf 1802320) (lf 11342766245)) (node (lf 12249124497688531337228) (lf 102260621656108) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906676941) (lf 8855464088253328293964) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 123151744991239) (lf 101165002326036) (lf 1171471)) (node (lf 11216124826914660876304) (lf 1035914782559158300) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1098997070428668052) (lf 837765194242801710) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566565) (lf 9298276029010826690656) (lf 8389566565) (lf 8389566565))) (node (node (lf 118208171548823) (lf 95666437537838) (lf 8560145018799807512602) (lf 118208171548823)) (node (lf 11511308765289616048152) (lf 1035945568885194780) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 794703) (lf 8855364995867386429492) (lf 794703) (lf 794703)) (node (lf 3195139) (lf 124809065988128) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 918836583665713157) (lf 828753596270444582) (lf 34636696838159)) (node (lf 11953940559313576148996) (lf 8486421095098641645598) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738601) (lf 7896125300132025040954) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424565) (lf 639588118269378572) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335879) (lf 3473779) (lf 91268994875406) (lf 335879)) (node (lf 11745452195) (lf 138546787336197) (lf 11745452195) (lf 11745452195)) (node (lf 43435743043599) (lf 113255738097708) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 1135020364117262414) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842271574514024582) (lf 810734803271188510) (lf 693636808134836246) (lf 7600842271574514024582)) (node (lf 12148170915) (lf 810743593928343580) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 8265069182209072152622) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 1044959917515800588) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959257) (lf 1035923580733145134) (lf 11006148640) (lf 5972959257)) (node (lf 105016045559963) (lf 1080989262411497500) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101296856) (lf 9150593965840568942644) (lf 15101296856) (lf 15101296856)) (node (lf 3211535) (lf 1044959919260631078) (lf 3211535) (lf 3211535))) (node (node (lf 87046200935750735069642768) (lf 1080966172666970117) (lf 104465416306736) (lf 87046200935750735069642768)) (node (lf 98531217821732469624815622) (lf 1026907583170691102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 8265105217603160948794) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522875) (lf 693631313797922828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253521) (lf 3539325) (lf 127552879132686) (lf 1253521)) (node (lf 1433647) (lf 1135030260326170720) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1026943867054456876) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506990739632) (lf 8412724221582542372950) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1204243) (lf 1116979577059786759) (lf 990883187553255446) (lf 1204243)) (node (lf 103915996995749) (lf 1026919677798285340) (lf 103915996995749) (lf 103915996995749)) (node (lf 103972048137830297584074776) (lf 8412724199592309817390) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164280) (lf 1022418280415428628) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102815008776339) (lf 1008905279020367877) (lf 12751192096) (lf 102815008776339)) (node (lf 4228341815) (lf 7895990176750040891422) (lf 4228341815) (lf 4228341815)) (node (lf 107598382910851810972958756) (lf 1026932871938015286) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3375389) (lf 124807724630084) (lf 3375389) (lf 3375389))) (node (node (lf 55528357437477) (lf 1026932874152804428) (lf 12348686392) (lf 55528357437477)) (node (lf 5973286983) (lf 9298239963929923944478) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 8486529196882861523002) (lf 614443) (lf 614443)) (node (lf 3490125) (lf 7231871351402665394188) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 7231952416195958210572) (lf 155653)) (node (lf 125906229436579) (lf 1117004865827602437) (lf 972881985733853246) (lf 125906229436579)) (node (lf 5973352521) (lf 918829986595848236) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 9298239979323086733370) (lf 1941707) (lf 1941707))) (node (node (lf 1646761) (lf 3473791) (lf 6493947549655459119124) (lf 1646761)) (node (lf 34637904994319) (lf 1080989263820882020) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 1035953265466703916) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 9298194958719975735382) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 3624239109) (lf 101165136543766) (lf 5570224147)) (node (lf 101716973625493) (lf 113254932594716) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384921) (lf 9298185929530488422446) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238745) (lf 1044959918052671508) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102265185853578) (lf 1035926877187244037) (lf 655392) (lf 102265185853578)) (node (lf 4228309023) (lf 810734797969588254) (lf 4228309023) (lf 4228309023)) (node (lf 8707908163813707907236) (lf 1008919572671742006) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178785) (lf 1859772) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3391845) (lf 14765096972) (lf 1204359)) (node (lf 1384489) (lf 1080977169327194190) (lf 972885277557784644) (lf 1384489)) (node (lf 13893198019) (lf 113254932594732) (lf 13893198019) (lf 13893198019)) (node (lf 7584194605) (lf 1026932871938129996) (lf 7584194605) (lf 7584194605))) (node (node (lf 24740957888523) (lf 3624108037) (lf 990882087907393556) (lf 24740957888523)) (node (lf 8781505959783715618958) (lf 1135043454465704056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482329) (lf 927837185984872494) (lf 16443482329) (lf 16443482329)) (node (lf 2056419) (lf 1135039055815114842) (lf 2056419) (lf 2056419))) (node (node (lf 10182836929063844724740) (lf 125353386082348) (lf 10335027226) (lf 10182836929063844724740)) (node (lf 93696104730988573316399126) (lf 963882476215304220) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558295504352788506) (lf 8486340042399976734772) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 25502392428) (lf 124804905173018) (lf 25502392428) (lf 25502392428))) (node (node (lf 34636831121431) (lf 123154228576310) (lf 12617809956) (lf 34636831121431)) (node (lf 12617973936) (lf 7896044219945569435678) (lf 12617973936) (lf 12617973936)) (node (lf 9076843046387410583718) (lf 1026943867054456886) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506477) (lf 1859664) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1613957) (lf 3539307) (lf 792711602964267022) (lf 1613957)) (node (lf 12416524453) (lf 123151745499141) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 1116994970222805036) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 963883575995449422) (lf 7584211023) (lf 7584211023))) (node (node (lf 96216999387275) (lf 126452897726492) (lf 990896381558767636) (lf 96216999387275)) (node (lf 132503030849681) (lf 98959536521244) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106587159) (lf 9150422825756193669166) (lf 48934106587159) (lf 48934106587159)) (node (lf 2040053) (lf 9298276032309361573990) (lf 2040053) (lf 2040053))) (node (node (lf 963857191877664902) (lf 963865983540641797) (lf 108861986488346) (lf 963857191877664902)) (node (lf 136901614280857) (lf 125351037190172) (lf 136901614280857) (lf 136901614280857)) (node (lf 745551) (lf 9150548929844295155764) (lf 745551) (lf 745551)) (node (lf 3383707) (lf 1022418281489170468) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031895) (lf 963872583899070522) (lf 7231979452087373643814) (lf 105014032031895)) (node (lf 125907840311491) (lf 8265069173412979130398) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404901) (lf 8855355991966666555450) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424567) (lf 6789068428839538032652) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598057) (lf 3424633) (lf 101164599672846) (lf 598057)) (node (lf 837765199679471754) (lf 1026943867054456839) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813011087502) (lf 1008923970718318636) (lf 113813011087502) (lf 113813011087502)) (node (lf 62129454063665) (lf 9298167932724164952142) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957263) (lf 86870479028254) (lf 84672461881366) (lf 5435957263)) (node (lf 1482805) (lf 95663551791132) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 8412679163596036030510) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 1022401787338113038) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 1135002772669693998) (lf 972874282441244704) (lf 12416393365)) (node (lf 9224227824150620029082) (lf 1117024657037197340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 963872580610506806) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 11811971120) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1135009369000722437) (lf 120958090870832) (lf 2617548835)) (node (lf 118211393151171) (lf 8412724190796216795166) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150634525732254580904) (lf 1008908577555562554) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227973) (lf 76971182915596) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548871) (lf 3277145) (lf 120958896668684) (lf 548871)) (node (lf 1026919682161262724) (lf 963883578881130574) (lf 13289095238) (lf 1026919682161262724)) (node (lf 14564270279) (lf 1080959575597105196) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 8265069198701746569292) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 8926216199) (lf 990876590349172756) (lf 1812045835)) (node (lf 97318524510351) (lf 1135032459349426276) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586579) (lf 1135033558256893996) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 1026943867054456922) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 102263507337260) (lf 104463671476246) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 125351036895260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 9298276001523035996206) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933528) (lf 124804636344342) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 18143888236557) (lf 1116991671687872517) (lf 15570108448) (lf 18143888236557)) (node (lf 12819226783) (lf 8855247890182446678046) (lf 12819226783) (lf 12819226783)) (node (lf 57731273252903) (lf 1008923970718318646) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326241) (lf 124807723745348) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335443) (lf 3539301) (lf 675618011578810382) (lf 1335443)) (node (lf 7046766631) (lf 117653784674309) (lf 14765555780) (lf 7046766631)) (node (lf 44535388921869) (lf 125351036895276) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 1135019264605634636) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000833945388945089052676) (lf 113254932381701) (lf 7231871355800711905300) (lf 81000833945388945089052676)) (node (lf 62125695688749) (lf 837756396002066460) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443449493) (lf 1026916379263418414) (lf 16443449493) (lf 16443449493)) (node (lf 1859763) (lf 9150612004428334268512) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 131950321729580) (lf 96767358402586) (lf 810731505810817156)) (node (lf 66524279136309) (lf 113255738097692) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353229) (lf 918833286070501428) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 1044959918455324698) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228128799) (lf 126452763508790) (lf 11006509092) (lf 4228128799)) (node (lf 13624713411) (lf 9150422816960100646942) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 1135030259721961526) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457327) (lf 16846094424) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3441009) (lf 120955808776206) (lf 581639)) (node (lf 15637881001) (lf 125353386082394) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472097464460) (lf 112156226453548) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 909391) (lf 8855401038958056620110) (lf 909391) (lf 909391))) (node (node (lf 113810124955787) (lf 136348368306204) (lf 8560172037099036901396) (lf 113810124955787)) (node (lf 1466419) (lf 6040158236) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 918829987535618094) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 124803965255692) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214797335) (lf 95666437832750) (lf 14765211674) (lf 2214797335)) (node (lf 1531963) (lf 138546787336220) (lf 1531963) (lf 1531963)) (node (lf 647199) (lf 1035926877187555380) (lf 647199) (lf 647199)) (node (lf 3260681) (lf 1044959919126413348) (lf 3260681) (lf 3260681))) (node (node (lf 87421510402190) (lf 1008908577555300357) (lf 11140726822) (lf 87421510402190)) (node (lf 15369576645) (lf 963857187716382750) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404873) (lf 927843783860142138) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277113) (lf 990873291277369356) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253511) (lf 3219847) (lf 7305793436785970806798) (lf 1253511)) (node (lf 59926672416781) (lf 1080987063388209157) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071970524325265550) (lf 1135024762163740716) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192074417) (lf 9298239990318203011150) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288604689) (lf 1026907583170199557) (lf 82468741054486) (lf 3288604689)) (node (lf 11363716797751741530148) (lf 1116988373152940060) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108003719927611542) (lf 9298122879135705120814) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130775) (lf 124804099866638) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 837768495663366196) (lf 12348489760) (lf 1269787)) (node (lf 12685107381) (lf 918821190502809630) (lf 12685107381) (lf 12685107381)) (node (lf 1892579) (lf 1035930175722176566) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 1022425979412856888) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 963882479369502796) (lf 127555160834096) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 9298167906335885885470) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 1116994970223067194) (lf 893003) (lf 893003)) (node (lf 3211591) (lf 6789140486433576091660) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 104463000387596) (lf 286739)) (node (lf 88858040197222780681601030) (lf 113258623877198) (lf 15570796648) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 918833285130780716) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 963882476483821644) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 86870344319004) (lf 103364025384980) (lf 11476770955)) (node (lf 131403519221903) (lf 1117019159478976519) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 6862999539014284247086) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 1135030259721961562) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 113258623778860) (lf 14765178902) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 918836583665713180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272217) (lf 98962086740020) (lf 15101272217) (lf 15101272217)) (node (lf 1121531562716496056) (lf 1044959918186889238) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1279038238836817932) (lf 102263507337270) (lf 6789194542823244169252) (lf 1279038238836817932)) (node (lf 12819341489) (lf 963857187447685150) (lf 12819341489) (lf 12819341489)) (node (lf 131407277777095) (lf 1117010363385823286) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227943) (lf 124807857963078) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3457383) (lf 675618014800035854) (lf 1089541)) (node (lf 3825606697) (lf 1026938371710943318) (lf 127556637229126) (lf 3825606697)) (node (lf 12248998395249496195084) (lf 138546787041324) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980517101) (lf 9150593979034708475980) (lf 16980517101) (lf 16980517101))) (node (node (lf 918813498284261508) (lf 8926216220) (lf 7969822183543728963604) (lf 918813498284261508)) (node (lf 62125695672337) (lf 86867458637852) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098999269854691524) (lf 1135002771930923054) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389599349) (lf 9298194964217533874272) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517438318590189256710) (lf 138547391594540) (lf 972880883940524058) (lf 84023517438318590189256710)) (node (lf 66524279119897) (lf 117653784674332) (lf 66524279119897) (lf 66524279119897)) (node (lf 794715) (lf 927840485325258804) (lf 794715) (lf 794715)) (node (lf 9335178535360133824700) (lf 15235252256) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 34636696870927) (lf 138546787041285) (lf 7010555472807673069606) (lf 34636696870927)) (node (lf 1613893) (lf 918821191442595870) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 1135039055815114806) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260721) (lf 16846225512) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3359091) (lf 846767998940528654) (lf 1630343)) (node (lf 3959791659) (lf 131950321729626) (lf 3959791659) (lf 3959791659)) (node (lf 5436465223) (lf 1080976068271767596) (lf 5436465223) (lf 5436465223)) (node (lf 16175194287) (lf 1026933971449757774) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600770206283894702214) (lf 86870344433694) (lf 9932767252) (lf 7600770206283894702214)) (node (lf 3959873587) (lf 131948911886364) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 8855355985369596788782) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1022425976460066828) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 1026916379263352837) (lf 828752495148040224) (lf 3825410069)) (node (lf 1414164371814563866) (lf 1117015860944044060) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510223393) (lf 8412724202890844700724) (lf 6510223393) (lf 6510223393)) (node (lf 3244301) (lf 1130507971215212582) (lf 3244301) (lf 3244301))) (node (node (lf 855771350710796430) (lf 1026922978548154426) (lf 101166881374256) (lf 855771350710796430)) (node (lf 56630687899719) (lf 9150548917749667250206) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789388489) (lf 9150512904345811009594) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440955) (lf 6493947545257412608012) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253509) (lf 3441021) (lf 9530114062) (lf 1253509)) (node (lf 11068532859376786292748) (lf 1117015860944044039) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843418185) (lf 131948912263212) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587504) (lf 1080981565830021206) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456911) (lf 1080950780913909790) (lf 6493992586751244533782) (lf 11879456911)) (node (lf 103916265447603) (lf 963869282075574300) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769369) (lf 1080959575597465646) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528306077785) (lf 1022401787740766228) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50031738740763) (lf 963869285229969460) (lf 14765490208) (lf 50031738740763)) (node (lf 138551150198964) (lf 1026907583170314270) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731139018789) (lf 963882476215304246) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293463) (lf 12348842040) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 1008918473160097797) (lf 990896383974686776) (lf 1351717)) (node (lf 1646665) (lf 9150620975343705309214) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 8855446063959214129210) (lf 909355) (lf 909355)) (node (lf 3375437) (lf 990882087370522636) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 9395896332) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1026933971449659397) (lf 14765506622) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 1008905279020367916) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 8855401037858544992332) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 98959536390149) (lf 9932374036) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 1117024657909678192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564352149) (lf 8855247898978539700270) (lf 14564352149) (lf 14564352149)) (node (lf 2056439) (lf 1080990361923141722) (lf 2056439) (lf 2056439))) (node (node (lf 29139004465171) (lf 123151745122309) (lf 103364428038170) (lf 29139004465171)) (node (lf 34638307581975) (lf 1008908577555300380) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930329) (lf 7527109350565335220276) (lf 136904298930329) (lf 136904298930329)) (node (lf 2072701) (lf 1022407285701640218) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454287) (lf 117656670355510) (lf 7231952429390097743908) (lf 18144022454287)) (node (lf 104466222612656) (lf 1035914782559354910) (lf 104466222612656) (lf 104466222612656)) (node (lf 135805189808295) (lf 126450683035702) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375405) (lf 16845946950) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3359083) (lf 7010456380421731205134) (lf 565253)) (node (lf 11879653543) (lf 1117010364258517078) (lf 15570108496) (lf 11879653543)) (node (lf 121509793849541) (lf 1008908577555300396) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484301) (lf 9150611993433217990732) (lf 16980484301) (lf 16980484301))) (node (node (lf 81604190059559036492267526) (lf 123154362794012) (lf 103364025778196) (lf 81604190059559036492267526)) (node (lf 11879702697) (lf 1080950779503951900) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269451923604) (lf 8264979110216524578862) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566517) (lf 9298194966416557129828) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 837765197128482862) (lf 104463939911706) (lf 118208171532435)) (node (lf 12416622761) (lf 1080981565829988380) (lf 12416622761) (lf 12416622761)) (node (lf 794655) (lf 963869282344288308) (lf 794655) (lf 794655)) (node (lf 3293443) (lf 127558583386144) (lf 3293443) (lf 3293443))) (node (node (lf 2080563215) (lf 918836587491065914) (lf 990893084231794726) (lf 2080563215)) (node (lf 11953940561512800755716) (lf 8855355976573503766558) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642313) (lf 918836584605384762) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473717) (lf 7969633027961332547596) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598023) (lf 3539315) (lf 792711605111881742) (lf 598023)) (node (lf 12550791339) (lf 138547391594586) (lf 12550791339) (lf 12550791339)) (node (lf 5302181903) (lf 1008919572671741996) (lf 5302181903) (lf 5302181903)) (node (lf 1080995317645164718) (lf 8412724217184495861838) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187857) (lf 86870344515614) (lf 6789095455934860443670) (lf 1187857)) (node (lf 12148170899) (lf 95661135872028) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 9150512897748741242926) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 9396051980) (lf 8121147447) (lf 8121147447))) (node (node (lf 5973155865) (lf 1080959577006932014) (lf 828753594659684384) (lf 5973155865)) (node (lf 103916399648923) (lf 1117018059967332380) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101296856) (lf 9298167918430513791028) (lf 15101296856) (lf 15101296856)) (node (lf 3244303) (lf 15235072038) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884652056) (lf 1080966174076698682) (lf 7969876242132420296752) (lf 10625756950164884652056)) (node (lf 98531217821735768226848774) (lf 1035914782559649822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803241) (lf 8486466146488078221370) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 990876589812301836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384593) (lf 3359103) (lf 675621310113693716) (lf 1384593)) (node (lf 26941189349415) (lf 1135030260460388448) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553310987325458780586000) (lf 1035951066443415596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 8486511197877514797142) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 1134993976442454046) (lf 91269531746326) (lf 1543675923)) (node (lf 103915996995733) (lf 1035926877187244060) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691900407449987383320) (lf 8486511175887282241582) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 13872496543863466033208) (lf 1130511268542185492) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102815008776331) (lf 1008905281503756340) (lf 120959432949792) (lf 102815008776331)) (node (lf 4228341807) (lf 783713202621235230) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 1035940071326974006) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440925) (lf 138001864163396) (lf 3440925) (lf 3440925))) (node (node (lf 55528894308389) (lf 1035940071326973957) (lf 118759604551736) (lf 55528894308389)) (node (lf 7047028807) (lf 9298275992726942973982) (lf 7047028807) (lf 7047028807)) (node (lf 13355938164704931299370) (lf 8855473085556978401338) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3539277) (lf 91268860657676) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 101164465455116) (lf 548869)) (node (lf 810740302977712260) (lf 1117004866700378188) (lf 1044939579771912254) (lf 810740302977712260)) (node (lf 7047094345) (lf 95663551791148) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 9298276008120105762874) (lf 1941675) (lf 1941675))) (node (node (lf 7379454317793767374980) (lf 3506559) (lf 6789095454835348815892) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 1117018059967332357) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 1080989262411497516) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 9150666042126304673878) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 8925921324) (lf 855787293360242710) (lf 10134659219)) (node (lf 134702591025317) (lf 117653515976732) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509769) (lf 8855473078959908634670) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238713) (lf 15234924564) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102264984453258) (lf 1035926879268028468) (lf 14496235552) (lf 102264984453258)) (node (lf 4228243487) (lf 7896017198347805163550) (lf 4228243487) (lf 4228243487)) (node (lf 9003056068993060733092) (lf 1117005965339246646) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211553) (lf 2056380) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3424613) (lf 127552744914956) (lf 1204363)) (node (lf 2751782949) (lf 1117005966212005966) (lf 1044942872669454404) (lf 2751782949)) (node (lf 13893197963) (lf 117653515976748) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 1035940071327088716) (lf 8389501029) (lf 8389501029))) (node (node (lf 24740957921293) (lf 102258473926661) (lf 90169885884436) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 86864371630108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836757) (lf 963865983540707374) (lf 14832836757) (lf 14832836757)) (node (lf 2056403) (lf 1135043453861691482) (lf 2056403) (lf 2056403))) (node (node (lf 10182836931263069331460) (lf 126450682658821) (lf 846766900234190874) (lf 10182836931263069331460)) (node (lf 1515577) (lf 1008918473160097820) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 8855274923874838855732) (lf 15101305037) (lf 15101305037)) (node (lf 208915598835820) (lf 137999044706330) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2214846487) (lf 123151745204231) (lf 855774094523088932) (lf 2214846487)) (node (lf 4765294659) (lf 837756398149779486) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1035951066443415606) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522861) (lf 2056272) (lf 3522861) (lf 3522861)))) (node (node (node (lf 122887) (lf 3285391) (lf 855761998686978062) (lf 122887)) (node (lf 15637749925) (lf 123154228576346) (lf 15637749925) (lf 15637749925)) (node (lf 1062970472097464516) (lf 1135009369000722476) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 8265105228598277226574) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 131948911755269) (lf 104463537258516) (lf 96217938927759)) (node (lf 16174686377) (lf 3624239132) (lf 16174686377) (lf 16174686377)) (node (lf 5973401671) (lf 9297996778346138517550) (lf 5973401671) (lf 5973401671)) (node (lf 16712114357) (lf 9298276037806919712880) (lf 16712114357) (lf 16712114357))) (node (node (lf 963857191810515078) (lf 963865986695086126) (lf 10335420442) (lf 963857191810515078)) (node (lf 16711622825) (lf 126450683035676) (lf 16711622825) (lf 16711622825)) (node (lf 745503) (lf 9298122882434240004148) (lf 745503) (lf 745503)) (node (lf 3178761) (lf 1022424878559035428) (lf 3178761) (lf 3178761))) (node (node (lf 105014032031887) (lf 102260621656069) (lf 855775194034716710) (lf 105014032031887)) (node (lf 15369543875) (lf 8486430102297896402974) (lf 15369543875) (lf 15369543875)) (node (lf 136904835916005) (lf 9150503897146556252218) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473719) (lf 846758103201513484) (lf 3473719) (lf 3473719)))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 855787292823371790) (lf 79791760605869320014184452)) (node (lf 26941055131685) (lf 1035951066443415557) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071970524325265550) (lf 1026938369496236076) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992464) (lf 9150621001731984375886) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731789) (lf 1008893184392282117) (lf 738672804677025814) (lf 2214731789)) (node (lf 31339638579237) (lf 1008901980485435420) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108004270019068054) (lf 8486466139891008454702) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986798647) (lf 124804099473422) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877013) (lf 98959670804485) (lf 11811553312) (lf 14563877013)) (node (lf 9224227824150619963546) (lf 1135039055815114780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811075) (lf 102260621656118) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 15235153968) (lf 3277077) (lf 3277077))) (node (node (lf 2886000675) (lf 1135009369605242938) (lf 11811815472) (lf 2886000675)) (node (lf 127007486173379) (lf 8486511167091189219358) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052579047833768) (lf 1026922976333479994) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293509) (lf 120955674558476) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3293529) (lf 12617613324) (lf 155659)) (node (lf 1026919682362613892) (lf 963883575726948359) (lf 1540176) (lf 1026919682362613892)) (node (lf 15638012103) (lf 1116988373152940076) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 8412643151291691417676) (lf 1958059) (lf 1958059))) (node (node (lf 1812062219) (lf 123154228576263) (lf 84672327663636) (lf 1812062219)) (node (lf 105015240155303) (lf 1080990361923141637) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761491) (lf 1117024657037197356) (lf 1761491) (lf 1761491)) (node (lf 679987) (lf 1035951066443415642) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 112155286667269) (lf 107762206408726) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 131948911968284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043033) (lf 837768490630168628) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933496) (lf 1022418280549646358) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15944730714125) (lf 1116991672560844852) (lf 7010510435711887654948) (lf 15944730714125)) (node (lf 105015911243935) (lf 9150395795362336374814) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563847118798918) (lf 1026938369496236086) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195173) (lf 1044959921273897028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3359079) (lf 6051207674188580175886) (lf 1597587)) (node (lf 3288670245) (lf 117656670388310) (lf 127556503011396) (lf 3288670245)) (node (lf 42336231399437) (lf 126450682740780) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 8412724216084984234060) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017446539126980612) (lf 113258623778844) (lf 91269397528596) (lf 81000834017446539126980612)) (node (lf 62125695688745) (lf 918821190502694940) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832672917) (lf 1035923578652377134) (lf 14832672917) (lf 14832672917)) (node (lf 1728691) (lf 9298185957018279116896) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 136347495268357) (lf 101165404979226) (lf 1237015)) (node (lf 66524279136297) (lf 1008919572671741980) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553499295948) (lf 8265060178308352278580) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054703804) (lf 15234973722) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 17044242358287) (lf 131950321729590) (lf 118758262374436) (lf 17044242358287)) (node (lf 13624729795) (lf 9297996769550045495326) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 1080989262411497526) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178801) (lf 1859804) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1171591) (lf 3457393) (lf 9529720846) (lf 1171591)) (node (lf 1400875) (lf 126450683035653) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1008918473160097836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909359) (lf 9150548944137946316878) (lf 909359) (lf 909359))) (node (node (lf 113811198697611) (lf 136347495137287) (lf 107762072190996) (lf 113811198697611)) (node (lf 3691421747) (lf 123151745122332) (lf 3691421747) (lf 3691421747)) (node (lf 5839151175) (lf 8265060175009817395246) (lf 5839151175) (lf 5839151175)) (node (lf 2007269) (lf 1022407284762116108) (lf 2007269) (lf 2007269))) (node (node (lf 3825410071) (lf 1008901980485435397) (lf 127553684439066) (lf 3825410071)) (node (lf 34638576050203) (lf 1026943867054456860) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 1080962874132348980) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 15235055652) (lf 3293449) (lf 3293449))) (node (node (lf 104464276209814) (lf 1008908580038639674) (lf 14765309990) (lf 104464276209814)) (node (lf 15369609413) (lf 8265105202209998159902) (lf 15369609413) (lf 15369609413)) (node (lf 132506789404841) (lf 8265069188806141919290) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309881) (lf 81373255860236) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384583) (lf 3375485) (lf 882783597659455502) (lf 1384583)) (node (lf 11068262641749675245580) (lf 1080987064797626464) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750412365) (lf 123151745499180) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856689) (lf 9298276019115222040654) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436088337) (lf 1026907585385365534) (lf 120956345647126) (lf 5436088337)) (node (lf 11363716797751741530132) (lf 1135002771930857500) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777753) (lf 1008901980485795886) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 1022435872199081998) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437673631771) (lf 918833285130780677) (lf 104466221613088) (lf 32437673631771)) (node (lf 16980091067) (lf 963857187447603230) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 1116994970222805046) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 124806918438968) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 112156226453509) (lf 855787295641944120) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 8486529181489698734110) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 1135009369000984634) (lf 892971) (lf 892971)) (node (lf 3227975) (lf 846766899294666764) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 990899679556829196) (lf 548883)) (node (lf 88859811084653856798556166) (lf 113258758094926) (lf 990910678028714046) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 927840484519739436) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 8265105227498765598796) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 2953019397) (lf 855765297221861396) (lf 13624254603)) (node (lf 105015105904807) (lf 1135033558256893957) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134419) (lf 7896017207143898185774) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 1035953265466703962) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 117656670355500) (lf 127553416003606) (lf 14161240211)) (node (lf 34638441930791) (lf 927843783054671900) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885001) (lf 1008905279020384308) (lf 16711885001) (lf 16711885001)) (node (lf 1121530463204868280) (lf 16845553686) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1279039888305586188) (lf 112159112134710) (lf 8560081973902582349860) (lf 1279039888305586188)) (node (lf 12819308721) (lf 86867458834462) (lf 12819308721) (lf 12819308721)) (node (lf 135805324288199) (lf 1135024762163740726) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260711) (lf 1022435875957178438) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106501) (lf 3539303) (lf 990874390923231246) (lf 106501)) (node (lf 7046832169) (lf 1035945570965700694) (lf 1044953867785797712) (lf 7046832169)) (node (lf 12249124497688531386380) (lf 918836583665713196) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177933) (lf 9298167931624653324364) (lf 16175177933) (lf 16175177933))) (node (node (lf 112159649513604) (lf 6040027143) (lf 990893083023835156) (lf 112159649513604)) (node (lf 11215841098488869093392) (lf 1008893184392282140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990910679371776148) (lf 7600896323561772761134) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121131109) (lf 9150666047623862812768) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517546408279848181766) (lf 810743593928343557) (lf 120958896783386) (lf 84023517546408279848181766)) (node (lf 11511025036863824265240) (lf 1008923970718318620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510272591) (lf 8265069185507607035956) (lf 6510272591) (lf 6510272591)) (node (lf 909375) (lf 124807723647008) (lf 909375) (lf 909375))) (node (node (lf 2080595983) (lf 138547391594550) (lf 96768163708966) (lf 2080595983)) (node (lf 11953832472922519257092) (lf 8265060166213724373022) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227497) (lf 1135043453861691446) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309873) (lf 639588115048153100) (lf 3309873) (lf 3309873)))) (node (node (node (lf 139271) (lf 3391859) (lf 7305658328797149446158) (lf 139271)) (node (lf 3020251147) (lf 136347495645189) (lf 3020251147) (lf 3020251147)) (node (lf 44535523106831) (lf 1117004865827602476) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 1080977167783510094) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 783713205506916382) (lf 14765162516) (lf 7600842263877932630150)) (node (lf 3691405347) (lf 136347495268380) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748119) (lf 7896134300734210031662) (lf 119311441748119) (lf 119311441748119)) (node (lf 991351) (lf 124803965648908) (lf 991351) (lf 991351))) (node (node (lf 5972893717) (lf 1026916381478387758) (lf 103365099159584) (lf 5972893717)) (node (lf 1414162721943142426) (lf 1135030259721961500) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287299617) (lf 8486511179185817124916) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 1022425978204897318) (lf 3260685) (lf 3260685))) (node (node (lf 53328528793629) (lf 1035930177802911802) (lf 1044938479454978096) (lf 53328528793629)) (node (lf 98530627489893313900199942) (lf 9298122870339612098590) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388457) (lf 9298086856935755857978) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473723) (lf 6789095450437302304780) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384581) (lf 3473789) (lf 118756785979406) (lf 1384581)) (node (lf 11068532857727317475340) (lf 1117015861950873696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62128917192781) (lf 136347495645228) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990128) (lf 1117010363385856086) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456909) (lf 1116979577059786757) (lf 846766899965755414) (lf 11879456909)) (node (lf 101716973740197) (lf 98962086723612) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 1116988373153300526) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 66527500640313) (lf 1130488178797658132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85232590831888008332066826) (lf 98962086723589) (lf 1540128) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1116979577059901470) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 112156226453558) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 15235219512) (lf 3326231) (lf 3326231))) (node (node (lf 29140078338083) (lf 1008918475643289676) (lf 104465953177656) (lf 29140078338083)) (node (lf 4899528773) (lf 9298194927933650157598) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 9150593969139103825978) (lf 811083) (lf 811083)) (node (lf 3440973) (lf 90169349013516) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8560262104693537964044) (lf 1335429)) (node (lf 1035920284480454790) (lf 1026933973664432206) (lf 127556100358206) (lf 1035920284480454790)) (node (lf 13893214411) (lf 1080962874132037676) (lf 13893214411) (lf 13893214411)) (node (lf 7584194661) (lf 9150548943038434689100) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 98964972404764) (lf 6125057704176870785044) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 1117024658043895920) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832787653) (lf 9297969756748374245422) (lf 14832787653) (lf 14832787653)) (node (lf 2023651) (lf 1117019159478976602) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 123154228576300) (lf 855768595756744730) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 1080966172666970140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9150593986187843141784) (lf 837768492777685044) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 208915598835820) (lf 1022418280818081818) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 34636831121435) (lf 8926216246) (lf 828752496758816804) (lf 34636831121435)) (node (lf 12752224440) (lf 1116979577059983390) (lf 12752224440) (lf 12752224440)) (node (lf 9076870068535266394310) (lf 131948912263222) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391789) (lf 124809065988176) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155205) (lf 3391851) (lf 693632413309550606) (lf 1155205)) (node (lf 12416524455) (lf 1135024762163740677) (lf 14765719640) (lf 12416524455)) (node (lf 121509793849485) (lf 1026922976333217836) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 8855473095452583051340) (lf 1957999) (lf 1957999))) (node (node (lf 81605370651179753903570950) (lf 125351036682245) (lf 972880883537870868) (lf 81605370651179753903570950)) (node (lf 132503030849705) (lf 1116979577059786780) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269854576788) (lf 8412553062806469427246) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7852564533) (lf 9150666049822886068324) (lf 7852564533) (lf 7852564533))) (node (node (lf 711652314142883974) (lf 918829986595848197) (lf 990899680496353306) (lf 711652314142883974)) (node (lf 12416622745) (lf 1117010363385823260) (lf 12416622745) (lf 12416622745)) (node (lf 6107619407) (lf 8265105214304626065460) (lf 6107619407) (lf 6107619407)) (node (lf 3416479) (lf 1859616) (lf 3416479) (lf 3416479))) (node (node (lf 4228112407) (lf 927843786745823290) (lf 101166210285606) (lf 4228112407)) (node (lf 112713432342723) (lf 9298077834343338311710) (lf 112713432342723) (lf 112713432342723)) (node (lf 66528037642281) (lf 8265060181606887161914) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522869) (lf 78074720927756) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204805) (lf 3252619) (lf 96766553096206) (lf 204805)) (node (lf 11745452171) (lf 138547525812314) (lf 11745452171) (lf 11745452171)) (node (lf 113813078204559) (lf 1026933971449659436) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 8486511193479468286030) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 927828393717252126) (lf 846761402407534614) (lf 1140973581)) (node (lf 12550824099) (lf 837765192095219740) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 9298086850338686091310) (lf 118211661586583) (lf 118211661586583)) (node (lf 974951) (lf 15234859020) (lf 974951) (lf 974951))) (node (node (lf 10268893333) (lf 1116988373152940037) (lf 11140382752) (lf 10268893333)) (node (lf 103916399583387) (lf 1080990361923141660) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843420) (lf 9150666023434607001652) (lf 1843420) (lf 1843420)) (node (lf 3260687) (lf 16845684774) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164884652048) (lf 1116994970222804997) (lf 107763951239216) (lf 10625756950164884652048)) (node (lf 118210990497987) (lf 1080950779504443422) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150666052579048063176) (lf 8855401027962940342330) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 84671790792716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646737) (lf 3383707) (lf 6051207677487115059220) (lf 1646737)) (node (lf 34637904994347) (lf 1035953265466703877) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553901283135817486237712) (lf 1080987063388209196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 8855446079352376918102) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 95666437472300) (lf 96767089967126) (lf 1812111379)) (node (lf 99517816152213) (lf 1080962874132037660) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 8855446057362144362542) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456473) (lf 1022425976996937748) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 837756402512576650) (lf 1026919677798285317) (lf 13153894432) (lf 837756402512576650)) (node (lf 4228341791) (lf 8264925058224903012382) (lf 4228341791) (lf 4228341791)) (node (lf 128108474179749) (lf 1080976068271767606) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473693) (lf 15235252304) (lf 3473693) (lf 3473693))) (node (node (lf 55528894341157) (lf 1035940073407561804) (lf 14765457464) (lf 55528894341157)) (node (lf 5436416069) (lf 810743593928343596) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 9150620990736868098106) (lf 1958125) (lf 1958125)) (node (lf 3211601) (lf 792710505600253964) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 855787292689154060) (lf 90119)) (node (lf 1026913085091496068) (lf 1135019265209892940) (lf 12752224318) (lf 1026913085091496068)) (node (lf 7047159881) (lf 1008901980485435436) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 7896134317226884448332) (lf 1958115) (lf 1958115))) (node (node (lf 1138699) (lf 3539327) (lf 846761402273316884) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 1117018060839911524) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151171) (lf 1117018059967332396) (lf 5839151171) (lf 5839151171)) (node (lf 974899) (lf 9298239994716249522262) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 3624239111) (lf 12617695254) (lf 10403094675)) (node (lf 103915996881045) (lf 6040240156) (lf 103915996881045) (lf 103915996881045)) (node (lf 136904298930391) (lf 9298194936729743179822) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 16845537300) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 837756402512576650) (lf 1080962874132037637) (lf 127558113624096) (lf 837756402512576650)) (node (lf 12819325103) (lf 810734800385507358) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 1135020364117164086) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244321) (lf 12751495230) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3457381) (lf 7969660050658608447502) (lf 1335435)) (node (lf 3288670247) (lf 1117005965339246599) (lf 13153992772) (lf 3288670247)) (node (lf 1679437) (lf 6040240172) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1080976068271882316) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217805837) (lf 102263507337244) (lf 6789149498030877360148) (lf 42334217805837)) (node (lf 1450033) (lf 810734797835190300) (lf 1450033) (lf 1450033)) (node (lf 16443449541) (lf 95663551856686) (lf 16443449541) (lf 16443449541)) (node (lf 2056371) (lf 8486529217773582450784) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 126452763508780) (lf 90170288537626) (lf 12147925139)) (node (lf 31339772813353) (lf 1026932871938015260) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 7600977391653600460852) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 1022435873004388378) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 34636831121423) (lf 123154362794038) (lf 104464611000356) (lf 34636831121423)) (node (lf 5570601027) (lf 8264979101420431556638) (lf 5570601027) (lf 5570601027)) (node (lf 1908841) (lf 1080987063388209206) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 1044959922616074328) (lf 3408175) (lf 3408175)))) (node (node (node (lf 188423) (lf 3375473) (lf 78070694543374) (lf 188423)) (node (lf 12416589993) (lf 125351037190149) (lf 12416589993) (lf 12416589993)) (node (lf 990904631520952460) (lf 927853678659469356) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 909415) (lf 8412679181188222074958) (lf 909415) (lf 909415))) (node (node (lf 113810124972175) (lf 131950321729564) (lf 7305793440084505690132) (lf 113810124972175)) (node (lf 16174686353) (lf 112155286667292) (lf 16174686353) (lf 16174686353)) (node (lf 5973401623) (lf 7600977388355065577518) (lf 5973401623) (lf 5973401623)) (node (lf 16980549861) (lf 1022398488668962828) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 963865983540641799) (lf 118757591285786) (lf 1253401)) (node (lf 16711622809) (lf 131948912263196) (lf 16711622809) (lf 16711622809)) (node (lf 712783) (lf 1008905279020679220) (lf 712783) (lf 712783)) (node (lf 3211529) (lf 124805576261668) (lf 3211529) (lf 3211529))) (node (node (lf 105014031999119) (lf 102263507599418) (lf 8560145025396877279270) (lf 105014031999119)) (node (lf 13758963909) (lf 9150512888952648220702) (lf 13758963909) (lf 13758963909)) (node (lf 128108608659657) (lf 9298077849736501100602) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522871) (lf 7231790286609372577804) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1106053) (lf 3473785) (lf 12617629710) (lf 1106053)) (node (lf 24741897609229) (lf 1035951068523839584) (lf 24741897609229) (lf 24741897609229)) (node (lf 130855776895118) (lf 1035945568885194796) (lf 130855776895118) (lf 130855776895118)) (node (lf 13577312605488510992432) (lf 9298194954321929224270) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 1008893186875850782) (lf 828744798566613014) (lf 3288473613)) (node (lf 31339638464533) (lf 1026916379263352860) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 8855401021365870575662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 1022408384407977998) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139161) (lf 98964972421172) (lf 855785088431357984) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 1135043453861691420) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811043) (lf 1008908577555300406) (lf 811043) (lf 811043)) (node (lf 3293461) (lf 16845766704) (lf 3293461) (lf 3293461))) (node (node (lf 11208532131) (lf 1135009369739460666) (lf 118759067680816) (lf 11208532131)) (node (lf 127008023044291) (lf 8855446048566051340318) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052578913616040) (lf 1035930175722438714) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342661) (lf 9395503116) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 855760900383555596) (lf 286731)) (node (lf 1368103) (lf 963883579015348302) (lf 14497054808) (lf 1368103)) (node (lf 14564270277) (lf 1135002771930857516) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 8855365009061525962828) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 136348368306183) (lf 792714901499150356) (lf 9597722763)) (node (lf 97318524477583) (lf 1117019159478976517) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728707) (lf 1135039055815114796) (lf 1728707) (lf 1728707)) (node (lf 13651122103079349665842) (lf 1080987063388209242) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12013723795) (lf 112159112134700) (lf 10066984982) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 136347495350300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 918833285130797108) (lf 15101272265) (lf 15101272265)) (node (lf 1121531563521802424) (lf 1022425977131155478) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888187405) (lf 1116991671687872519) (lf 7305658340891777351716) (lf 18143888187405)) (node (lf 105015844126878) (lf 9297969747952281223198) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798886) (lf 1035945568885194806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227941) (lf 15235317828) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3408231) (lf 6124994650483552600078) (lf 1597603)) (node (lf 3825541157) (lf 1008923973201428566) (lf 13288210502) (lf 3825541157)) (node (lf 44535388872717) (lf 131948911968300) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 8486511192379956658252) (lf 7315497005) (lf 7315497005))) (node (node (lf 112709673787531) (lf 117653515763719) (lf 96766955749396) (lf 112709673787531)) (node (lf 62125695688721) (lf 927828389891653660) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443482261) (lf 1080959575597170734) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056518695862450) (lf 8855473106447699329120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 47832447049751) (lf 136348368306220) (lf 855787293628678170) (lf 47832447049751)) (node (lf 66524279136281) (lf 1080977167783411740) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510305367) (lf 8855355988668131672116) (lf 6510305367) (lf 6510305367)) (node (lf 1139548161054572732) (lf 16845586458) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 34636696870935) (lf 136348368306230) (lf 14765293604) (lf 34636696870935)) (node (lf 14161600707) (lf 7600977379558972555294) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 1117019159478976566) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211569) (lf 2056412) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3482023) (lf 6125057700878335901710) (lf 1237127)) (node (lf 3154485291) (lf 126452763508826) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097415308) (lf 1026932871938015276) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194343) (lf 9298122896727891165262) (lf 16175194343) (lf 16175194343))) (node (node (lf 113811198828687) (lf 138547391594524) (lf 891794095449096212) (lf 113811198828687)) (node (lf 3959857203) (lf 125351036813340) (lf 3959857203) (lf 3959857203)) (node (lf 5839151127) (lf 8412634127599762243630) (lf 5839151127) (lf 5839151127)) (node (lf 16443547829) (lf 1022418279878557708) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893719) (lf 1008901982968873006) (lf 747687700647411744) (lf 5972893719)) (node (lf 1414164371814629418) (lf 1035951066443415580) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288977) (lf 1116991671688183860) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 1022413883576811558) (lf 3326217) (lf 3326217))) (node (node (lf 104464276209806) (lf 1008908580172857402) (lf 846777896827027504) (lf 104464276209806)) (node (lf 8412634141899923931268) (lf 8412679154799943008286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 8486430117691059191866) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 6051207673089068548108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646727) (lf 3391869) (lf 107761669537806) (lf 1646727)) (node (lf 11068532859376786292772) (lf 1117015860944044037) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62127843434573) (lf 125351037190188) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124990184) (lf 1008923970718351446) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5436219409) (lf 1035914782559158277) (lf 10066591766) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 98959670804508) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769431) (lf 1026916379263713326) (lf 66526963769431) (lf 66526963769431)) (node (lf 136356019618006) (lf 15234875406) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 50029859676187) (lf 918833288956182580) (lf 12617121824) (lf 50029859676187)) (node (lf 139100906021045) (lf 86867458752542) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 1135009369000722486) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 1022435875017654328) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 112159112249420) (lf 12617973816) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 9150611968144450551838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 8412724206189379584058) (lf 909411) (lf 909411)) (node (lf 3260743) (lf 7010501415318493364236) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 107761535320076) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 1008919575154917454) (lf 118760007204926) (lf 127005338427555)) (node (lf 5302231115) (lf 963869282075574316) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 8412679180088710447180) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 95666437472284) (lf 81369229426708) (lf 10403045515)) (node (lf 105015105872015) (lf 1135033558861054054) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832836819) (lf 810743596478529582) (lf 14832836819) (lf 14832836819)) (node (lf 2007251) (lf 1080989262411497562) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 6040158213) (lf 792718200034033690) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 963872580610506780) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711884953) (lf 1035926877187260468) (lf 16711884953) (lf 16711884953)) (node (lf 2072827) (lf 124804904779802) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 113258623778870) (lf 96768029491236) (lf 1302559)) (node (lf 12685090993) (lf 1008893184392478750) (lf 12685090993) (lf 12685090993)) (node (lf 128108608413863) (lf 123151745499190) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 1044959921408114758) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3260777) (lf 82472901722126) (lf 172037)) (node (lf 7046897705) (lf 1080981567239487574) (lf 14496235600) (lf 7046897705)) (node (lf 12249124496039062568972) (lf 963872580610506796) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 8486529206778466173004) (lf 16980484325) (lf 16980484325))) (node (node (lf 112159850864772) (lf 123151744991237) (lf 8560117993903508357140) (lf 112159850864772)) (node (lf 11216124826914795094032) (lf 1026907583170199580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1098999269854691476) (lf 7896044228741662457902) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121131061) (lf 9298240000213807661152) (lf 8121131061) (lf 8121131061))) (node (node (lf 118207768879251) (lf 810743599364210734) (lf 12617728026) (lf 118207768879251)) (node (lf 11511308765289750265880) (lf 1026938369496236060) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 794711) (lf 8486430114392524308532) (lf 794711) (lf 794711)) (node (lf 210014640652350) (lf 15234367520) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 4228112411) (lf 138547525812278) (lf 7010591501604692099110) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 8412634118803669221406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 7600977394952135344186) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375413) (lf 6493893502061884063756) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204807) (lf 3424627) (lf 7969741115451901263886) (lf 204807)) (node (lf 3959808043) (lf 136348368306266) (lf 3959808043) (lf 3959808043)) (node (lf 5436465167) (lf 963883575726948396) (lf 5436465167) (lf 5436465167)) (node (lf 16040911023) (lf 1117005965339344974) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581174406) (lf 810734797835190277) (lf 127553281785876) (lf 7600842271574581174406)) (node (lf 12550840499) (lf 138546786959388) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 927837186790375470) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 1022435872064864268) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825475609) (lf 1035923578652311557) (lf 855774093314916384) (lf 3825475609)) (node (lf 11584834533905444192282) (lf 1035953265466703900) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101296856) (lf 8855446060660679245876) (lf 15101296856) (lf 15101296856)) (node (lf 3162383) (lf 124805710479398) (lf 3162383) (lf 3162383))) (node (node (lf 10625473221738958618640) (lf 1035930177937129530) (lf 12617908272) (lf 10625473221738958618640)) (node (lf 98531217785703672605851654) (lf 1008893184392773662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 963872580879171642) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506491) (lf 846761401736445964) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646725) (lf 3506557) (lf 14765113358) (lf 1646725)) (node (lf 11068532859376786243596) (lf 1135030259721961477) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62127843418129) (lf 138546787336236) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124957360) (lf 1135024762163773526) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 96766755192972) (lf 1116979577932939294) (lf 747680006884605974) (lf 96766755192972)) (node (lf 101716973740181) (lf 1008905279020367900) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900403601495359512) (lf 1135002771931217966) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164312) (lf 1022407285298987028) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85232590957989897410068490) (lf 98964972716084) (lf 120959030247456) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 1134993975837818910) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 1008918473160097846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 16845832248) (lf 3162395) (lf 3162395))) (node (node (lf 29140078370853) (lf 1026932871938015237) (lf 891813886658396216) (lf 29140078370853)) (node (lf 5436416071) (lf 9150666011339979096094) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 9298167921729048674362) (lf 811051) (lf 811051)) (node (lf 3457357) (lf 7010510422517748121612) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 118756651761676) (lf 1597573)) (node (lf 1035923583082487942) (lf 1035941170838618117) (lf 891820483728162884) (lf 1035923583082487942)) (node (lf 13758980291) (lf 102258474139692) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 9298122895628379537484) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 98959536390151) (lf 846766899831537684) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 1135039056419192944) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832787605) (lf 837765192095285294) (lf 14832787605) (lf 14832787605)) (node (lf 2023635) (lf 1135033558256894042) (lf 2023635) (lf 2023635))) (node (node (lf 83417800140907063963435012) (lf 125351036813317) (lf 84667764310042) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 1116994970222805020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107586635) (lf 8264979113515059462196) (lf 6107586635) (lf 6107586635)) (node (lf 208915598835820) (lf 124807187480602) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2214846491) (lf 9060433974) (lf 101166076067876) (lf 2214846491)) (node (lf 12752224432) (lf 1134993975837900830) (lf 12752224432) (lf 12752224432)) (node (lf 9076870068535266394278) (lf 136347495645238) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440941) (lf 127558583386192) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1220741) (lf 3441003) (lf 990876589946519566) (lf 1220741)) (node (lf 15637749927) (lf 1135024762768031830) (lf 127557845188696) (lf 15637749927)) (node (lf 130306960629957) (lf 1035930175722176556) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211047) (lf 9150621000632472748108) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723237347941498886) (lf 125353251864604) (lf 120958896734228) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 1134993975837704220) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 8486340039101441851438) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 9298276031209849946212) (lf 16980582645) (lf 16980582645))) (node (node (lf 7895918115861830975622) (lf 918829990421299246) (lf 107762474844186) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 1135024762163740700) (lf 16711622837) (lf 16711622837)) (node (lf 745559) (lf 8486466143189543338036) (lf 745559) (lf 745559)) (node (lf 3482023) (lf 2056224) (lf 3482023) (lf 3482023))) (node (node (lf 4228112399) (lf 963872580610506757) (lf 855787294433984550) (lf 4228112399)) (node (lf 13490495683) (lf 7896134291938117009438) (lf 13490495683) (lf 13490495683)) (node (lf 108807751456828358694338600) (lf 8412634134196832010298) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359031) (lf 6051198665889813790732) (lf 3359031) (lf 3359031)))) (node (node (node (lf 335877) (lf 3375481) (lf 7305739393590442262542) (lf 335877)) (node (lf 12550758563) (lf 1026943867054456837) (lf 12550758563) (lf 12550758563)) (node (lf 131405532684431) (lf 1135020364117164076) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913489) (lf 8855446074954330406990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731791) (lf 963857190602063902) (lf 693636811356061718) (lf 2214731791)) (node (lf 12550824083) (lf 918829986595848220) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 963865983809404974) (lf 135804116066455) (lf 135804116066455)) (node (lf 974935) (lf 16845471756) (lf 974935) (lf 974935))) (node (node (lf 12416393367) (lf 1116988374025961518) (lf 828759092217905184) (lf 12416393367)) (node (lf 105015911276699) (lf 1117019159478976540) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843416) (lf 918836583665713206) (lf 1843416) (lf 1843416)) (node (lf 3326223) (lf 124806381568048) (lf 3326223) (lf 3326223))) (node (node (lf 10625756950164884619280) (lf 1116994971095728186) (lf 8560181059691454447664) (lf 10625756950164884619280)) (node (lf 118211393167559) (lf 1116979577060278302) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063144) (lf 9150548933142830039098) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178821) (lf 792710503452639244) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384601) (lf 3408255) (lf 6789077440436839301140) (lf 1384601)) (node (lf 34637904994343) (lf 1035953267547095140) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461298454544) (lf 1117015860944044076) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958547) (lf 9150593984532266614870) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 98959536521221) (lf 828744800177422358) (lf 1812127763)) (node (lf 103916265447589) (lf 1116991671687872540) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 9150593962542034059310) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456441) (lf 124804502519828) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86871821664394) (lf 1026919680013271092) (lf 13288128544) (lf 86871821664394)) (node (lf 34638307647519) (lf 9150368773764572102686) (lf 34638307647519) (lf 34638307647519)) (node (lf 9003074085041039229124) (lf 963883575726948406) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490077) (lf 124809066807384) (lf 3490077) (lf 3490077))) (node (node (lf 88253503491431971867082756) (lf 1080976068271767557) (lf 891817192441036862) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 95661135872044) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 9298194943326812946490) (lf 1941731) (lf 1941731)) (node (lf 3244369) (lf 96766418878476) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p34171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59478380371eee3e6c1fb936f058208347ae928d03e107fe032934503fd4dbe35c86250ac20c3c0f985770e3e4aee412886510e53dde783803701da0fbc01783a91f220ff41608f5d9e2a011c7bb815704363d7418c822925753eae7d28f3f01da1bc47d5840302b2155423f87ff1013217440484faa6db057c042536b88a24d444cc86090cea4d3434d8693058e4cbc940870f0a1a146c9ad536989b207429b3c8050ed721a43b54a0f8a3602124ccc6090c260134029846513321c249b39369141d215643888550d1d4da67d28f9b08aa3bc2507c6a5009e014c34d84e7141e3eac2658f9aa6cf013c78a49998c260134304805308ca013c4cc8f1526ce0c647bb536780a23d724ccc99f0a8626629b2c1d913cf279c3b75363900e1d8e4358762a6c31e1c0f0535f81f604ca9add35b26bb14cc29f85431c894d6e9ad8e510a8e39ba9adc5370a72390a4b1c60912c619d29aac16102794ad69aa8e928ea34ad43a8535998ee150c62f4d19859e0b4c68c535791024cc643287c29ea71af442bc86510ae1a3a54cc85d101129ee3c1875790d21d5a520c80913cf21743c349b7936e4cc473b49b78a7e151c72c4963a6a24d3434d869314f61c3c1a385db0d361a94309860912c60b0c0429299009e139c52049638b921a6c349870f0e320e54997928d13ce2a644b189b706f63d4a727d3270fa929ee9a885db269a184c3048a7b0a36141c5204a5d90d61d42520ca5d0a7e150c5208e4f010a03cc2334a5d94ba39dc042854701e6119c72c4a7ba6a2176c9a686130c1229ec7498a5d0a7214dc72c8e7708ce1434079808494f74d342998a7b0a1a4d5629f8e8094f729ec997535386324aea9a8c6090cdd3d4e1088f52a69b18249a1c5d90cdd4cd67c28f3f26864cd49a6869b0d261c3c2888501269f3a2c29f8e78a69b154c7d2534b8ea221ac3b653498a6639c29a3c5170e1d292e5258a4901094d163c687468f8349543e05343867e1c641b9534189f61d2e032874b10154cee99d8748a67f100c0ac855509f6120499ec809267721743ff5339872e19c299bc04d05491e3e42e878ea66b1a6c30486930ba219c41cb870c8307059c0424181830600940c053338a0e1392998c5431c9d4cbe16382c5010912f632982a0896b12d434b84bc875f0ebc1d484b2a63b0b7c16e92ea8dcf1b9c98e52c38e2e4b0a996c171250d4cae3ee87d8a6531f14993c84f10654b1e1bc92c6a64b0fa42ce487b90f61f3c991c7370d0e0d3a990d27510d94c7e07980d2a63b04bc191531b812e05fa396c6330e594c6620880848eef21a43bb53178f124c563a58064a62709142f247cd903a1f32988c5970bc51d0e3a1879aa61f18d4337530d8ca619d2420c8410bf521be329829c8e7b1cf4437530b8e32096c1c38364a613096c30c5307819e119a982c3cd0889204643e8810a60719443375301821a05fa0a2c10d02894bfe19282a707314b8e2478491006113a638c92e289c713a434f84e2a5fb193437083810e6d4bee212842300614be638e873f25ef1b743238736a5eb158c2c852f38ad619541f486ed0b494bc611f82390b014bbe2b5856f043520ee3a1883b0bf54bb62fd886d10fa20ea40cc7f9103e1e8a3a0c7411031204e4388812971b15145c652eb8842107c01852e9805a05fa973c83111014b962b6856f00614b8e1c48368a5c321d43fbc84f0fed4b7e294863b0e614b76311846f082e029c21a52db8e8621ec39b52d98d721c7a96bc66725ab21bc4388848a5a7177c42352d18c821cda967c6390c314b362b486c70c6e1602965d1790fa343140c790128f4f033c12d838d05411cfe960887a88b3158c3e887d50e7a1cfc3d3882f10820a242c884590bf51ea63d4883190ca20c2964c24f05560a1241ec83d0bf54b1e169834ea58b095c1698356a587149c364872aa58321f443652bf909e1eaa95ec2190cae087295dc33700ca1f2c3a5c8450e954ae61d483ec8627010411c81e704110c26184869906250a36028823b051a086295bc763256b21ac3c252b381ca075a085c10b02121aba958c2d706c14abe35086ad09c14ab601f816301094aae2cb840d253516662b585990c314aa60f38206a54f014c1d6841d07d54a9632a841d0c314a6e028929aa547014411e8084a543041c095529f801e000411781fea53b041c0b1812aa537087401783eea533014c2068084a52f462c3319182a52b0e548b2529386b205f2058c03d01611e36435878ca51f01449475291847201440f3821ca51f087400e8084a51b014411d821ea5170044003800100ca0f543a287e990d21fa2944c74310da1c92943c355250b1a3429152838e2e18dc363872ca5030d141a38084a4ff14442ad527d8f3e1fd493dd2530bf210da93cc5331d3549de32c846aa4eb21f43e7527385a61b841ab9271a4ae1cda937c6eb0e1d49b61f18030a4d7033c15052538c5e494a926c5610d7a18a492652698e320db41c4872d0c0a0d82933c2d7062149962b4857ea4c71dbc42e875aa4c3094c1a9525f82e60d5a397c7170e5d49762b483cd0b0d496e35d92598c5a1c7a92bc87f24ab21c43e85253814e09d2928c2cf069d493e38b872ca49b07f42bd524b88221792924c64d049e1cdc923c5fb10fe20f6438883ca48b0b4c1aa524385ba08722efc87d10f517762ee80830bbd) (ReplayFast.packedGroup 6 0x1c3a24ec6c3093a1aba469c651083a119a419d12121da06b482548278042008c0bf47d98d86145438547ab8ca24d0a22cc33f0611086e3ec87dd104d019e033812f85824c32033c21b008615fc033801d00ea04bc22c86c5067e4d3416586a104321c3489485a70f561f3c469837b06f224e23e7c90511fa0ddc48547ab8f5618b44698253069e1f3c3ea887d109e21b441988d925b2255246cd2d9135229fc46ac5630c921b9446a48d38c5a274c49d899313aa158435c82110c921b942c787c3a51220b23d5c927120a23f448585630c921b94108825726f5116610d812f008615fc22c893712fe25ac31285918d72095c3924459843604bc021857f0d761644316845912aa274c127872586f6234a22cc21b025e11642c881fd0e4a1eac49d83790f851eae1c087aa8e4b086c09784590b2224e439287ab808207f48d345918f5623f41c085908f5724e409785910e4b0dec4c94459843604bc021857f00ce007403a83750e4a086489488d9126e25fc4b589850ac2189412b82d3069e084437286490faa116442787ab12e123660338075003a086c0978725043244a41ba80430afe23643168a3512aa274c53f824f24a2158c10886e50c921f5422c884f143a1eae3d588330ca20a149cb858e946b086c097872511b218b416686bb06ea28d449d8253270928d610d812f0e4a236400e862d0d76019c03a821906ea4e1c0fe912900824dfc4ea48d986ea1646097859091ab08442c748d38c9a21ea449c03f00864e523a1c7430f9d1c9609787248b231aec021857f11fa242c2c889208f531a5c26a870e8e4b259c1ba80430afe1aec4c989a9127216469288625270504be09786c505ae4d32097c06700ea007410c9129008615fc097889300ce01d400e8219007a010402185910dc21c9449b897f130a193412783810ac208448e1918d1fee15cc134858f0f520a12392c06700ea007410c803f007a0104392895514fe0e04108918d237e3fdc854826905ce46cc1cb91b68e4b18b40fe82cd0d76019c03a801d043201043e1872505d60c548c847258f7a1f7443c87248b23010447e89011242249c32683810dc21aec31282110b224632449c9a912ce24e4482862503fa093c449826f1272019c03a801d043201043e1827f2321224e3d287dd10f2496a3e1c041234d04be9cc80430afe01d400e8067043244a41c48375025e25544bf892111da29fc12782cd0422496c32686e110ea21cc42788650f561f0c14481bb064504be03a801d00ce01cc020821922520e24370801b027a006403880d106ea189435c88d3025e24dc46c89850c9a08448278893109e21d438f4893849e158401e80430f5620cc142858f04d215cc7fc412f8dc2006403880670712034402082cd03fa224c82788d512b23f3c3758a35025e43d48168393050243ca7e7c6b90c4a158436188f110fa214c34784830a9214ec51a933314cd235616686e1007e00f4020821111aa1bac4a2812f1f9e41f47f090e491ab1ae431285610d8623c443e88530d1e120c2a488d491e3158441087b70aee0bac2d383250e19235629d89452666253a449c389007e00f402088d511e2084484e8fe9229e063c44948d38d721894370801900e2019c06883752252010447e890111a6249c3268211209e164638f82cd0ac221d4439884f10ca20cc3e185910b1e0c741e885a70ae60b9c855539b8d72189438f53998712236c2a2899ca25315ac894504fa1e2413c0d0914ea72f169c15386708f771eec3d0c84f0f414e5628884b4a22f00f4021844ea11f445c847818d1fbd4dce3288468a4a3095c928515ba13606347f351298b921ba49b950a7a252429c0c4915aa7274e2c10782a705094e4684d938f9fce0634891538d8ca219d29c5c5c92713193c33852c183fa465a7f0c18f112d21ee38f92c110f53f5e7eb8fe1031a446a7ebc189031e3f5a9c3c257059e4e161a79383a5121f3a269c4d30d5d4d3601f804126994dbe17086ae91f7095c1bb834e904f221c97b421ba6de172454b85a7008615fc54585610436194c499862905821b7432388fb13221af40fe85771042209c43e884f0f9e20b43dd858f041e4e0c1d0829d064a096c1758d1913c94e0e1c389b513ca4dde12992c691f70cfc1d0838b26ee23ea9c0c2eb26f3209c42787ba84374de403a806726de172400e821b12c22a5c02089b526ff08448c8537d904a21943cf5379a6de172454b89610c92169c021857f1516158401f804126fa2644362833f06120c3c4da836b05961b94108893313ca163c127837726f14df6021857f151607f4499537b8b1e4de6727834ea6ef151452d53758c1a19d2865d2bf0fa9431e1128f58a15700fc02190ab218e162c865536f8d864dba9b9c64f0b3d4dbe9b7930314514dc653c853314b54dbe29c854714f228fc9b5c6eb0a0e1c2a9a8c653058219c22bfc5690d8217442bf534d867e0c3a9a2c9130a8624627d5c50109c1258e42788268d27258c01f803d00861a94309869308924cd47d5933b93de14cc4fa4fab807a010c7d553358a2212e27d5cfa51f2210bc76f4f778f12077a7aec6470b191d2642e874900c91e2e40181d90fb61e2a4ccd33b00c9258e9b58693269a4d442ed86090cea4cd44b189990b92169c2b886a70d46185432e86f11f4a3cfc0768fab0e120b1c042850d02c2)) (q (ReplayFast.packedGroup 6 0x1b9410888d526520c72a0dc5630dca215aa0cc2d706c54ef603b93bca82f09841b254158b4e167aa09c25b27d5504635d8720a81f1d3c4365317a62e075aa06c3a90971502e359935ea8130b4c1a8540782c2050aa02c5a70b01500e03e83cea803123425b53ff85ae0c329fec35903014fee32c8618a7f30b5c357499984a60d5223ec99908f94fde12f93f584c24b8a9f9c09301614bc637492f0a7e321dc9f7c77f03214fb61f48460a7d70dac958534d8b8a4d329f4c38727554f9e19f870ca7cb1f743ff53e38b4e1c2a9ebc02705c14bc62e2859d0b4617f432b92f127ae08629f0c4ed0ded4f7e39f871ea7bb195c2ce53db8d7e1ba42e28637250643d42c08371068a4f660f58204a7af079c2c053d587520faa9cac52927294f4e24684b2a7a3066488540c384ba030c15053cf827a139a9e6d18322fe115482653cb847e08629e4c10b05ee04aa9e3c5fd0c0611823edc3b50fb601929e2c6370d8e1caa9dec6eb0a16020c040807d0d8612343ec929908224ef21e4c639079249929e1c25b05494f06192830aa73b18dc9ce53bf812e03429dec4b909ce041409e53bb8e7a21829dcd3b30e154ede08693b582be04f29d9c24b0bc14ec635a85ab0df14ebe29384b684b30a84151825904394eb60b1812aa757096c1b053a983fa218a06cc09701b14d3631c934ca74f15a41e684b9274b042c09553a3a316461437a916a8f6b1d1c3da82b6a74308dc114884ea73f1b34932539d8d8e4992438c6eb00fe143438988710e1d4e6629283cd091a13f436684b2a60b107431c852526094e5e31c9304a72b18ec3955387812e034a9bfc41d08c14dee15f82bb01094d7e315871ca6ab18e4366934d879a4992996c25726594d1e1b69282a67f18dc961532d8e3e4b269908352a58b18ec92752938c7614ac3955289a09a068c81b52738482083287ac6bf0e193d7612485e091e3043c09e487d821a04f215cc7470f6a0ae2438c6c10bc113be27786f690d709242f2486981e6035a231c60b08c521961d483ee899f1b7c26748638d7a23c242ec04d2511216e20c932c90b303b499f485386f249ca427c56321e91ea634f87a8909b011c9af48458ac63d72421c645259120de1bb92c4905b024494945758ac215d208fc037023d16362b1858c840300e410043b780760eda1dac03b07690ee601d83b8815b00d405640a9806a02a2055c035015504ce0238132826b011c09a4131808e04c2091c037024502ee02280ba817f011405f40bd808a02f2060c045018108560248214842701241094125806e04921ddc03b0775048601b812087af012c1eb43d980960f621eac04b07a90f6e02583da8b1f158c2c7479d90e21e72411c87110451d3e43e874e903f21f44164795908a1e523aac8450ea9200642288368f6721143d9475d908a1d723f7c84510011fb642287ee8fc721743f1479390ba1e4a3b7c85d0edd1f7642e87ec8f8f1f743e347bd8fba1ef23d2c7dd0f491e063ee87808ff3207c3fc477f903e1dfa420c84f108120e6427884c904b219443147b990ca1ee23f3c86510491f6e3ed87e6901f1f6c40748038fb6200a3f8c7db0fe1207640e88388f6b20743da4797903a1e5a39cc86b0e711f8643587e08f2321a43c8468f90b61a3a41fc8590d1d1d3e429868e8bf7210c2fd474d907e17ea032c74f00c91d1e3a680648e8b1d1c032473b8e8a019200bc73b002d1ce639c80168aef15842bb45798ac215e22bdc5610af50eb602983ac946b15b451a5343809e4d5299ac6c526994c7e026931ea66718d49c651178c6a445a349c7170d251cb638b872ca57b014495e532581ea02c2978c56925e14ae602992b88f4f19643d34145809e051296fc71725bd4ac638c92b0a55308e4954529d807e4a72955c23f25554a8601f92a0a61b0244058421980a2086210ec05104390886028822087df014c1f743ed80a60fb21f5c05307d50fc602983f0843f014410f42078082081a921c05124850da638c8368816b00f405a41f18ade07c21d8c56d076104ae01f812a81ab013406a40d9809a03622d2c56b0b4904fe027813e8283013c0a04143809e050a06bc04d01ad034602680d081a7013406940b3807a02ca05bc03d016d04f6027813c8b0315a42c045858ad216122d1c56b0b4516862b585a08b3f15ac2cf459d8ad61672102c04104090836020820c84130104104420b8082082a1e7c043079d0d8638c836086c71c641b143658e320d921b3c71906cd160e2b485828b0f15a42c347338e2e1cca398c7170e611cae38b872a8aff18c42bf52ef80a24bba96cc6250d724be2944c0d10132026e04d8618a38712848f451b7a0f2066c8a651b3a3d6479c37a91d2a31b1844130825f0d5e45de2498495006144868ba920d0aaa483a87ac6470b1d0eb61d683ec8f7f1a5434e870a899f0b3435e81fd05d61ef43db87dd10fa216c3df868f099e0c7a879c6c121cb174438550c38c5207f413750aba15614ec2998be0a1573a4c2a28beaa1531bac328856b0b924c9283ec6c3268d413e895818b1ffd40b685c81892259404637584e50d2e1c3a7fcc6eb0d8614043874d078c9a191c6834ff7891a12e27f0c5391fb714cc72c47158d864cd2389c7130d221c527e7d0112186063c8bb4a358816103c1d84a0f8a32283a4c2c189031e3f6a46cc16102be) (q (ReplayFast.packedGroup 6 0x204368804b20e23bc47778105111e418c17b954a911f012c838840b0106020403e86d1111d4c4611f9310aaaf1bd42b98a8893030b9c2b98980aaab050401694d70b360fba447c04920b2012c8388ef11dde223c10e802b03de552e5138140911f41d40249059009641c40278ef11dde165c2cd954b20f2535c37a8141111e0f840424a2789ba137c3574055809641c47778ef109be137435784bf20ea1544024905907d2165caa5907900aa1bd483194cb05e6419a02ac05500ae016c27c8a271532152caa9c78703bd4a6e040807f25355546389954f847a0872aa6c10502ba0502aa5c5970b361c2aaa4c15d02be40a41739062aa8f079c10252938d924a4aaa2c209062609142cf554385ba097c1b055418b4a4f2c2ce553f8b0e09149324cc788ea11c4663553d82ca4a82a78c6b529e1539607a8448877b18d41de844895c75394570853f15c55396a728ae52a7713f42af55398dc21cdaa9bc243041954d63769434aa6715ac3769446aa6312e422084b6aa5f18cca1ec36f2879511e24694468cf34cbc33bc6790bfa19daa96c6bf0e5954ae38e9529a7761bdaa93c3e92886547c27585a5268608fc0158218aa4b0f44230552390ea20e4332552189da1392a8fc3e90dda13829b0c74926c154762d886f6aa371b2492747318a561cc2a8cc09106c94a962b592a4aa2f1b0c949525d8d9a4972a8ad4ef0ded2b763648adcaa271cdc2f9834e95d31be4412884a95bb2b7457495058c664b0a575c5c30c9e19ba56fc5090abd2b7656e85270e5d2b769ca8adf0c4254145759507258618dc5608ae70b620db456e825306e22b6416781fd0aee208441592750f4a1ef41a7826f05d60dd41539511864a0e8241fc1fd107e258c2bb48298ff220a2a86c245041954169ca85270a224b0c30d863715822b9ca828ad903fa543425984b50d3e1244a87d3ad0e1d54365739507076654342bd84b7105604643de82ef059a2b6aa83c6b129ca2b94a838ae70d721af45768ad90a4e5412a86c69f091e1c2ca85c411079d541ea838aed0c6e53949618ae4aa0f541c57155098b8a1c42a83c6b315d61aec56c833f1ff214fc570550586e21cbaa81c6410c4211d4332550184a60d3aa7fc253158153f61e6857ea9f7169c9aa52798c821b542d89278a9f31b243975279a4f21cda9fac6ad299e4fd41b353c1910622044b188250aee1be40f993c0a9ef1a8418554eba9d6220aa7ac823109151f6a3e8880a9e716c42bb94ef0df153c62d88574a9df208c43048518f4a2142a76c5a90ae953ae41c8666a9d3187c39154e78a663012a72c53315c5538e30f871ca9c3187ca1354df8a6632e2a6ec3cd097550d638c9434a4f34b4c3324835a4f23aba3e3c8d5042220d43e38322a8df1c0c37e86ae826f00ac012813728dd518e1f783eb254e518aa6dc15f0e0e1c04a6cc14129af044408786aea9ab023c07880b08fe31fc43af54d381f6048a227c5fd0c161122223c44f0c06111aa68c443087a18623c5c0ed0f1611eaa67c2dd04be0d9a3b3c7cd0ecd53362c58214a997057c11e83488f33162c10a83db0fe21e62a64c59308be0fb2a63c59509ae0fbaa62c0e5006a011c07d87450ec652faa61c6050c2e112aa60c02b004e0612a5fc18f024152f607e8189024152ee38484130bc6161ca5cc709295618c42f146cf8c7218d4a5144698d9e161a231c46308d152de03f851ca96b478422d905ca96701e428e40138262004c10943f1881a0fc2a58c6910d3e12daa57c5fd0c16112aa56c5a9076d52ae38485e4a95304349a154a78c3e5202a52c55323c91cce1fd87488d971b2c39954a38496104c38485e6a943147436186e90d5d126624c84a70d5d527e089809106b60612a4ed327107d526e08986aea93303ec090549783d60822a4ac2390431524e2be85e6a92313640a0548f8e120d22a46c0910165522e04e817e8eb3022405e80ab14ba1d6205fc089017d522604780f101a54c8e2ef92752645521e341868b290b1cdca41d257069d49b609d926ca9034b5c38e547f8342052ca3880ff0eb61dbc099531980864c6277dc03700763beaa3ec8250df151ee36892e3097151e629b853f1d1551de2f48736a8eb4aec2ba547381c2037c8b05471811a02f28edc0ed01c6410a40ec40307fa476a3a3c4031f3d17063a3881d0b8151be8bb84e4a8db1b7497b92e7108921962048864a8d720944405349a69239e2a34c62d0e45519e39f8722a8cb1d8c3b654638caa1862a30c09102fd517e07880b6a8bb1ee4176541b859a506aa2dc2312629516635987208eab1d543b25457883210daa28d31528a151563268cfca8a7355c75481fd18f9514640584f6a31b46341b0544f8c561c8aa26c10d027d512e166831e9ba337442368dc2a89307cc1d98586a88f1b443575445814e10daa21c6550dda0fa42ce54418826179aa1fc1fd0d7a15daa1ec6cb249d50ee36b8856a8731b2c1b8924ea86f07f41754d399a5e11b469c543585ae4634958543386b61aba373c2110dcd50c697d861891e31404361848d0dd63fe427286af068e23c2a17c507285150b620e93ed8caa4fb2978c6c125e134163268d04a8571ba43625413870e504aa14c6eb0d89509e35d871ea84b0ecc21b5423859a1aeca0d46c58d8a0cfc387542182ba04f2a0fd2e711a95076376859ea653) (ReplayFast.packedGroup 6 0xc8c3e0834ea7f31c649fc428b8c6a1074469828b2bdb03cc42e55eb882e10c296ad2d50cd157a635f9394a81f509c166940eabcf1a5c34f870e8f53138c37587a909c152ce06f9552854701f4a59429b8546183414d55e58c8a0a1aaf1c5630c7e20eaaf0c5c90e25577e97286c307521abc16e8030abbb21d44b1857aa9db1874a7655db858212f2aecc63504924c6422255d784ae214aaeac0b1088d52660a49498aba754cc09547fdab36114c3fe55d1a62a202c27c55cf8caa119aa4dc6310b01045608a949aab9b0224ae6525d8c724972ae6c0dd015556be1d295aeab9700ec1fe9314aa97552c05555c988160212ae3c08d2b0d4d5e9ab8834ab8b012c9b055c3884e11eaae0d3150f120762ad8c08b2b6156fe1718334a8f70094011801b005651eaadec57d0bc5523e0b3948eab77165c10e55b993ce077aadbc18d2b3956d620683eeab6711040595549aa92075aad8c0e9085e02aaacec08b01551ff63ff87fd0fba2974ace95af87ee0f529b2c14b03324d9409955ad8f9a1dcaad5c08901ba02f2ad4c5d10c6219c2ad3c78503c156960868140ab470704a2655a1848a4a62acfc1050ed1567600880aa8e67012c39943058036008c04240218032008404242f5860a0bd4357559b87ee114c23d47678ece04921d5c3ab079d566600680aaab2f04ac361810aab2b1bac37483eeab27012c1d287daab23069498854bd82a252f2ac7c11503095636180929cab1700dc0f087850f0e1d8c3a48009024156262be83ceaa8f115c0d480bc847308e4aa3558788aa02f2ab6c0372ad956161d2858b07ad560e0e293bea9f3149ca7c544d82c25132ac0caaf0a862acaabfc48d09d555f61fa83a507aa55ee1da87e10fd555e6359871e88bf18c4981429388ba117c30c428b85160a4c30c411f81fa0b9c08f427780fe02042cb85e484db09b42f68276a9271044a494a4183b2290427a536382424d8c27a4201844a078c10055778496090c2c05575891a140436184b8aae71fb498a800507a926060758980aae3026414580d4a8ff076495b81209e27132c78948238aee208c417535381be51fa791cf270aaa3c8a863c15726a53bae06f8eea9f1b052407d81309f1716a471f4f4b9f163e341fe8f9e9e833d048638f4aaadf05640a88f00aadb4c543b28120aad703c404780d09e3f3c7c0c58ed0aad314ac1e74f41846208ac7a04f8b880a10047c541ff83c607faab3c0e501da3b52a6dd4db16a51d2e181874aaacb3e7c2aa8fa69dcf01240228ee69ec3023c06a4f4f9e9e3d841138f589e9f08d41158f4eaac73c042aa8efeaac31dc4099555f9e6e0624791555581ca022caaa555d96be3ec293cc61d24f12d7e2b4856b16bd556e0999059a6ce13d25afcb5f20b255662d685b116ad015e0ae8056aaaf1d5c05d55558152552e3a881d8aa931e0c3b581308e9715a42b7874aa9b715a42b58b4f0b562d32a48d3571d4e16c475753578b5616b475447b7a4ea1eda79ac5731e694c460a58132a53703ac15c50598ad215ac5ae85ab16b1414606384669f530d542fc85229143227445080849133225c44c80849de33ea47d185551e7916fe01f85be96bf15a42b589e196b62d8c2d48b5e936321fc4c7d25506a1086e1bd821b24a126063a49552911f151c5e148018a9639123a5c24304110b4635e857305d5046e08d82d105d916fe083809125c9166e040807f0bc113de32086d50e6d12c629f85331bb107be6eb85371bc5048e206931080ab011c02a903680b71d2c27a40598bfa181415040559de23bbc025804920e2416409185970b3607bc02a870b0e1a1364a6d40559dde3bc40249059009641c4091859b03de535c02a876920e90156258857100aa012482c94cb20c63bbc778804b20e2048c2cd81ef29ae165c83c858900b6016437a85bf1002202c27b954b028112c602a804920b2532c8318eef1de2012c83881230b3607bca6b859720f20c4c82884b120ea1bd44c7954905ce04ac81444b1809241647778ef1009641c4091859b03de535c3b441ef809641c402490590246165c83c859b00aa3bc477786990d861b34a65831320c641442589075093212ac83789812051048e0249059009641c47788eef0246087401581ef111e289c94d8140911f012c838804920b2048c10e802b0ed241d4948905100aa1b0c36694cb20c612c483c840d0bc512c636686c32aae1bd4837898f09620b9c814476982c25242091c04920b24a44828804b20e2020c03f812320ea13641f7802d0281048e0249059047a418c11f907900fe015427686f50e26263c173902900af04140954055809241640259071025a3bc477786d10ed2015c26c8a2720ea0b2c0f782d700aa087411f823d20f2418c37a89b113c22a4c370837906464d5c97b4055809641c402b86d109b20154826405780924164025907100ae223c0af81612536418c83a85970dea41e202bc2e30012015c44781292a9640a440387630245223e44786d10092416402590711de23bbcaaa554b80ae016c0b0904d20ea154427d4769911e1b44171804920b2012c838800900ae3bc477786f12a9640a40918769101e13dc955955502be058438944f7809641c402b805b097e136427b9074aa9704140ae81410da2289c17b8ff8911f223c02590710816102404086d1097212342488140911f)))) (q (q (ReplayFast.packedGroup 6 0x16b42c657118ad617747d8537da6fa430ab87c1fd287e4de69bc82eeae1b0e1439b47b7859e094c0fe83550f6e0bba84fc1fd213d5c2e16786d5290b0dec326825729095c260b6837d13621cdab83c2ab0ccd5c1615594eaae07033c32c93070c2e0a8241fc6d50ac216c441f4821a4ea2082b80c87f24aa5402b7fc0cf03a15bf64f38134adf707cc13852db8c9a4b6ab7cc63124c951dea3b871cadef16ac42756f58b5650fab79cb2d28862d3ab78c64725e91c96129862d0e495bbe29f8bcca5934b2439056ed8b623a9a97fc5ad2d2e4bfc33356558c3a2102b28c2052ca25952b75c23b05915b96b728d2cadd3483c90986f523dd5b9e3638580adcb355c2378d34adc759b433a56e18c661caa17cc2f90d5d5b7e0c490bcadbb010401f8310aa4304b4a90563b82ba58eab6dc3e90dda1954aa056d98a9239bab6bc6510ce55b5606788d2ada7193439b488f90021524447480190022f32b68c6410c3e5882b67d2db10d9521e3e996ce8d1f521c347885726565b3e4409512a90f17dca4356cd8c825882728d6c50a96151472856cb83a2073404b80d4ad93351c2a18d34ad8f419c0d49174ad8b2f5c2a18bc2a613194c98456c38a863732b60c08901ba02b2145c28b26655afe2a18a16ad7b462486a818f20455aee83381bb220d5ae61ae8618ad6f170c339567f8c6a59fab5ac41d08915aceafb9684ad6318dc2c356af808601042c3543b8ac650ea3dec7bd10f1574620395d0ad5b18e422456ab8d82592ab54c4050e915a9e12d838d06c95a961c6964cad471a643508710ad43105c420569f80a2014c2d2479584261e543b856778c7e59dab4ed3b509c95a6e10888428b1f18fc2d686d70b1d552e23b80e50cd217c421a408b811603940c5954aad3318e493256978b5a1b5c37c569583260bbc3dc877aad07207c33355e38ac65a0a00bc797002d4dbe016802f26dd211eaf18846ad27031407b5691805e0f0cb25568f8a4617e41a9568d812206127d4c81124ea3ea2b45c7ff2b355a2632c8460ad0f21443345685822a0612a7ad4f50cc95a0e3718856ad034afc41c82850cce083ca0a567f883a112ab3ed4d5039d59ee053862f04e559e607a80b2a17f42fc805818f22e543b63178840a097412c0dd90eca23344640d890e6acef16b43334ec38b623b0ab3acbf5173e08445c05673907219a2a79c61d29e559c620c8522acdf1074983566d81ea02dab35c5fd0c161112b34c4110bcd599e3228666accb1ba42cf52e980524ba2b31c38d2c7d5986032880308f5207e40f8846a70f0a7414d8659270d597e08a817eacbb013c02681d0acb71034b295659a55e4d0c275565785ba58ac1b456558bca1602b29d53f0bca4992b28d64b010610441028580ac9f188c139564d819e073ab25c5872a7e0812983c659260d205e12d838d06d117ee20c85fb10824cac40b885aac93403489b9647812202d2b22c83b108d1f16108831d050a4afc3e254f78d2253dab21c15f027d59062d38666ac7f096c958563d818e118ab1dc105027d58e631286b90aed58deb1594ceac6b16c4a3ed47d09ed53ae320861d09ee16c4a755633849e430ab18c6270ac207f4127883b0f36494ab17c5ab11a94e4e9c99128ac5b1af42d89612ac57009c015817ea50b193412b837b10821f5440b928506ad2ba65748666ac5318a435e85b12c2653bca1f5519814e3fb2049c0b501265462b13c5b12c4d208e30e85a91046587ab13c3812c2651aea3584f6ac4b093c155925b2186588e3d28878ac434f7c39b561f8b522352b0dc38b073d54061679500ac270cac36d86f8899f1584267560d84925832ac5c1512b1552862b594a0a31b1c648c653a78d9a4e9aac9c61f2c3552ce0d394b2a8ff0544a3f47fd81d21ff2ab9c3f52b254d9602595728f330fec3cc52718dc249c2258c0ff26c907be25881eeaaab062caaa413780e604daa62c14b298950860829420a977092ca5d47c78dca1f1aa43c5ef290d21c60408870aa731904a9c43b5880e0ed2afdc1532bf5047e0a9811eab8f038cae3558781c6561aaa3c0e32a8d56162009584a97f0544a5f475981ba1d62a66c22b299952e620994b8a957092ca5553b18dae4ec2adec1612c2556ee12295bc84130914104547b824e51eaa49c2452925523e125948eab131044ac4441f847e56ea1dec41f077953c630e94f0a9931034a6454c78826531a575c63115d502fe06e80beaaaf0904103547381c651ca8edc0ef23b54e8636e93a0a69b1b049a6484f8dba213a426c1491099211636e88448f5b038415b95570f5955c6079957080ab011402a4f6181e23d82398c63b0e614f5620493d48d27180434952b988124ae2954c0412551587632c80cf054949c61bc9271258d491e2b1924725ed57ce16d95f2ac374f7ca9c536382aa4d8ab0cc5e90bda52120c1c2470305585e1208204ac2b09242f3561389b60502b08c40301de1ceab07c6cd0b09583699785e4ab7b1044ade560b8dda168ab04c6c10b01581e32886732c0b180c23342098afa0822b01c15b0e910ed60ad86f509f5002e01d87e30e92002c1da560181ea4c32affc0f3277d57f6306861708d51d463a892b2abf70b9c09255f98f661e22afbc09f013a1862afac6cd293557ce16c8030abe300bc103549583ce5252af7c651083a18d430c47c185a6) (ReplayFast.packedGroup 6 0x22dc592925f2e422d3292fc32d00b21cc4a7c8eaf164a1064197862106f213dc43f9255110620e43fb86410d920b4c31b853f166a57ac332866708de2cb492f8acca8931adcb09525f8c82094c155925f248e2b9455a81dd169d3abe1968379065e13dc43f925505a61a3e0b883508be315145f1432d86f20cbc27b888312c6016439885f11d5e1a3c93c94f108ea00ec4f8832c9d5f0164941468f8be20de419784f7110620e432080590e62388c31084750cca169c2d68e950a725d7a2f8c379065e13dc43f925526ee0164a7c8c6c865f0164a7c86c90e5a0cbc2f8853316a117c6197805929f21b2439687310a6638c42f88ea918fa189c35a82d30db60de429982530a865c24938853f0d1e397c27686471cfa120ca8f8eae8be3016439894f90d921cb471886370be231f2197c0590d921cb419792831d2d17c612993770c5e029c93887d50be21fdc3d084372892494a197c0590d921cb43988e27168e53e47478c730c4e094c9bb80a72e1249c43ea85f10fee153c21a432d86f213dc441896311021b6c16985610d6a53acb1a927929e2215c077832f065a11e41d387daaebf394ca2185371ce15c8635a963524f2547429f832f065a11cc23b805aaa3b1ad4a8e57098d6a1b6c1299377014e49c43ea87d30be21fdc3d08825086e494c2b986f69c1b11c423a8e0cadcf11d469354b9849652e27edc3b3097520de63b8837181d155e27e855698bf169c9814ae78d921cb2406c65915cd016602c8b59101a317c2998c7698bf01645ac86db05a652142a6880d04a649c4323864b0a6e14cc7ed90ab1cee33dc0ee8e9e983b341cb6d82d92a65016640686db16b2016416994851a02320412992710c8e192c7598e631d2642ac29f81dd1d01221e2a48e7680b330745ac86db05a65214406805918ee221c0b9816b02e22bb4ba58b76910f20345ac8c1d00b231dc36d82d3290a0de41a8932b0a7e221c27b873725ee18f4b848c5f091a13f4a8f8c8a80b330745ac880d04a649c432380592dce5c262a2853f17ea26c45ea56e784a649c43238b590db60b4ca42880d19ee5d8474f8be1058215249c68e770c064fb202cc25324e2191c320863d183a2d6436d82d3290a2034b73853f18be123427e951f1a0e3b04067838b05820164b904c5f99d6317c74356e784a649c431e8b590db60b4ca42880d19ee5d8462fc0cf07160b0402c8674983b1b6c5ac880d2dce0de462f864b0e6e21fc92a8c1cadcf0de416986db290e4cc45ac880d04a649c432086470c9633747358e591cce15144db8bc9091a13f437684e5025a0c7c192944585820e2c1d04c9b8b86117a60ed3772ebe2b5a5c5c4e50dda4ae25acc6db0d665bca4d8c48d13612b9e067829e95a718cc9c649b189fa547a406c371101a1adc4d8480d86e20de416986db290e20943dc868f09061b244d8832b2c260bb4175880d0df6169c08c81f309da12dc25c87290a560eccb738ae72ec62d645c5887f24aa5024569962d159e05c46374ad398e605c45694b8b86f213dc2998c7296b31b6c16983792c32094cb80937703fa49c43ea8b59171638e2573c2d306f25864a4294e704a64ddc0fe92710faa333c5738b8b8be21fdca2249b18db60b4ca4283792e1226c41298b8b24e2149c3208d570a6635324d8cc19158630740b889b109ed2e2e1bc825324e2190464d8d4d0a8a2e2c1c5921aae130b4ca4286332a0a5c2460c853318355c2612992710c8e192cb8485330a6e14ec64b8d4b1a6634ec0ee8b86ae1304bc64c536388ea49e2406c6db06f20b4c3479487104a4cc43dc94850656584c17682eb0df60c7c18e822b01f6052420384c303c613d49b1880d100a1e5c3b582150266191cb84576b82e259c2bb4d44318e15d9e1f484eaaecb19449874c158a723052bb1c63326a15d8663b8ea32eb7094cbad575f86f250249bb817118ed5d76a4783a096532ca429f854716552ca65998543165133763268cdcae8b0e2c0e656f385a60de4b0c871f2de65d12badc64124e119c6301860b0ce14fbe9f787d6aeb301ec03c8348aeaf18d409743e18dda0f842704cdd8c9633722d0c64f0b415d5656f855f0a0a4cbaba9c5cb0dda193c1f0859caea32d2c0cb816d030244dab0dc2c12c355d3e1bc84f710fe4954aebd37718ed377632695d68e9f0f4423145679bd214fc6ee42d58ace0b543a745598dee13b42ac574d8c2a0a82ba5c38b2c995d2637684e4a5ff18fc97f5747849e0aacb3d544b8656512ab27c257014e0aac1a787432c9d5d16b0c9620ade721b42f99275258d09c612782ab04e120de0b88836abd718842d385ad2de6499423783b32bd55d0e0b88bd6ae8315145c4573f974e15146f1573dac3258842f99384ae77194414556b78c9e5adab9cc7b905d55cde12392acae6b01e4164573387c60ec2a2ed45d10e55cc6a098cecae5f0e04b695701ae0213dab96c25324e15cae10887d326620c72b94c53f18c55c9e69e853f1a8d5c962d686db106220942c783150df10776067972483b701ec062825880c3076c03081dcae4721d44399327104a5c8ab92c3e908c55c8eb4b83150b1d393e41b8e4f11a95c869a8971f853608fc12c571d82be0502b5bc6312d6d5c6e3209592aa2b16c4a8a94f0a87b0dbc958860528795c6612990ed882e43b2b8bc23f043d5c56108858eae27)) (q (ReplayFast.packedGroup 6 0x2e8e5d1805917255c7e95485a52e3e167abdcc0591b115ede5d28059172907fe02481feaf6b153c37b44ef8db213babd9c64f2a8151d6312947527355ec61b5838907395ebe1b58366af5b40542b98ff2aaf347742b99196a7774eecabc57ab80b235d2bd4c65507d232740e0846aa8d71b54a3557a780b235fabd2c3d12f4716ac42256f78a6e37829d8c87510e64c9c41296f7062a4ec2bd0cd8100b2372aa35d46b2a395e7e29c8dcaaf3b35fcb378d72af37177c97e5799870258828e3c211238d5c36326970caf2f1944230579586f653aabc9cded1c0701646d04dd580b2329a6c3cdd500b2361a6d9ce0300b236cabc8c38507022aa2bc7c2c10ced5e3602c8b9eaf172eb4a098b80af1314cc5a457878dbe2cf2bc2c5431b3d5e0e2a18e90af0333fc97e8da8998732c41bc8cc29ad717e46b5577f8c2e1174152577d854e0a82bbdc7f70ef957e61bc95f8aef30e046cf55af86f236a29f2d5af27ca566abbbc5a917e55dd623b843901ce19a2bb9d2fd1b255dc637096f2ae3f103412285e6aa4f1954a9356078cda1862a17c53b17b14f7e1c08d68a1cb01646cc4ebf86d60d8a6ffc6d70c3e16b4a9547c38c3e1f0c2c74dfd97020aac5bb4dfb870635b26fccb191be301645834de78b5a16a475f4ddb8a221b0c3874dcf8ba219da6b5c267086d32fe16687b905dd30fe2308ba988160fba4eac10d030f025c0c341d383a62ea23c9c52524fd074e6f381d30a7e376a112c5a7287d074e0e985431bcd074e3c981d313aa08920e9cd6b0dc2373c32881d3187e21fc39b92fd06ea32fc06782c12e3e581a61fc7931bfe1cf49cd8df91b8237f43599259187d370636686eb0a0243923c9cde70f26348e293855c93ab37ec6ff861f13a92ea65d485451bcd27564ea83751bf637fc0e98dc11a461aec6f84dc193aa0dd46fd8dff03a637046f8d5931ad537066ff86b3285e37f24eacdff1be232fc4ea86b30d7637f4a178d2293af1cf439149d583a627544eb871d10da20446f385431b9e033c32c966f2e9607446e0816b02721064291868910760934150937b24db0f7c2314df19bfe37c46fe942f1a461aec38e886d0bbe49b26f8cdf124db4bf46b54df18d664f7a406c4a1089d07b6246850109c9074e0e986411bf5074e0e9864d197d074e0e994c103d91e4e2998df083db07b410e864b1b9e033c31e84670c2e0b0440641ed8c96373c31e81ec844b37c42998de683db0af406784672c0e185c11f880c83a7192c6e7863d13aa275c06782c107160a8414d81d303da097493695fc83ff08940ff40138ede1e4c009576f811202ea0a1c143027a1baca6b576d8d7e1caa21ac4190c5e029c21a83fd28ad5d9e16f8368a4fb029c317927caec302d4b23826106cd5d7e012975180f204aaba7c0a720094c7631a88170d564c7498453fb84b64feab1cd63925764e6ab9cc8130006016ab97c6350ce95cae20c8840ae434b3411c859eadeb18a4b7a57118ad25c42984c71926115a4631c9690acaf097cb2b413780d604dab78c6dd2de15c2631a96b4a87f18a4a1f54ab882652aaa1cc63328715a8694c8085009a118a9e0c6b52781503e35d940eabbf014caef563580f6179a9c0c629287e07f49c056138b864d52afcd383281157aeb6580f303a1575e169972b11f553fe0a0802501a9206e2fe924e902b095ca7f45f7902a206c42b932b0bee0d52aadc2410745552e153967aa8ef03acaa546cb8c761b2aa18c16b2e954f8631b96aea6b3170c2c147438e86494a990c0cf24ed1b2e1b886caa5ff1c8499088faa4bf190c23886649fc3535c09e4e9f8766169c9ce4cddaeaa19da47dc2d311f53276376976696b3337475b432d87520f3a02cc3790db60cb402c854d16b2497c97b8c9d0a663f8429b90ab1d3e077473b525f865a01645ac887f24aa14ccaeb50ed88e219a2760c4750c4219a2757c6410cc939ae07293169ccf192c8764d038a662d2a66ec5331d453276b97853319ed326e2998b46991f218442f873d0bbe51da645d5f903ad20de3669355079a169c9f084b2865f1944a18405980b20de419784f710fe4954196883726ee320241bc32f06f23072409c14f2ab50d5e0248047064501661bc832f183a323c197832d00b2497c56b405986f213dc43f9255065a01641699377106e13dc43f925502e20d5c2fc85ed10262204412888310724d64291853f090619fc635854509fa547c5bb8c8b07164bfa647c379065e3074197832d2e9d3076359971a865f2d641974aed8c565a82197c32d065e3adc1968ea316ca323c0b8825310a614fc323864b1d0e3b044d88e6a865f0cb4733832f16aa0cb464081711bba340412988530a7e1514323864b1d022fac75981dd1cc50cbe733832d00b22bb4733832d06f21b6c1978eaf19352bb656b81711bba303cb0d854516ed0cbe1968059065e586c757837925ee150c29f854517aa2f244d88bf4865f57ac129805906f22bb46818171065e14fc4298f85193a33ac60e8cdcabd71b6c16994849ccf57ac1968c76993718c439b92f70c96326c1608e66abd73abc19680590db65cbc67b961b17c20d2cba84e67ad6e4e347334c9b99ba326c683525f86f213dc757c87f24aa4dda197c6b505a60cac0fe95012e721f4a196c32d0a663abc1968379065e13dc440882500b253e439886db1172) (q (ReplayFast.packedGroup 6 0x5242972c10525c95e6e2ff86950e5559660269658af07318c0538e14a70b15bc2b6803d27094bbe11d828f25dd5e063c287632bf50a461489582adbb07049df56cf811e4c92645c0eb19160ad2b43c5ab0b521cd2ae4c04d00a20a929f7c69d0ad215ac34a93ef0e194cdeae480510c0e18441c693372b931aacae45659807e15bc2b68097020e00c20c3c359030d595611f821c8e8f1d1c20384051f391d1e3a38fa69eaf3e7c2c58f56abaf575c7d855dd8c4a1ae4aee939aac0b15ac2b7954eabaf3d6c2c58f98ab93568440b55af9f623e3c2b98f4c9e633cc479d55a182f205ec972554b8f4a09d2410d43f10425402aa2c0f5004202c27bec4131e8f092473f4f459e8e3b342178f449ef3181c2ff86749da33b447bc842f1ef94eee9dd86f8aa271a7434a870e9e6b14941e74f319e6a3cc2a61cf4d1eea0b9c78254838ad215ac03e807b0bc151763318f64a86b15a42b79556a7e30034a5f53ef8e1e104c7ae53af882617829c1c48d09fa1b249d7532d8da25b74a1a52f581ca05440c781d6a5db45647f3826922c94b9e8c48553247149868c4923d0aaa48e2923d1e5235609a480d52458bfa58128dbcedd1e0a063c79e4ec5807e00f402090a51fea063c8ac4ebfa8ba1c7a75ec5010e153ae631586b30b5a548c9af4eb58bb2176c0424ea1a0e6116c9174dff8d6637fa748c65100a6013420e84649d0b406c8a2818d21a539a68db918a9c83102c23047bda8221ef41774e33808256821f5c40b0ed2136401683ea9c03380429b853f1d1d380673e85331ce537d6027805309d5288e5118a21006136c635096589b53014cae44d5d81ea530a6acc5330a762f7a684c2d71d7d323605393ef24c12fde0e194a88e6b1cd4750468f859e1a3a39ac5330e692fa61b894f896c74ae427147358e6a2fdc2a28ea08d0b1924342473583221cd45b14a9d84a60dec54dc64d10f529ce32382530c5e491a39acc8d1d4229cc7008171153a3b1431685431cd217a4720966f1a120dec99686b9260a3af22f4cbe90e822a6cbb587350bd12a767508171252639040538a9d1aba0dc4b244a9da52639041298ea102e20b3c1aa87d50f42149c92993c503fa3af254dc2532ed618bc34485fa94e729cc1c6825b1d422a7454d8d5926164eacaa1817902f6150c0188e6908461e9c32c80cf2c3a11ac15d83e5248535665a98ec51d4229cc6ac8da90a8639a26d4cd5d16c6323492d88750f420e343d3966f019e0a9c1cb966d1c820744053805704da40141738fcc9ab3504c5394b5386da53e2539ca731d8a0db41c4839d073e50f45a94c7f8c5a58825a9c2472eb20b22539cea114e61ae435d85431d7a357473482d7153a2a6c1c4836b27d63afcaa1861704c24fdc0bc853f00623a141f183c5076129ce6848db125fa21fc39e9259191929be129954a8dcb03449df94168be7188432282ab2d0e59ea290d2f725ce213a0c8c1911d2110d637295d6832314846fa8da91d723ad463f825316a605c41b88d59059e0d543ea87a10be61fe43bf8a7314de4a4c719967b014e494c21a8545032606440fb811d13013ad66d48eb90d921cc43968e331d6a19043108b530a4237d42f987412ed61a2463f82530bf5109621280cb08d5432e2b096549f0f158431292ed27353ac643687229b5331fc6d48b529d574e0c1aa4da99b5214846fa81710c5a094c9228439a65621e43914433887217ac2194e7f8ad615a42f14999af3621b243dc87b13321a04a4149998e6e19ec43d488586f254e22f9c5211bea56bc4cc8eb5110a17cc9684cff8dc2544a4cccc7f0fae3a444cc8eb90a4237d45a98be98c5a094c3eb887702e21c7c3408354933314846fa94391ab20b3c5a98c7f02e22662538c3c50d9a0814b25960f0c0618c42f2840d07611a161bb88fb0422432c142452194e25efc5f48521261633fc6d48eb10422533c1108685237d29d6122820694e35efc5388eab17d21484a67868518fe0d8c1b286a105ae1834aa28d5903fa4682538cbe90a424c2c53a8a712f7e0d8c16b94cf06c60d9434c86a105be181430682612c9655041d480308a430dac6ac836d1d7231fc92d886d0bbe14841c397808a430dac6ac836d1d7231fc92d886d0bbe5e041b58d5906da3ae463f925b10e61aec5f4868504b60da46d482cb22763e1c37088570a423a42730d3f124b52fa6748868518fe15145f48b531cc24a4c7199647014e0db41c490069cc315145f4853f1cfe150c730868525ea486c1ac9210a5eb3ae4342852d083a1234bd48eb10c8e1b74b67946918fd1d3e1c4962b04151a163428d5928265f12342c68517d20e0c6d446858d0a36a41ba838119fe096cbc18e612c3a1e9c11d924303ba39fc29f8e908d0b3a446d497c31d7231fc92d8875264e0dd4be38685090a39fc1c08cff04b6150c73081dd019e5874758820f0c8e1d3c97a57c7af863ae43708c7f24b621b4408862d281e17d4291816b0702205c67f57c3af865f1667f83811b515f0e1ba836d2a8631fc53a8a712c7e4eac9858da90d320b7c1c18be902f62d4c01887311c66024c05397c30c6e0f14b2557c39ab231fc755820b1fdb07f47f657c18c56509abdfc38917d215147485385812200c22f9c6e11b5117a6346867f0be617a49c257bd839a025c0e857bb8da2010401f830eaa6b1b4416b96dd2a69) (ReplayFast.packedGroup 6 0x5baa196c4090659200e0bc82df102d1ffe0cc814b2a911e564f381d68937126c25586ae8eab1d543afd53b162e14fc58c475596361d1e2998b188e67116c22b921e8de71344abe44fb800a0ecc35486950971132e79e8481aace037c77796cf090113261d283d489631e54098448181d63d92030d4bd0ec61e1403040059f1e00142508fac876b29743b193f101550a4607294bd0eaa3b32092c1250ec6569a002cf3d1f1e15a42b68fad000a10441e784ad084e1104148824909020ed442c8f01031e3b5a240cf8f1f5a001420885691de215b4ab48f350b4e1202148cf8f000a10442b4856b05223de49d94481969a51d45aa42919f1e00142088290876b3b540c78efe85231a7434a97c2816715a42b78f4f2aae3d02002c00504460ed42b4856f040e02ca09fc0f3052102ceb028f4080cb062c25840059f1e3eb425680051e023cf4ab783b500ca2a4c7c78fad1f3a03b43a38ef71e4e02cca018ed68167001479e87472ade3c047ce80ed076a019454980370e8a1d8c7d38f950e661e1c778818f298a52fc0ec8f1101f2065c9da40659de23cf47c78fad000a3e7407683b5064a1d1c2b4856b0ada4ae42048451079e12b42928427088255bc780847b1dae3b1c0c787ff11721d22002cef1076a3e3c7d6874715122a4c4668f3d02b20c940028427095a01940598ec700b604fc2628efc827f2a4c0ac83251d8e4d0402d813f031e1314769413f8de22d7a059cfad1f1e1d1c1da8a890ada15a40028427095a019424083cf010201f454988cd1e7a056419286070c1e500ca2f80b308ca009404384c9006e3bdc3a4805b1e423b8c3ad84bf0996561c7848197027d13260ac85691dfa3bcc77084552fa61d6c3af8a990e92200c27a84fb0072286c23f84c90de653ca240ca931e7a056477c8eff006e016a032cf3d1dd6517cab340059f1e3eb479e8ecf1f5a3e3c3a388cd151200140328481095a3bf2240c4ad08a63bfa032cfad1f1e1d1c1da88cd15122a4c79e8159006e01943a488030f0e3b6476e844100b64d0477c86f1090219742d68e3e9db33cf40c781e09d9b062cace4ec7806e00e401a8ecd1d8d2a4eb028f54800b3cf40ac856915263b6477c847b0ffe2a6427d8f990fba1ccc00283d70b56297c29289f69df313147c94ef783123d6276ccf8f1e7a3b3e06d8eeb2ace023cad94a9382b213d440287e9152603b40758eeb1f263d7c1ed92ef1ead2a4e27a880b2faa4d947c94a899f1e3eb479e85690ad615b495c840910ca11441e784bf095a109c22085251de2559c0ac84f52faa203c76a8eff006a063c45c8064919b3cf40ac8f8f0ad215ac2b68f9f2aca03b446692b90812219422883cf097e109cbea48cd9e7a05647c78fad2aca233476c8f491f3e03b43a38f97009600d43a4878703b2065c3a28763076a12b402d8f03097e3c4ca5f815f01f204fa466cf9700963cf47c78fad1f3e03b4ab281590e8e12b4781803715110ed67c78fad0e8e3cf42b4856d2f9e3d0c46683b51f4e3e7c76c956501da12b42208f03079e00dc2048f9700962a2602d87451e261d8c9c294bd1e550ed67c78fad1e86233479e97cf0e8e15a42b684ad076a3dbc7b68ecf1df215540768441006e0f3c2048f6b0096016c3a284cb0ec63c34a5e93851e390ed67c78fad095a2a4c7a188cd0d3a1a543888f3d2f9e1d1c5448fad1f1e12b479e8ef71f3a3c0476b80ed28060ed43a28f230ec652f277bcfad1f1e12b479e86f51dee1554ab18ed50882500ca2f955f1e463bac7acc0fd2ad93bde7d68f8f095a3cf41da819101da3bac292945f1da92a4e34e86950e22181c2b485ff0ad600dc77b8f01286a1bd433997d695133e3c7d68f43119a1a7434a87110c0e15a42ff856b008a3d6437a8a89152619bcb434f599dae5f2477643b59f5a3cf47c7874500ca1d8c40783b51e023b5ca5e94031e4d3d0e2b4856f04463d6411b8231040e3d0a7acc2230ad615bc7b88229043a3d62466cef11e7a03947c78fad0e8e23347a484ad2b163c0a7a4cf3d1f1e063c2568f02919b3eb479e8f8f119a3d240c784ad1df13d267c78fad119a3bc479e80e5006a1a7434a87112f9e1d1ca6d95c51ed523367788f3d0d3a1a5438897cf1f1e3eb43a388cd1e9212b47804f499e7a039401a8f8f0ad215b437a81912f8a12b49a0804b1df923367788f3d01ca00d434e86950e225f3c7c78fad0e8e063ca6d8f490dea23349b04f499e923e52a6dc5690ada10241e7852529b53d2611b8f3d031e039401a85690ade012c3a28763024a57ec171820b1e915f5e547968715093b36766874b1d9d4b9602792e4ae1f1af4b8757d5880611ec99e84f490b315a42b58e7f0bc21bc432e8858afa7066cae357d182b2052c7884f55809601247aa57cf82b2055c7b74eeb81da3baa77bc03700723bda789cfa71e263e5a71fc5690ad638f471f85b11c6d5f365828059162d5f2e07f8812af931104a2f52ad84964ab279ac5690ada104479a5491a9220642be2c4091e692d7ebe28b5e8b2318a42c857c788a214e472856038c0e183c233545d87f2580a7d8cfb128ba3e8abe2c6070bfe19babe1c70f2f7f181c2b485ff0ad617747a38674a8eb1ae4a3a4f0faf7e13142638f0eaf7f3e542688f10a80715a42b680910882500cad95385809e04349c255ddabba297aa48c5690ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x239c4c880ad14b6231c51f848512e21b540398075136a3b641a49449059a21847b9885492f725c405688ed10be1acc4bd945912e223b436a803f008621cc41286f70df213b419284b90d5a5eec771497b8d66231c36a803f0086150c9af853f10e621b4505882510221bdc27684b9090659c4a1888e292e302b446388ed0082010c2d3960f12265e3c7a149138b4e14fc51985b12f1e28da47bca5b0a7e28fa463c03f0086123427e84b890cf246443382c1015a3c8c03a80770a86244c29f89150cee26c42f14867815a0104021807500ee219cb0785e51232150c29f891313622452433c91900ea01dc2f3892b124214fc48a803f008602b442f88ed107e219c276848d09721b442d886270daa01cc03a834912662414480963906563d0485b48678b62190431386b50daa00f4a8e95150a7e219c43088390e7a19949af842f147e13f480e483f91da02b403a807711c2541429385e7107e24ac47b8920907f02b403a807711c254142f388ed10be18bc021803f0a4e1b2425d8483270654144708be916a6231c5248a5312ee271c35a82cf107d231e46388f70a7e28ca47bc5b12481231e5418989118e07f40538f1c91db217c056803f008623b42938a57154610642a1862b144a14fc51d848d09fa26c425c8a910d221ac42b1864725f213849af837507a221d499388412de209342a2820f2c3a23da476c0ad143628ec29f8a5690bf02b401e804311da217c50248ed815a0104021807500ee23b44b889f92c1e3c8c2f289ef0a7e150c4f589b113d125c601e804310bd247671f8a3291db02b401e8043056a217e292844685a32a2454942b584ce13f476342678d6a00fc02184b50a4e27bc503853f0c4a1c744f5854310ea12344f49327097226c434889fd2f4a1382056c267015a4cea133c2b504ce15c442f88ed0b4e0b44bb18f4285a3099c15a88ed0b56169c42f82d1123a02b4296491d80e600fc0218077096a1474a218a4e911b0cac16682ea85a3099c15a88ed111a0b4415a888d0a72265ca09805913790b46039804100ea24741688933145207f423683491db24672168d40b10ea21cc4b187b90a72244c92689971dc20b34168491d8a7225c2476c85f056a099c48c899d00b2271ca098977287e53bca2448e7936a0164a0989e4911b291442fca1300e601dc13382b50a66223428e848d09da189c35a86d511da1bdc433886110be258c993873d0bbe15dc9af8a790d92239c533856b0dda268c02c891d139a07f49fc897a91cf4bdc422884f0a8a0dd41e8820f1df2239a476c5a70b56510c533488d8d6a150c50b888d26be14fc4368a2f0bbe1234a8f8a6725ee4ec44d1488d807e010c29f8a79145e1b247fb478f8da21b244c8472d85a24932133c8ed015a00f402080430e5a06445438a050d9a161c791861b0e6a099c497472d91da02b401e80330082010c36a872d111a29844fa88e10d9a161c7918a790c0629b4359891d0c82529c92c82a705620acc4399247104a11bc23986f70df2285c0ad805b0a924c1c473472d8daa23b4056803d0082010c39688e10d9a161c791861b0f1e281c4878a010d66496432094a710e60a9c41297b5248d1e3e01e804100861e3c2778a9f04cf190423a901b2356489c7d08665085a099cb2244ef8daa00fc02186b3281621cc41286f709de13b425c848d143b14cc516478f926624aca05864108ea548a396c8ed015a01d403b89f914461e3c2f18921007a006c00c8a1d15161b243968a49117e0db405389d3030a3c0250ec6d500e6006c359940b10e6209437b84ef0a7213b45198a1d091a1bb41f481dd279d288e4fc807500ee179c79a8a8291db02b40398041008601d42d3960f13f22984543878f150611d44d4805913a6504c4bf8349065647e23c7c0430082583c5308a87058214e450e853b135223b402c87a713a502b605682b50b4e010492e8f4f0f1e3d4c020925d1e851e3e2d3801b0032007400f878f0b62150c5118f538c6a4d427a7c2b50b4e010492e803d00865c247a1853f1e9228cc54194430b5a29fa7a4c5a70b6216ac51b944310693d0e52985b1149102b63d780ac8f6328942a18a568f5f00f4021970914251e3e2a18a1c815b02b415ac1910a66295a056c04100ea01dc92e85e7015a29b42998a52815b01048d8803f21ae00f4812929326e2190436a842704f21acc30f8f4129c6529c439826901ce08b415a88250f621ebc37c878f14ba4a7c0564f418d660b9c9dd4f3588ea48ea791c04100861b34790c6310b0d3c7601e80411fe511661b884589e2715847a94f1183fa5462786c1b120553c26348869f09751ede0b887b69e0711d48f24f0182e23f7277fcfc52126062c8434efd82ae42ca77cc0cf2bfa587277bc9d311c22792779c9a911c226d2775c6250c5a2482771c99d12ee0cac52b4ee1932e289419589709db326d44c8832b15453b5e519853f14913b1e4f5853f13dd20ee2b0883b0f36430a509cec7148a14e45094ed592e2150c4bb4ed39452150c52d4ecf92f614cc4bb4ec78a665afa71fc54714392d7e9be943e952728b42a38a12951314fc5444583819e007c020804307de4c1c9b986032d5e160c36085e49513150c5054a1b807e010c27e84b491c7151446648e18d8e4f8246fc5070d7e5a7438748dd91ba150c47148cd91c214fc46f485981e6) (ReplayFast.packedGroup 6 0x20e44b1801f0c3e190405686d10d8624dc4bf898d0b6253c427b86670cca10a413e90ca80cf153426780670d9a13bc439882510ea20e400f861f0c82197405680331296295c44583d31e861b5425f86670cca1bdc37c82ad055e11cc0ad805a89df133c03386cd09de21b42ef8873104a007c05692fd12aa58b44af44ef8a7e150c03386cd0d2e1a442678875264e266c27e8997136213841e889af13525e8c4d5406790da177c05688c700cd0f4e43685df015a0f4a267c86d0bbe02b401f80432aea019e03383d3929628b4193d2fd107d019e43685df015a14fc4a292fd1335007e033832713121aec00f935f10da177c056895b25fa26b2193c0670da20f4c463832687a7019c1e987350da2007c020804314da13bc2d3960f0a722a0c29b8f4914410f4e033803f008655d4193ca370a7e294a033cf2300ce02b401f8043064e24dc47e895524b621d44b1943f0b4e252c2a1853f12822514aba944312be5bd44ac4327864e24849cd886d0bbe4bf4482432780ce0c9c476925b10da177c97e89a8864f093c326801f00e601c403a807727363e1c43a8963064e029c216924d11410c9e9cd886d0bbe4bf443a87a1003e093c315827503fa259a033c0ad1e46238c1e9801f1e46238c315864d00ce24844e9824f064d019e79188e300ce1ae4392939b10da177c97e8992803f007c267890f007a010c42f4067815a238c03388931dd623f43e7859184ae2a6a033c03f00820c240338904899f007c4954067867e22b200fc0ad0082007c033895b1402497454186b90e4a238c4ed40679e4602b4471806707a7255449d8939056b1ae4bb840679e4618b401e80430c9a093c0339709056a0c9e1bd887a856b26f42a189c680cf27e42c889ba803f18b405682b50dc2007c4ad89890702193435d9620803f01d4056801d04321c6c039803f007a006c00f8041008601dc3d791290afe019c31a893f12de27e44fe9575070207f4108814113d60fbc7f490f1213a133c8c7832707a653148a747af815a010402188f30f5e244c92d82cd065621cc43687b9104a177c175944925fa07f42d3960f12a91ebe01e8043140a5c243d842b591ce26b479187af11ee281415a89f88f5f1ebc99d491392de3b3c47bc525222d23ce35986bb131923b6791897e91cf26b438d80670c6a265246dc63111b5238e01f80410da20dac93348db8082010c9ac48ad8da200fc020892f00b2224c933890a91270dac48548678c820e0cac94861ae5a259a42fd70926891e3e49988e112411d7e02080430c72161a38ac6410ccd17be319976c88b3496c95d924c85a300fc0208458815b02b40398071007e010c03a80770f1e55d442f82d111c228cc29f8a4a8b07083c894443980862a2c2bf8a9e85a3010c056803f2aea23dc16880ad008600fcaba89150a7e2462168c78f0c5a224c433887f05a210e49bb42d185a217bc3708043015a00fcaba875f24b60b3435d887310ae120c38a886085a3010c056803f2aea3b5c37087370706010c056803f2aea010403a80772c1e15fc2e288f30b060b423afc0ad00861d7c2bf89db28262622433c0ad0086495439e937724b6219c2bf875e91271e3c44986410c5a02b4361807300e20104021807500ee5cb43af960f24ba17142c385a7251e17f430288ad0cca199c153829d070e26ec4b58475266a0cfc4e686a11bb522b64eb8848912718b43708043015a00fcaba804105c6496c35d88752de65c6c41c8375115a224cb078ed6912719042d38667054e224a456c0ad003a010c302825b2d56274a449c0ad003a010c44996ab1dad224e056801d00ea17f4301829d043a107c2e2846112391e3e3c788931159233637485c90e15224e056803f008655d44498527273623da459c18b03123f32433c9db153e504c92d89888f1f22b43c78325015a00fc02187150d3e376a3c7c561015a00fc02195750f1e18a442f88ad11261c54292852709061ab4370886d015a3b1c43388b30a7e296ca07933512ed22ce93a8811145a1064291937702d6205c4e04867919a238c2a48a2c90c3218443348ad90c202b4021803f2aea219e50e8a2e90c314dc29f8a4490bf02b4021803f2aea217a3c7c0ad008600fcaba878f10bf266c41fc53f13391e3e43685df10e64cc405686e10f1e0de444282d325ee0c74107892b2252249a3c7c90b0dc202b4021803f2aea21cc2b09413122a240416686bd10ae121448c475f92fe504c4e945e9ae123b4a2dcc18502e2449a2dbc03d0082010c8cd900304d24742056c86710c202b43c786cd107e2a2c0fe86d110be233c0538073007a010403a83491db23faa056c8610d9a1b44433883f10be02b401e80410b6e0dcc2dc875f13a63c444b545b990c21b44433885f00e601c403a80770b7225dc2f488a08b7323b402c801b0b6e00640c2886710c21b4441f837310be18bc358871f10da49d4366803d008254041be85b9115a292478888b2915b150c2f488ac8b735d2c46d45b791ce096c47688610d9a1b44358869910be219c31780ad0a9a0e1c1b4871f10ea21dc4b187a10efe05ac019801b0032222c4bb8a4902fe22cca1f81fd032e029c73085b70b72064c13681511301239e056953b10c21ac4476885f26be21d44b1853f0d9a1b4443389731466244ca1f4861907e23b44bd88e713221adc41f897b11da)) (q (ReplayFast.packedGroup 6 0x1c9604b81848d0b2e5c1bc8ba68bd3070c9db45b98072516a2dbc47508de37322c8c6bf0b4e16a438586e903a5160eb36902289df0064042818304921c32267c6310ba25822216c155098e06ec27a936710990f4e00c804f26d90b4626c8769005a0fba0f5c18d023d02b618b8f8c80ef1b441ca8309061a09040f5820680eb172c3374073acda0e7a038c03b085e0ff43ed40678f420aba021c617089101061559632807f54040fe927510c500f60c781891fa500ce12b8684803f1af4a1b401d8e6641b4229906a803707f43a195008033007c21683d30c9a0064497801b06da133a00dc6bf007a010c927900d241218ec487842f241900661e9803305a2006400e842d00ce093c31481fd003500764c482ab120100661e98033085a0b4400f806700e202b403a82c911c21c5c00c801d0082010c03b803f131a240435f957923d6475c2f0836d0f5e098c4b7863b272a4a94509403f80e200cc0568075059210b401f804100e6465c85782e723a6475c1c8836d0f9e4762039c3d3006610b40338071015a01d416480412581019e03880ad00ea0b24470803f007a2a0c49082ab215e3ffc45f818f22c9007e168842d11c200cc1e980ad00e601c403a86f1003e0d2416484ef06da019c541892112fe0aac19591ce80cf00cc1e986b500ce160c15596271201160e03a80730de20d240208989125607f4195919880cf01c401980ad00ea0b241e992fd1102209403986f106920e0436a94eb131224ac1958590803f160c216801f00ea00cc03b88e10de2179c1b6806700e202b416485b71de616c48ea45b7806626b2033c033135a019c1e945838daa0b441e985b70b060aac48587b1120116de36a803307a6276c3d889888b070b4401983d3003e02b403880750592160c3c797951215160e03a803300ee10b447086f10bce0f4c00f85831dee25fc1bd97008b0701042d894eb232a0dec0fe896a85a310b401983d30c9a007c01f804106e2238c184832505a21b5427789ad1de6241435a861d0b620aac57444ef80660f4c00f838100b2276c48597051ded0b4621688e305a20f4c326892f135e5cb44ef442d89de10b401980ad00e2010403a82c9232d13be00f8033153e13bc1e9442d803e00cc54f83d3085a13be1558932885b0f4c326801f085a264447189b513ca10e612b9270885b007c49984ef003e00cc54f83d30c9a02b4038803d008601d4127862303fa0b2454591dd1ffe3d8c36084390ebe2124503842d107913be00f8033153e0f4c326803f0082010c55186d50b0642bc2778933049e16dc4c886b705ce07f45748a8b0b4e583a2dbc5b707a5160e0388033015a01d416444ef803e00cc54f8623126510e602080432d5e161430d9640850b0b9c800426b8da2499a019c01f09de00cc2dc899104d607f47918a8a84d700cc00f88cf09de00f402080431fea029c2f48a06806700cc27783d3003e00fc01e943904d609a48068fcd06da0a140fe82e71dee40141bd839120250a161e9864d10c225aa135c4ef006650e41e9824f007a01047fa826b00363b1444e401b8082468c1b688e107a6193400d88bf114e0a141bd82cf26461ec435f86d310c5006e1b6803d00823fd401f90a5003600640c68185224d0a161e988a72e16232a019c3d309de093c32e801f0e4a0a1401984391516236c2c18a968f630b3ca424583803e2a8c36a89910c9a26d476c8381059a1f12019c01f050a1c944c8889107a613bc127803f007a00cc02081fd21861e7c3f3924d287e10042c19197214a3fd41cb8393233e469c762915902a608dc1c28e6a8b0701048d1428595ce0f4c32684ef049e1c94470801f06da1ec44bf8ef706f6540416787d5290a4afc36a86dd050a2a1c2c18a7e8f630f4c32684ef049e1c941b6803d0082010c314883f0f621ebc0fe883b1fea10b48d447af87a6093c326889d12d61ebcb3d483f89de0f4c326824f0e4a18cc01e80432e123b54314803d008620ec20a84488f630f4c127864d12de26ec86187af86f64c8c3cd4725a87216e61e984ef049e16de326801f11c626d493889e48b231ad402085b7232615cc37c44ef803e13bc573893289df007c49984ef0c660f4c326890106da242c1bd8257059e4944a4287d50daa1b7495f892f2726249a277c3d30c9a0dbc267c90b04ae49c448243d3803e02b44b083d328720f4c056801f12c2256c32088fd09de0dbc26744ef815a0f4c47e895b0c821b4401f804124ce133e49c972d12750f4e0568937003e2584470895507a607f447e43d3815a007c4b088fd015a00f402083d30e6224fca8c889687a702b44a5807300e2006c00c804100ea01dc1b6893b0b722262193d6232e8d09f61bd859080cf0aac482401f803e21b42ef8067015a0c9c13e894e864f0c9c056853312950c9e00f886d0bbe4bf4299899c855f21d4391427da5fa268a133c4752471019e0338267118e09f413388c700ce1494763426780ce1b0c36682af0a4a128c502826713f10abe0338a1b04fb00f402184471d8d019e033801fa9d2007a033c01f10da177c03386b10cf61aec46392d1055e0dec19389c111c625ca033c86d0bbe21d441c801f0c3e1904020804300ce583c36685a7118e199c15782ab064e2452033c06710da177c13e88c7055e4bf4193899a855f02b44a2853f129509f643685df10ea) (q (ReplayFast.packedGroup 6 0xd401d85ea8feb174498147f3812205f23dbc1710c765a523d2c035007627fc528862f28ad15e630e857886df0dbc3bec5110abd15ee2e8845e86df15ec1368a850efa0dba358c63126064e342e98adf129d0dbe51c836f15424e64501862b0d621fdc43a944e8efb14fc52a46b194aa00d401d94568af709b41b7857b10a21ac451e86cb8a0e157a358c53f14b115ee136836f154218944ab87e710e620ac3d2892d06de2a8401a803924b6262c13a8253049e2774a09895c86df00d401c803b0af64cfc542836f140614a436592df13160db4496924d13ba18a441582532a950dbe2bd8a55267e2a143138b5317d223241b7892c8af715ec358933f148d1ac62bd86b10ac6149ca8292c316a64f1430d89d1123e2a0445e82530c7e17ea358d5e9267e27da2bdd5e90af6189c314890c8af700d401d87b70af6245ca2b87f50fce54145f486b08af71edc01b94f906e20db43f9836f12ea2714a8282cf0efa29421b7c039007649f43f3836f0af618ec4b447f38ae254143bc47b7abd222a44f6890d29f200dc1b8836d12da1edc4dc47bb807200dc47f891f12121af4167937906dd1df62d489188ef300dc46288a5113622f42d482cf12311ac61b789870af300e401d85a90af109b61368a4c8bd711d4219426d84da23021b7c03900761af42bd426d806a00dc1b785ed0bd609b40e9817103261de44089275250d09b61b7892504da2a54314934714f918ee340867f006a00dc0b881931f521de21b7c77d0cfe09b454a8035007618ec4fd8419086e1fcc3fd88110f4a148cbb5816b03a60dbc4c186bd14fa18dc961853314c90dbe1368a9500720dbc16b892506ce0934929463b8d6209b454a863b0e6214ac3dd8a7d0d7a0dc44c147bb806a00ec01b83cd24ba405486483072c96009c015975101611df61368a95006a00e401d80370f76064c3be89630fee15eca2b8a7d13f61cc429583cd24ba4054864913d060e4a8403c930c8f7705ac0b7817111de074c1368a95006a00e401b836d07120d8c68483650596260c492824d05de1eec13a48518c4a4e6c95d895684db29341368543143d09b601a803b04da27ec3158995149909b6492862d10a22a3401a803900765d9499985a7054e09b43cf87a10fce21d42bc871f14fa1acca7e8a8e92af00e401d86b90af5214642889fb13362932428c65d10a2265c0e94851934621d4a71841d0c3e00ec00286b914fa18e448a892512ae267442882709347107401d80051072268c35c8a7d0c72267448a895693471e844b1841d0c3e00ec00280390af629f431c891512ae2494138c035007209c24cec6450c3e4d542d397071249266e30f8035007626524cbca8d0c3e00d401c892504a6019e0338274932b106439192e1086d006600c92e49327006499b4991803256824c6c0191d69262600c8da892ff006466e4679803219e24bdc019263925de00c96a0865f0064197497380325d524b8c0192be5060e00c818292df0064b06496b8032577a4b3c01927ed258600c93f492bf00648c6495b803245da4acc01926f5255600c8a0e929f0064997494b80324bea4a2c01925d5250600c92e2927f0064951493b80324a62018c0190061021600c808492731c640c041ff87ea07fa49bccc307020dec6b649338d523f6c00242c38c4a1ad49cd93b125f10af63288425260e033c30b82a1054a4dcc15e82c307be4a3c09c81d090ab158435e82cd10a906e694481b9034e43ba098c14d026124be3109476885b100c21646e786fe1b9a1dac0e507691ffe07f87fe8f6f1af43db401b84a6006a495c04b28b9249e16b932c92431ab46d841ff807207fa48ec5ed1ad52466314970e922b1c649fd491384a62d7a42cc2bf2d251f0e32c977e886b1acc3e1437786ee10d2264c3f509910b4620582d0851f0a3c42c490f89265cca485c0dd2edd241636893fe92031b449fc430b8da20c2a188c6d106210c36368830c918f123446348fd8da24f0247bc6ed2a4d23ce35e938091db1ad4a8a48e78daa51f23ccc03b2ae501c611587988023551c2a98a7b112d002e1198980800f10bc00587530156001c008807091c706ec0a480fb09a21fb4ab0442d8a9e10b21cdc241073506fe4719179037e4132471c1ab035241a2470c99926bd236e107838c919f066c81a483b891a140441d48cb9fca4604217917a918f014c02785010dd6139a45fc15902ae1bea3b0d765083a19442b6856b000a56d41d9846529aa5c22145c0192eca4ccc1248651083a234c230828b01e6103494c86950d521a7473f850d11b21392187c6d1061d05d604680df033e1d843b187570eee1e14a3881750a62225a456c5cd2711085600c9280802f012400b8214914f066409948a182a6063cbc092b2913b401481286f5203d1fb63ae87ed017a00441ea489987fa00ec07681570e89225e0d481d8912700d406e873a91230394076901a91171ca4890482d821a070c4164863891a1bac7d548618e320b5ca9944eb80fa01ec2f2438d819e19641c693c2884b006432c86ed07d216949908425042e4bec8bb813b09d5217e36a86dd1d3920fe2a3854b179520ee36184b68f9f039476647c584520c6419b95ad02691ebe248817e8f1f1bac3618ebc8567188c12782ab04dd029605282b304d91d7e166832b003d1d0e860818f20191cce014802d0309) (ReplayFast.packedGroup 6 0xdd431985eb11520dec1bc837d03b622dc3c79351194a14bc65448b786f20dec12985d1025e32b46558ca115b6158c32386290bf5076e2f5899f194e076c5ca48a986ea54b41b685eb115227246b2838307022e940ed8cb8915354b41b685eb03a6191c94994390c6622a46868b011abe10643eb88b18ba235a4b18812f193d22a6a96836d287218cc1c087d70a7e17442d3812f196e1e9465e8ff9059a0c9447947d7aa5a0db4a82878f03dd076e3299763058217640ed821507411d86a96836d0ec230e41bc8c268ec354143b083790a6630a23b0d5052a5a0db42998c3a8cff1bb42b5944705b25502145c28b0ec25cea15ec67f187a0af41c488a916e519fe61587d700b2321c452867e91571aecbb848a98a8a31ba3a0c36d073919fe5678c6f0cfe322215ec2bd0e821df463c42bd8fae31bc6438c2b00b230f45a98c89057a313c292853f0aae319215ec6b31856248c315854326be317429f88e110e6319460489b119064be42a2972516e60af464248a58a4e49fa3ebcc790e8314cc637467f82e219fc6048ddd185519fe0b8854516e6150c62e88a50fae1d04b378c2b189e18acbb5867f2bf1229661583792811228e12b837b06a5226e2d4943e912b081c19d955a91130db457346f985be05e41b145cf871250f22bbc6b50fce20942bb86f903e60c9418543bf86561b6c37d42a5aa82167c19694a3097108761b686bf249e18141b082df0d5a0d94aa185fd043a05ec2e7829d054a0134018839d0d1a4eb41df85150971173e1b686bf249e18141b086a100a2173c44492428b9f0db42e7868d073d087635f924f0c0a17f4413817f012e0a8415282bb0d1a173c10e482b8dd2258c95f943f282a20ac444c23d047e1c32415c20f0432210c1ba954290530cb425c45f3849e17ca40cd68729ea53b240bc36d0fff11d490647fbace6220a3fcc24504960c3a3fac5a7041e213a3e4c5370a7e3a4a3dec50109fa06423ddc6470c8234123dbc30100ad1e961bc838119251e8e64b83811a2504c618b81df13ce04c23cfc0e92b6d12c62b486c10d5d004e35f9268801f0dac493400d844e004c3ad80bb001a003c258478183460c5c09a477b8dc21bac2808ff9091a0c9418f812d09c91de612d838705411dde3748325068e0d1418e820f0b4a167c152829d01e624ea184d2830d7e1c5c19f86c521ea125c25283090d5d1a3615f863b842a0e722e7c6e90b9e1f62184c30905b229d22f5d52d0c6617aa2fcc68d06a117ae37485c927160e5c87a457991a655acb3f443782e24b221b7c6510c6619ba1a6c0c703a10cde2a891e685e3498cad542e98d9212e213ac62f0f421fdc053927a83270aacb334177825600ac102406792820ec202fc3190ffd017631c87190c320984b488030800700d401c803b006e428c7df844121410006136836f05d2019c1b5800114ee14cc52c4001807200dc42880010c5a23fc35d8903059a1ef2000c34b007200ec01b834d086e09d40008979123622dc4f986bb24fa32fc4d04001807200dc2bc86bb00021c7c43987b911460b3417740018d76000c000805d00be00d401c8037284e21cc43b87b90efe0bbc178819503260b3419b81d502ed15e64c385d10c624d444b2893513321c8a13ac4370bf218ec13a87a30efe15e42f5463ba9fa29aa2fcd4fd118909d613a878110f2509c2f5d4fd130d09d601a8039006e06540c981d502d615e447f888911ae261c13a897b049e24d22bcc037006a064c0ca81d50696000c000805d00be00e435d942710e61ee417782f1059a0cdc0bbc7c90eee14cc0bb4437806a00e401b891f117a25f452f925b0d7621d443988770f421ee43bf827505de06540c9824f05960b340ea816b12a6205c5cc434d806a00e401b865d0bd61c8c43a88770f421dfc21b8579069a247c45e897d056606540c986bb0f7a254c0ea816b0596205c47545798e4621dc3bf88750f4200d401c8037121a25b4454827505661aec3de8193049a15e449e434d8bd618e4a7d834c8bd700d401c803712f2246c45b86bb24b621d443988770f421ee43bf827505660bbc0c9824d129a15e6165816b070e0da21a6c63f0076001401c872310ea21dc3d088390efe497c332834d112a22ac159841d122a2b8a1a6c035006e154c0ca406784da0ba403389e31262191cb9689b280cf019c44a8909069a191c9388902869b00d401b85ed0e4621b443b85df0efe4bdc1a6819280cf019c12989cb0a662712033c62d006a00e40334437806a00e401d862b0e4621d43fb87a1086e17e413a891b0bd624a2174c035007200dc1b8836d2a2e0ba42f7976d278a186c3dd87790af2094c13a879f0f461f9c3bf87f9032605c43bd863b13d91dee01d8979249a297a31dc5eb0f4915e64dc89cb13b215e44e842e98d7e1c5c01d8005007200dc394863b138a26e445289691212272c93e87b90a5e26fc375848d1ff21abc19282cb05d118ee01a803b006e1dec31d897512da23fc0b8862f03265deca2b477b806a00e401d88b11152225420c862f04a609d440c84368c770b3c01a8039006e18ec3db89168c7700d401c803b006e18ec3bd927d032605c44f6463b84a60b3c01c803b006e1f9c3dc924d05de0ba431d8325148627b45238ff924a628ac3d187f90a6a17ac50887f50f4915e62bc88290bd509c631182708bd7)))) (q (q (ReplayFast.packedGroup 6 0x258c44d85eb06da4a0c6bc969b240e0e1c66745eb851222049988dbd1abe14dc3bd8db885530a24215834f0dd60aa46de85371b710aa637586a105122204998888312c60db400993e9250617ac44d82a91af117ae70c853f1c490d3e440933103b6370c71e836d1afa0d3c35086eb00264fa470d8bbb0dce334a1a7d283069e38e2215c28911024cc4441896303b61afc374849d0856370c71c836d287e493c6be85a70bfa43d42cf8325041e0c7224ec6e90ad61c5c9e285c527b612749ce442b8c461ba414488830d7e10ac6df836d0c82493c90385fd070e333c155824f2d0110ae3748289069f177c35f8628863b1b8418e43298b522082154ce17176e1b9c667428985520a240ed834f059e540493a842b1c62188c19492f71c5d0ca617186bf0dd219549d483291c5910ae0ed85eb085518a631493a886531ba419445eb8c825cb4324434f869e17ac37086498a6635d22f5c34f03b64b44215c5331c4d0d3e14482e31b7a0db49418e2d03fa38842a28bb500260e2416e820b23410aa61548e0b0a863882154c289055214e40ed8e0f0c825cb46b843298b8a5c82154c5391b6e0db429d920707122eba144cc4d0a66312a0edc6bf2a5a18cca1c81db0c920a24194842b2a0a0aa42f5872d189a14e429b8c47069e31222f5cd2d0a7214dc6938d29069f1f5c93742a98c921f441a7950508560a240ed94390bd61afc347870f0dd60aa46aa8d3f0a5e352a347c7d1069e0a24324952d287218cc2f5881504a6345c3eb93771a6e1a3c3ea48158fa20a2432481db0553191c97b82530c4e1584a1c888310fe5cac92a82a88fa30d3ca82952d287218cc60d87d10fae30523e8c34f287210aca828c1b0d7e1c3c3758537182d0d3e0ed8649051210ac39695050c6617ac3e888151ff20c942e0812f069d20563e8950526b51f46319952d0fa21f5e1cb938c8fa3076c324828908561cb4a828ff90fa21f4eb948c6c8fa310ac0ed864905121cb43e0c5370a663182396c2cf104254042d387d50fa61c4c4b187b9064a1cb2347c5611ccd10aea9694390d1e10aca828ff926b51d86447853b0a7214dc5df468fa91e0e5c33b442ba87218cca9686510856523c99c4285831e0a147f745efa2ce455c173909488570dbc14494390c6654b419486512dc617bc252864903b617ac0978675054e0e4c8bc85712a1a169c34790c5085646948f8900f05ce063c56c8afb00662bba215c5712a1a469c8fa901305ce063c2158ac314e62bea347c7d115e2208456345c18a66150c62d43579ca25f1c299853b17810d3e6388c0506ee309a182c021060a0612191c1cb2e8a0352154c2532a024b1c6894289aa5a18cca1c85ef0fae17449ce834f0c920a240ed82a90bd61bc40009351064654146e0935c869f174432895a9072e128438943298a5617ba191c5d1273a0ecc26781f30bde0c8c68995010faa09d42958d748647094c2e8939d0766133c0f9865d0de20b4c1a787d5264e09d41918c971a961d84019432386464a4c6654323a52627c41948e24851319240ed943906460d5c60c8c27051249421abc6490646095c15487d70ba2076c0b88353051214fc3c78c2486471f5c15486330ba24d4432481db28722ff45ff8c050d1e0a2632487d70ba218cc9a8828904ae0c8a144c6330fae17449a8828906475414a738c068513076c3e993310c920b4c37083570faa1f5c378952d0bd6000432e828906460e5c6e743238ba217ac87a86eb18ce14fc63842898c9a1b8499392bf04220ddc01988d50f820a24b788237029a03841fd82b885531f5c2e8863326a219240ed85eb102a0aa45628ac115a21b8447d864d04220ddc01987d50f820c9415392bf264e43d4ad482892de21bac328845b09a2315a154c6330fae17449a88649102a076ca1c82a9069e54041698aee85531f5c2e8863326a219240ed86f12a5a17ac00094390cba1f543e99327266222c45778ad915f6227c16986e104220ddc01988d52de20c8c9d082a907f605342e048b18c921f5c31985d126a21f4c3dc84cf03e60b3c45b88b111862c142a3845f1605230e2e886bf26d6230658488bd8a662c1a45bd50715ba0bac57283250a6e43d43758ae09163076c3e993310de219742f5952d000219243eb85d10faa4c9c37082cf06ae0ca44618dcf058e0b141cb90f50e261bac4aa8b390a6e2d3a194c21106ee00cc46a96f127420ca415483fb0b811f5e15e864903b617bc2f587d7116222dc2958e22916f17ac0ed8649057a1f5c4588253287218cc74a8d490ac6191ca8087d50f425c64b3d8e53054e4e32458c8b12a0a14cc75348b18bde158c32385330bf614aca828e2c8bf7094c31785fa8faf094ca1c8b5715f2158c32392932a022d0c59387d50c5e5caa3b0c2a71b9d192632485d10fad19263eb8633025e1d84a96836d2872192460882cd183d19263b085a72a5a0db42f581d30ac650e445882cd1926348432488d5049e4a4c314882f107a347420c8d1a916354b41b685eb03a650e43198d0d1602327c94986491aca357c20c88b08ec3169ca96836d0bd6074c0ed94390d7e22dc45e87610e1e0c9446088c5265234344798d68918b324c4798cbc9183307c9948c008ec31baca96836d0ec122f6319812e916f54b41b685010ec354140f741db83b61d82454c37b06f22ffa0edd2932a0a) (ReplayFast.packedGroup 6 0x16a425281d30f4a1ba4954859e8cc314cc58d403f8bc2060c03986bf249e186c94192c503b60b3c12995010faa1e84a7c87d10ac2006c410803f21865cac37486610c8e2d723e8c7d1014e05c4b2447d18a662d322e0c53f0a664a0c35f81db29f2170463188630a020e9c7fc45e18612178460c83090a6614fc60d86cb182d17860ed83090bc235340c194f90ffe351a2f0c18300260c2494181db29f21f443ec86410a66354c57b85e11a3d1f666928afd02e244da3e8d4f900260c2435f924f0c0a0d941c485332e811e960fe909f224a06248aa474f841a54341a2871283070c2403986bf258a060c4758d2a83070c2403986bf258a53e414485331a59004ea7c818306121afc3978013094a4a0c96287a483071afc92785fd102e004c39792c52c8e0c2403986030bfe4a0c38b88ef29f21f443a78501092e4d7439687d91116119c41487af03060e72445c389038a1ccc2359595022a222c35748ef8d7e4b1403988eba9f20a223a7cc6d1d162d0400d81fd014e378ca8c874f200d222e1c4888a902f004c29b853300e61afc962854d05124a0c0ed8501269238045998c610036205c0f748d7859e00fa464c1150d5e222e9eb8184907f169c3c7482988ce1a36079839e874f1bac1f483df2771004e18483a7253a004c34647af838a0e7a009c6bf249e180c2fe9283258a1184233832d012e12e435687af0026563a3ecc6030bfa0134029846a8f4b1e8caba832d10c51e8eb9385330a6e34ea396c7d70e5a5b645eb472d8a8a5bba346d4f90d1a1afc962924f25060c241d3929d00e618149ad86eb0e16169c46481c30e825b2439683610d5a20a4957472d8e5a17042a18e5b10423732396cc6d1d161cb46f147418ef645e2346c6bf249e0e9c1a385ff0e2e050c464468599fa11bc66c43a783b61afc38786e90e261a1418492830b364a84af383a68d0b076c94187130d7e1c3c3748f5d0745197e32f883f1c8615245e0465f8a7e15142a18bbe8be711d42368b2e86130cfc35f872f249e17fc18486a1061a129438986e9250653dc53a8ff9005e56d45f486030bfa227a1cdcb51164a11bc59640738d7e493c2ff872f073601cc19f94f7061117862b085fa8aeb0e0457142a986fa1a12152cb1906f22c1a039d4f90552484c1ba86bf258a01cc806839b23460a94941872f03b648342f0920909421c2c2ba86e928a620542d4865f057a5cb46d145e1885e15cc1bc8d788aeb1afc927888b0e5d0aa6152834b11ae1afc92785fd06ea4a0c0ed824905521784374969f0d1a0e74a5191210bd50aa620884130b4e0a941a588d7054e0dd435f92c500e64484906900d241210bc2ba42a591ae0dd435f924f0c0a4a0c0ed82a50d1e0aa41b086a10d5a0b7c3468741275a1f64a5183a7882212e215fc537186d0aa690688d7054a0afc35f924f05520d1c15d92c50bfa180c0ed88c3074e262423043a783b61afc927837511ae0a9c15482a5057e1a3c10a83a707364b14039861b25061cbc38586d30dd2074c32385f30f460f443d285a92d0616323d2cb1d188234947888dc28f471afc9e3924e8be7222c6f743a78d7e493c30185fd081a1182154c37507390a961ba839b25061e9415283450e810a960ed86bf258a4a0c1ba807307361e9415482a5074e0e046d18dad161635e423a85f2874f2b8c66780a720190aa60ed86bf258a0aa41d3838118161ffc60343a798521ffc61742a591ae076c16480790d7e493c302837506ca4a84aa18219073a0d8435686a111c20e6c2fe9283258a0e9c3d182a527661e3c29f8d3d1a52205c6a047a58f4a19241d393df19791e963d28d0c91c301f404182c891af0dd41cf48c9a6b6231637581ec918716dc6e88df28b6f16dc6de84711b6d22de89591450cc645321cdc375250622dc1068345073522de1ba88b1867e0e7244fc46126b5223e1bc8d82902b0de46d247d78a7614dc2998bca8fa3180c2fe850b1c824d6a3bdc5530aa248da373c553221d1a3e30285fd2b9119266008381183d18a601d8039006a3fc22f5c5eb19760e046b345eb86f60de46544575a5061afc96282a91a5a36f44898e2c843b087414483790c9235da10ec289043a0e042ba8d5f25060b8c14482a906ea550c6bc820b074d087610e8ccb0a6633322bac36d1abd087610e836d085736f42998dba843b0b8c14482a906ea1afc92792830bfa18141a7821d1b7e0e9e0fe91a2869f08e410682bb05390aa61ba82a9186a30841c0821d18050aa61bc8c2085130a2443f9255055254041678351158e05c462542a98512220c15482cb059a30846af896303b61afc1b693e9249e4a0c6be8ca10bfa35e4415889b1af50aa61448883264e22040ed82a9189a314c61a836d2506308415e86e10d7a3c4c1a786a10dd24fa4628961f18050d3e2418c210dc21afc1b6924f0c3617fc2fe928303b6314c15e864111024cc44418839264e258c38b86af069e0c9418f831d041e0e9c2cf8c510b52587c90e838718050e9e15e890d18a624442d394a30aea199c33283a7044e03bc23c842b029e1f6a215d21707120d7c5b59147033246121a7c741071214ec5b542a985520a24215834f11024cc444192bf12c617ac0e98d7b06da1b8494192071c6e0e1c1c4943f19a22ee42d382ab049e43d4af29295064a068418f45eb851210ac1a78883257e)) (q (ReplayFast.packedGroup 6 0x2ed24fcc56d26dd27de0d7911a93d3011c4f449f58bca177412296b093e703b4202936093e3116c8fb49bf81d626fa3a9c753137d27be0cf90da938b05444e249ed82965bf40eb49eb81fa51fa4d7c22d0466454a3a9c0ef135d02fe84b84a5230102a604480350e9202fc3a982ab0151224e2b786ae817f224c3ab80be93d30124022902e93cf014411d808493cb06e483491790342442a4f1c8d71df90bd636885fd0c120bd42c349bd937a06424efc0892a8d27760a981510292439a4edcf671eca1aba4ecc0ed23c91afe02686be93af275c91d83fb245d275e20283f72465274682e87591ffd27364e680e501da3ff24e6cfdf01d245824dcc94b24ed03764dc904301ba3f7a4e3c9c713a227324e9c47508e22eba4e8c0e901c63ed24e6cfe301ba411a4e3c0e501da037c7dc49c582ae052c83f49c1809a03c404249bfa8e6476c82d49bd8b5a5bb2092c151024926ee1208247061d26e607280df1f6d26d6209851c9367187c35994808ecf1804309844a853f08cc0a987670671026e12e809b053d1a1632e8cc70d0a33324d7c0e1208d26b60298409010926ae0d090de9353135ca2349a382a2075a4cfc0452061267607080e71f69266e0af95a48507435c4c9911481770a0c05d48998ec622624cbc6c124c926560d289938a3a12fc42694652931262e20584d9130f058428e47db80761f6a4c1c5330a7225f6bd08e5692f71a9434d8413081a13824bcc37906f6329a4bacfa50aa63cfa4b6c5ff0c1e112222ac4552b8e1fc426440ab81d21cec3a487570ea656ac23680aa8b17070ca1042fd8da20bf4357426d8b1609b24b4d1bd044e474a05dc1d714f602ea4b2c16113110cd611b96a8815b052418b80ad2b5a0cd24aed41700611b1e36386372cb64e724abc73508ea11c4708431d8656084418e4953aa860e24b1b44258f4e4fa4212838d0576490a140cfd71dfd0036140800c929b25340da8f0c929b40e40dd90d88f8b05343e243779cba373466c83771b05238e1fb845311c524f691c9023085e48aa49ad05d08aa4782498c45708a641c2496cfbd08aa4062494d02908aa4342493c22f0466465a003c3fd000d24962998b3292475e240c8491f878200c248dc8ef03a5246617b839c854b14fc15249178bba103495c9652878b0f142c241c982820722488c993122910c631088390fee10c474f8664921b094c43d4909a4ea177c169837919fd0be636882f891ff18b454e48efa83e4bf23f1c48d09fe12e23eec10728c10f5e1d287dd0fc652b41eb48eb83d2081246fc4032f95235e0aa815902b64242150c097013a0a82463c57d2be25622454c053081a4ab2452c1591481222e0869642905703ecac8482980fe5cd2411c5431b911ffe56487c38a7e2b2a0c1c51b03051b9e29f8d9c84b3196412c45c1804e1702324c8a90c91004e4528012843b04b44198199034240fa0edc6e721dd004e10e80130e5900fe3e087d28027208c01f81db019e196410e801308c64c1c30b84230f860a84955839721ea1c4c28a9594807f1ffc01f41db843a4d6a01fc01306da17ac0ed801306da08743e9929306e200fc40b88210f4638040f783292c9d208e949821d00260dc41b681db06ea0e2c01f87ff0f4638040f78329102e2084b2787d290432cd429f8b40902f338429f8cec8fff0874009836d03b61f0429985371c0207bcbad8d888fb3033c9ad47d1abce12e23d2c6e10dba1b7c6c74329859e0ca201fc01306e20db40ed803e8e5f0e440e641838716060a35fc0f301091af685c909b211a3f3485690810316017a330d7bd030905ce0b98ab52e862e9a0b9c173163605bc6f1417382da05cc5a04289a2d647ec2aa91f8807f0a24609803f1a35127661484118a66309a10ec01306e20db435f87170dd608742138661118e12343c78ff9068a0d1c1c881ed2aea104498c86bd093a12c41e288c502760b84013818510c6073c06383ec83db1bac02b81ec8d7b0ecca85800526dd16461be816d03aa323210ec5912526229410e46618dd6076c35f8717118e1e3c7fc93bd068e0854a41814303d9178607983a088cb107432a84648b830094170459180260dc41b685912526346a2c8c01306e2076c9498c13007f00fc6974329859a359a184c051047e021212cc0cf04b1060e4ac83a080e714cc565403f8c825cb4687400b82ae002a009d28303b6060c01f94f900263a2c3ff8e96802717042f0803f0306004c18480730d7e493c30292830e5e076c194801b0cc216446f44661a99e0d9c10586a105be1e942f8c4a52a1d0ca62e085e103fa1af401f801300e61afc927861b0bfa076c5a3832916324c2c5718b0710464bf45a2882b11050ca619488d70dd22d122e0c03f03b631cc94182bd030601cc35f924f0c3653e463684750a6e14e46308c59184e1b84968888310723abc2d385a92ed100fe00986bf249e181401f836506ce0e2435086ad05be170429985450a7e2dc446f8b6c8b8300fc2a285330b821afc927860500260d941c4930b030610642f094f916fa2ad432696308b8300fc00986bf249e18141b382df0d5a1a841b283892506151429f85c111be2f3a2e0c5330be100fe2e0803f0bc2004c184928303b653e433085331bdd198633085910a6637ca2c8c1fd25061644909950d2345164635f924f0bfa4a0c39785a70b22) (q (ReplayFast.packedGroup 6 0x305406e84a90a064a8418386290956041c02a8451032e07441ac8185010e3ebc7d69113231241dc8fe91e92456126c0a580bd0466135c3ad874907ea48c2178c1ff182a114417841ff982a037460881d1020e0d640c280270e66140c95082fb060e0b8c25484ff07163ebc889918923d2408c91591af2ba6052c13483ed044248c40ff91cc85e3065c25f902321aa41dc88982f1109930560e183a093a352d44e8490b83ae322c3c182330eae401448590629827476487e831723a53046b5e8bc49817300c38b83711191302626d81d098071c64a194bfd8e322ff2600c9a303ae055c85a4bfd86b626443574bef8a7214cc66b475d8eba21325f6c84d0ed61e0c4d1475d8eda1dc452e875d179f5b04155890a978b2f1429c8533165502ee04480ba978b2cb42a18b40801b459482680e100192a0e9168a8323b90c5618b831521f12eee361870c977322dca5e8a5895df460c8698aef228928ce20e966b08c11e2e519878a976f43548c48a4d143a452a5d7d1e51737114c8f04b218d9a537251fc107095228fc0c2849b013e180422649af935e4544117915e840f02c403d820693bb51e49a448cb888e232c8c389dd16412e6696892d30e292e4602b81cc970715b42b5860f0c0e30fa5b9ce210a7e38525b5c5fd0c0a0a725afcc4b0556332a090c15102412986aa681ca948356f40e54925904214dc49244459482126c30086130889288632e839b12ae28842d88a6096bb1b7c3d84b398c3a188c15e4365a7e60d92597d017235244fc134955495432a8489181b121dd2c9e8c490230316452a590cf8b1c751bce91c9113246248ac22986f2963b041c0c24b0b8826594c2ee4afd867e0e8a57dc41310d52b760d481a5206d295e5788adc9263293452b8931155d2be6251968495e324c47504a9b8322398c6ff8e5c94f72a6c53d4aef81d62872572c5250ab92a860cf8aa095c30dcc1d141bba1de06ec8264add97922f1c6ff8bc495b7039c07491e48e871d0c8ba4ad981de25b452c89eb116d2a5654a896c94fb4e444598a7d21192b46916842f20492b3e7e8818f21012b1e117822923212b0e0098372933b071406c40dd933a0372560c40107f64882551c15102ae42e2550c1a521c528ae515818b03123f0a54fc0130a592a761238a2e9537443c8e5831923f12a5e25186ae952b29940c78a58950f063c7ff400da2ca413454390ef001a4572549c17b05ba00c2548d60107412a3e4f2846e951b02441ad817c9517460c544d01b031e434a51dd189204648e451d90d4950f45ac877831922b92a1655e8aa900b22aaa541c663244d292ebc091ae946f062489b403d807a423a4b4c96d116e292c0c48a36924f249c4b4499d81d6267235ec6bd14fe4e3a540c0f7042929fe35e818914fb063c7ee4291a04a435c8c582912299203640694ae937f445487e8663221d1d4e4df875294f747948e591f9221e41cc070814d001929e618d831923e929ce88590fb062a440a4d5c33f061506b60d68a73033626aa539d03d033240ca52bd18314ae4512133caad04ce2ad2536d60f060e09040bb4a6194da45220d7ca61224643bc0d7917894db062c8104a678956126a532cfff204a198c80d4a6194c244ec0d190e294c306749e84a5f80de01ac28e4a5994b242ba52dc51d02ce0e8252cd0d70cc6434a52bca1d21a5293e91c91e90cc649024a6c94d149e41040d090e294ab55e48f54a53873648e2528c0fd05223c0ca3f4a4f8336066481b44ef81e613ba02fc05f230506b68759047035a447a51bd0af0cc6435a02fd10f228a472c02f91f8919f460c8698189228920ce5009164843b28dc10e88cf106526164c29188949b43548c481892295292e45b896d0312434a500d0af031244aa4b6d29722c9126624c84a3092e12844b686ae893324cc24c417fac56209c0bf894b1401292620e9396948f053451e40438c0a010a522c2d72ec1290e8b9900b031644d2516c181050100f6516803d03163f0205fc0bf14863f240c59088948706240c78fd8817f447c7f1818d017d29062ff860f088928fe2ff860f0899247e4a2891f00cd2576aa186f912b9282e4b8830c93a7550c018446f93a6282c2378bc2947b0c640064a3b831e0e6a4cfc047133d28e616c830e946f08748704a3387ee10148ef4985930a422c0c58fca945f059c1a44a2d807a420a515cfd5031e4212514c083296d287e6ff8be48937126c17d8a1e944b092435f4a23955a11d455a4a219c1a396c706846f1c59278685d8189226127762d885ad1c6d271632e89e08be727144ee439b8cba0e6c2f9847116412786aac89e0893312642234a1f82ca4e9206bd5a503a1034e0f4820a813715ac03d823f01a6035c32b809a92af255c0c8406780ce00c250ec9a314374adca5e4a1782c25692509cde71d863aea508c04b0092011482a4a0f88264c4a502c037007600d47e34893840a525c44940ef940a03ba4cfc04b133d27764ee907b029a4242505c9d31769281e32e96e508e25b9a502c0eb139903be4e680ef01ce3f8a501c037007200d47df43b5876a1e12500c09708cd27ee4fd8bef0b5a2fb2489cb8317362e445b48b990b52244a499c695126527fe4ff91f122120c648e249ff93fe43fc18a90f693ff0c5c18d91b893fb0c5c18d91ba93f716c4bbb49f993f20fb223cc47908e6) (ReplayFast.packedGroup 6 0x40147fd8a3d1f7916e62f981970742071406e85b903ad24860c79004914f42e43e290ac8fe32a1c857479f8aa607623cad04d2306448c22ad17d08aa45fa3aec5f3032e12fc1cd45b98f061e143b58a5d09565734453903689573f344268fd0873703bc07f839b03ae1e0c3c2876b14ba12ac84088a71f9912ae42690e30f3e3f421ebc94b2d1103fe077910f230603fc8a242e781220b9a1cdd09b1fce448c25590ee85cf24e4b2f422ba2ca426c7f390ef0eba41320bad4d712421aba054c501017608ac25184a1094a0b9c2dc84db131604ec24680a928be118c0ba8c032d1905d652c896d02a222dc4b48bb901fa05d41cd9072815325b40cb84bf01de0f5c0e08af101510f5e0778a9514ca29644b68151006e22dc56c8a510aa60f5a173c0bb094a1234251822b0b72136c173945f0f2a24e4499479594b225b40a888b718a225a45dc80fd02ea288c83942e7817616e426d82e68b7302ec252822b0fe225b4b23879487af16e491d422b8a0202ec25f822b094a262c498819707ae25b2498c0bb0a0208ac4c584a509b6135425f896d09461cbc62883d685cf29942528a5909aa128c39788b7031a324a115c9bf008e140405d84bf0fe224c40cb84ff0a06129452c8149109a264c3b8876b0176110454184a514b200dc24684bf12da0f5c4b4822b09ae024407580bd05ce08d47d949318176110428084ed097e25b40d28931032214ac5f58c87143d24c64b681a50296011c2a994d523ca48ec9138753046a100401d93150ee221342528a588fe314043f842e785ce1cea3f8c0bb137e13fc28184a514b225b454a8994817b128c6018af881531fc40548fff23c2477405e905c8fe34094919922d017a41e2054ca05158208d405488e502a23f348669029017b132404487f10179239602a874925161cec3ad87e9017a132483740a980aa434480c878b20e2054405447fda02e063c866478ba1a2063c80c45b993ae16e21ebc9d714b2054401b84270f16110454187fd23ca2ebc8f591e101da154c1eb968a8ffb109c07587fd247648cc2a9845327c91ff621382350cc655cc917478b93ae29640a8803714ca03bc54a87fd0b7247945d785530f151ff691d92330aa61ff22dcc2350cc63004917422ba3ca47ac07684050e7616e41158237232e46d48e982ff0471229e3c187850ed62974acc81328f2b25a452c879501d627623cac9bf097e31445f642e7ab96100491d40ff829603fc3ca813280cb0194426847505cd12ae426934b2b6d129e07f88a6893723946374445a6d2118a10dcdf71ab6086c75940bb9f5a293c05d865d193e02ec2808a4f0a06129c32e849b13163214524844529121d4c5468930893712fc05d8501149e129c32e8add088a517c6334445895612a4222869b0dda126c31c85dc95bb2a845268ca0852f55aca44829725e521f6239931683772b740dd44a78176140c6558c89094e21f46414cab8176293c32e8c5d193f12349fe8c9f07421bb4a554ca1a5ce2ad264fd3fd0e5e0e8436694a29927313c0ff4c8d9f5e299a645cf2f036e3e22644d4212d79321ea218356990b517c231887d24725084526839a99072a341334c798d665882524ca4918a51d9e0869460894f058426d84470ece129c7f04c6f91d25702633c94d2312444c91c914b20ee11bc228935298a7510462985dc98cb4d4c83c4c5d964e2a840ff4c53847e4bca628c96d033e22da627c53b0a8a2d0224dc4a909361bb45854c4b957a2afc6ff8ab8912f037c44b400781d2001a008c0ed002101de1c98076952705e454949e382a2278a032c0e500c9311e04f81849883194482840018de200023c0c14b0f01064e3118192914f052c45349d58382275261fc14929a50f1636683c4918f0914463490f8ca24dfa211c423121d29c60a79738891f123c5384c3d8c425dd261cc6bb1d7d30de31f8eb892d71c644b54c2b955e14e455a4c1f9e7e067c7974a8da312067c8a5419ba0ee46240cd914a94a70d641d04a3b834a06a481a49338d5e0454546472f980606020ffcab30a662ad205dc1ff01760c0402b958d0e5d1bce5938a528c5345fcabe917c817719740ff84ff091a02ec0268167149e528c1258b21138202140638a3a876b5af44e290252316435c1da92f4817707fc05d8391039e3024499848d03fe1974a4f8a4f29461b347d786ae817707fcb5e8197072202ea17dc1d12cba043401840bb81ba486c81190d5231247a483b8151017507fe31484a905f607fc60f84d709b6305ca2f84270de5307e3148c1b89563ebc7d6849a98331c5cbcd849a982f136c0e54bb7a52602da314c1ff032e46243148bb698234a4ca2f4c0180964c5a525cc0121aa292c8fe49a9a1a647e48d59781134518a607580ed23c50bee17d84ab095224f47d78fad0936135c26d86f287570fa4b1e42fb83fe03bc0cb8bb685e31b249e2872b09760eac2fe832d08c10a0e4e2828285cf4d2c3e741ff83fe07141d04207ad260c2414e41ff83fe0244a4f8503040e0b9c08392a1030a1c64231960313510b9e10381ff0a021974173948d149e118c1f484ea85cf1404246865d16421074bd485dd149d081e0ff80910a06081c08392a106d60612103c1ff2c8e07fc2468b21182a0244a4f81d106b206140158207061e435483b91fd235e48e4973845705ce34d20ffc1ff05e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48ec80d918321a6063c4e24175809a13ba07ec0fd05063a142a988b3137a453207fc42101a903e62a98a88817b187c13e408d807a0e5c1c9808d09fe140c05e80f92cda03fc02685e112b24efc29691892472486c8a58b27033a288a07fc451097e14b48c491fd2436408c83b81a72b56099c3ad8c890ede1e0488940f9817a00f404685010a0613fc1c98397084e03fc02685e1144a2564a21935529aa4efc0ba84a501f231720bac291137a27ec4e281d5272103fe046865d0a0203fc5249443083a02f401e839309da118c23381bf09ae18244068c4b14ce580452640ff817a00f40468501091a13fc1c984a109461074228865d097e118c23381bf285a136426b85fd15f6594c39789fb052d02f601e808d0a02140c27f8393072e11140658a250d7e4c94a218241017a14b4973924101fe26f42548a6c817b023401e84ff0a060e4c2228a252886032c9928501091a1074406846109b2135c0e681750942026c05e41b58bd626f490e408d807a0e4c1cb808d2cda06d42f0804d09fe140c4ac80d5012e14b437941b5807a0234b368393036a06fc2379183247212945448c2a836b00f41c9808d072e4da4578852d036a4b9c8fe97b11a6a1ef41958d82804313fc2818020836b2bc49738c5b1b9a5d6c6c1408d89fe00f4046804d036a21a42818958836b00f41cb8393011a17840268427054e1404281895913ce28943208f6101aa57ac9aa880d012e136c2cf81b5094a03e20dac291142626f44e281b50aa64e42046c4ff01190ab6494818f1259023601e8393011a0ab2158c61f25ae53a2156c1d106ad02361ab803d02c2013c4ac84d909b60e4c0e7960115e22f14046871906b6299c24c408d807a580426d83730da2023451f96bc811b140426c842709da12fc250844f013618a4046867f0aa62a6a14bd115231631948a6422b9476412a0dac61f25aa53a20c6c1d1019e0b220bad355084e065c0e883b5020e4a841b5872481ff5af4811921b231203940d58a4a81f3136c64640ef972a14cc5cb40bb836a411201ec03d1f62197405d803d09421a542ff856b0a022c2a054cbef19b2150c676408da44e55f4917405fa18a404c0c6913a807b00f428080a90176197402f84a30942591c04686ed0735023605d865d0152140401e805f0946591c24684a5097e0b9c0cb84a3180612840488427293e0614b4289db01f2043477d8f151f4a3cfc7c880eb2622011c0a583fd0eda1dc43f093150776088c2b8944080bf017c05484130176140425084a30cba02344fa852c811b017c05d848d007a1bb429684a31815017e05d84a10a061234251803d0152104c28084a50cba12fc213839b193e1bb40cb8c0300be113c04d81152d661c9431c86cf01ee08acb8f83a10be60c242dc8acf0fe20dd41c58a7b011a229a04dc6010c261122046d25d0946300c276808d28d60af2046c2ab0aa6019665d80591951017e0e182ad074100f632e80a9082602ec02f803d0a0213b425184a100ca517c04684d709b61bb4231894d13ea295a046c65d0152104c05d805f00ca128424684a30a0214b45db80ff2c69019605d84a109461974054850107361bb4156865d0152140405d84a309420e6c02f803d07420a5c03283e908c9019601e835680bf02ec25080a90cba017ca5586ed0559017e0ba80bb0942140c24684a3007a02a42098501094a197425f82b100be1bb423480ff0e2e1ca42f38c5301362534032405f81de104c32e84bf09d6179418482230d7a017c55085f301de104c07e808d08f2126a234c2b10a5a02ea032c0fd08de019405f8aee856302ec25084a30a0202a432e82b10737177431c8b0a856302ec21381750152129437682b10b2e55fa158c5f301de12fc35e8aa10735075e37680fe82eb136c05d84a3007a14044c5848d094a05d476f8f2f1e7e307c78380e5031a287207fc7170e520dc4357953f27b2161a046c0ff08ea0e6a01ec1d7017602a4280803d0942140c251808d0a5a0ac4209824b072227040e742b187420e2c32e8443087a2c2c0e593ed1ec1023624684a318220db460b808c83af197405d80a90a02128426d898b055a075c0cb84bf0742071c3ca41d78cba02a426d80bb0a021284156898b094a0e840e3838908c62bc40eb88cf0aa606446e680591b05075e5988b1500b22c0a046c7170a560dc435785c1016900f60cb80a9082602ec28084a5011a140c01e80fda246426c877915b132500f604680a90a02104c05d84a5094228142818197039a0e441c585f3007a03ac07e8a2b017e2b3c53f82330aa6011ca4a898107fa2cba07ec5f3032e12fc3ae81d701fe1e0c3b584ab085e44344c990cc80cb43f48958fff215e01948f2408d815202ec28084a50cba136c4c584a1055a02348b2912322fe426c8b58fe722fa456c07e804b02a608cc07383f52ad9023632e80a909b6140405d84a1055a023201ec4a5032e00f489590af139a2872156d4a3291e0bfc17984690c02511a046c413017612940b084a1140a262c0278197097e0e840e380dd01ee0c240428a11044609145518af1055a1e2c15880be8023023400842b187ee2392156caa3140603744d4887d1546274449882b1055a242a498ca0500aa075c98b878514ba24cc1fa906f1262405a499d14321a256dc80c49318f061e143ab8a5d179d229e07588a7031e) (ReplayFast.packedGroup 6 0x1ccc9ad92b5017a205c983838b019e027c17d487b8a5a4d6c20e8e01256a187c0f7930704fa205a383c38b2dfd1c0e32a86ee8e030e246844687a18228dc8ba45e18dbe1b7473d45dba09e45921ddc3bb2909017e2f5805e878b0e0435d971a86a31904a2a4345a9d224c471843098a5a2dccb5e84a91279087eb699257114501063f89164806701041c58389043e0c2416382a70a2e14544a789e7134e254401989ce8613249428b8309043e0d141a883c526b6194417393332b5202544c284a914c20c1c01f89dd16e60134053898d2f5a40821e2c21f002617849ad43518082087c380834587461c2433b4309843e0c2419f8517008207142238389078a1ccc18285db177619c4aca86868613145c02081c5043e111c38183a30e120d14338835106111c0e020870187122b0a343c46b26b50f1610f835185ce4d6a184c085131211ac184434da2ea28dc1a0d0c1031b129490841758682187c0c68174843f01041c4838b06ea004c95a81ef102e380412b86450c3e21ea0c6c6810d0e5b320bac72310da177c93a83511be654e46b34111916e25b40c58a64808359744cd80410e061bf4209870904920e7408882c10d2617442e4866d0cd6253c0b081cd2bd6087c5c181152d665ec41ae835b2a1a07c419741118082266c088816100f209240c6935a822301044cd84130dfa1c0c0ba80d781ae073a020d35b0082145c3054041a6b6266c02081670e021c1c4948175019e2382020d35b13362864489871926b6266c02081cd039e050406788e10222043c1b494a10c1a185c168846080835974489935b1336285c0bc817b2dfe0d3428a89e7010a09041ce801306d60d741ad81f100620f140204a1d8702369a489d35b1336244c50cc1612dfe20a2489d35b133659740098a19039a073c0a0954d01e6033c065810f11c2021448980b113760dcc1404a19a6b6266cb2e8a172f7a5bfc1a685eb00261bc428a86c313ce0214111824114320dcc38686a1163a26ea50cd20122da46fc88291a1240a47b420280ed009200e48634a138a2e14544ac499bacba0e84494935b018e145410a4929839e266c0e84853942e5b2a1aac85329d221b493a835106aa094c4944931af82355a020ce01102e00fc3d189dd00821e8443a893081c3038452349ffa9b20732061d2bd0185182e32883b50c06390433c46038c06182c33749fba9aa017a29ece5f1cfa14f474749f58d422eea4ebc9d71bb2151c6e649d7911e5dc42a38d8a93a317ac90349cd832226f49ab49c58c3e519a4d4c36906e50c265188547143106c688d81b121d109de206827706111dee3bd89a8932b3f9c2aa901a8ef71dec4ca49a98ef646122e9c5d50ba602120f4c1e92aad1c1616095fe8dff1c1437f86ae932b153c8c14981acf2009cb0b41b3a24641340d99178926710342314931a4b64ad2496c5b111f924a661483791875248602c8d9692272b3458d8b512eb62c22485cdbd00b235da154c2a912162e9a429c8531901242e1c18d6690a7094c6fb8eb71b56190442948cb81020d22453d7cd16792286bc88ae290fb187c3118ad6903323fc564407d80fa58d23cac63f10311db612d83872bb506d631681b48ebb01640e946bd8d7a2fea392c6df0dc2362a1a1cde30a7e376214bc343052d1bce4c6870a88cb11946fb46cf8c06182c33a46bdaf1a2eb233fd4912e2113a630886ab132213a204ad4d5016a025423345e18a5a16dca6a88d28b73026c22796b28b6f14b425097088b3f5eac6dd45879bf22d222b8cdef00b2368a277c6ed2f6512ee6f980591b4d006e02c8d771852345400d8da28957347c61d8def1ace0ca419588f2893701645cb44999612016458d447987120732237c6070bfe5efc337446b8ca211aa234d7931d49111e2098676881f103c223446580b236aa210c38f07410eee1698da6806744a40198a68876b01340298462817f14ec05f439b83a20d640e543419bee34046ee8daa85e318d4b6b42e79882180c9c6429786820212148cd830437150c6cb41d7843634020eac3b308b106d631282bc81fb14cc6ce40bf8a662f72046c1f32c1100f66f483791b39008e01e80230cba0e5c9f785690ad6197479e97111f46154c4de4023807a0234949966d06da0e4c28184ff004619740da84a50942075c05f939d05761afc07e41b5a5261b2424684ff0e560bc42fe86031832135c23040bf811a197401e802307260db4949966d094a075c250939d28861b24246850108a212fc05f8c0b09ae07540da855308ea18a205fc501052202fc9c88553116626f42f59138852314044e2829115a2075207ed4430a06140427f8463088a13640c0894d01f90a0e56790ee835b248485c4023850602343648503091a140427f803d054e19741cb839306e20db494993c52cda585414b8c1909524a8402b812b0dda232c0e68023004a28844ac931f035a4a344ff8912852f12ec5e283cf0e662612141c03d011a14acb3684a1094a140c27f865d072e0e4c1b8836d03ae4e749398bc5052e136c17382bb12b21afcb2e828285cf1294af5818110d22a3c05f4297811a14ac252803d0cba0dc45e2836d2cda1b24281848d0a0213fc6fa8959181602fc4ab85b7140e5c2c34241d789421b24246850109fe2bec0eb9614850706fc237901b2306434c8fc88a12355099e4478dcc83ab)) (q (ReplayFast.packedGroup 6 0x178629f8ea489870e045cc43cfa5260f3c174431f8dc64cc441295e3063e130c37d45cfae122194487458382e215962fc968e89575c5440f8192864f18e41934487a7d6259c48044858aca121c42b444f903e19921e2c58f04fe59da1e0c6552cc90d169aa8b4c843f0dec10f40938d421c3a019c0331249010e96e87f710ea53a201fc63507121c643288e91083a4ccc3d584e90c320b1c1ae863a806700fc049834500664d6c46980cb1d220e241b5895325621be4a6a80310782010a01fc093068a50e401f4345812600cc444809300661c6401f87d3068a28c473784e90a863914af7825f1a7a3a0431a88d329aa0c9cb8481d51cf10d1604987d3068a00fa193c3cd064d0d1631a87c926b614fc3d188d3083a535422483b3079a1164745403f812600fc296935b16e61944053809520450c9e366964a812700cc19385cf068a00cc1938d3d18c60db41c4934712a61cc40498e7904165e0c7f64345864e00cc1b68389268e254c398809304161f4c29f8344877716c4a1f43459a8e38847888e8a864f00cc19383451cfa3a04a74886d0bbe0eeca098ce087774bf46c5434580660c9ca098033064e0e241b5853f102e365c1c09206864f00cc1938e7d1d02362c69e86bb26b65c6c1c08ce107761e9c29697830b050c9e1938345077759bc9ad4345806614b43e9853f1c42029c9ad85830f4d0c9e39283271c020d146d58d5b1a023a4c64092fd07020aac242862310fe2e6442a85a726aa3ab21a2c53f0f46205c1e28d96864f1f4c29f8e931d1e33b4710832706890b3e90784c7220d05d635d9798806707bc019887b032100ce009803303dd027e2d3884480674ad41678175013e113c01985e107760e2c25543bb86ea0e2c1dd42cf813e00cc406844e82eb05d4338809f089e0b0419f83a082eb19c404f88b30e4a194c16081752b5206442f680590d66362c68a8777059d05d6160872502ea1894bb887151b163454167c2cf10a522ce3928671013e00cc406819100b21acc6c58d15059e5cf416088530c561894b09890a90a7151c44780cf097a093475581711b2d20362e486e90d861c2a3bbc62d0fa51896312934e8bdb0644359973d0e2a0b3c2f684371a8d1c56b9e9621059e191c6aa4671813e00cc39285eb077612ac0c88059195223fc61444aba85612ac6548cfb0c8e5cb460344ab84fa5214315862505a635dca7e8da287770eec16784a985a634521ddd4852e7a1aec64c43658b5a26ca04fc09f25690ad625d8190813f027c1c582b486a31acca71887510e64c9c41285ad108a131437b409f83de027c0c88465013e0644359835086ab169c477409f813e3adc6fb8dab0c825cb4640409f813e0d546f98da7106a191cb968c7c86ab07bc32083510d020d940b8835486cb365cb968c6c86a35dc440642b58e4a0ad46f983bb19f90ad61a887250bd6271439b40bd818a24a204fc0bd013e0cfc15a8eb71be6369c4558d56856b0cfc32b82b51bee36ac39286411a320de49389487049a4cc43bb42b580660cfc37486c3056a1aec68f8d150613242443694e8856b4f8c184409f8066027c1b28eb71be6369c15a8ea886cb00cc04f80bd0dd21b0c38885a7256a187c18486b91bde368c4848eb086131904392861f2c42538c4eb887510721c54153970282eb1aec35c8d52817b02f41b2833f06120d1c2f586e90ad61b0c0ba8f8913fd05d62f5816b02e90d96019809f1c02205c59c836503dd02f673e8e811bb202f4670436584fa4ad2184cdf319fa2d746ab409f8dd21b04a8440339042027c1848033050212945214033813e0c2401982a306ca12aa04fc309013e12ac1c4836b111259f49ad85b7095112ae019844f916606421b7c6b32a525162184c09f06de2b9c1b7803305464c3404f8a5f061205e40bd83892a8600c44a0844f058212ac85f953d02ca4fac28e8617146912ae1518a5f0a5a16dc48f898b2d95113e1cc81670a3a26d43388a3486df027c0198191089e1b24b708633111250e4250852b2982592c48988b7058217ac019809f10a6113c44494390d925b8429584a10c665304b25836f0322169c00dc01b0955214e019809f089e064444494390d925b8429584a10c665304b258913116e0b04151885292270dd400d8342889f00cc151930d013e0c241c4836b2a7a5af445b82c1094214b42db86352bd6113c0b089b50cdd22de2238a5a89532e444c2430980660a8c98688b7061200cc151930d116e027cb5e84a902ca24f428e8dbd1c6a313422388ff0582333245bc03305464c34250809f0a5a5c249ad48b3868621ee02c880d90f6365a04fc09f10410d961c48364813f2034019809f14520e241b6943d114728bc1ce480d8066027c151880d2526228c2528a7d05462eda451c0b7164d2036a60809f00660a8c5149293291a1b249498b73007e029c80683712a7a08143d196bd1fea128439481fd2c96277204fc09f1041103e459915a86135af420781650a39027e1848033013e0e246848479039e262c02b94d5149a14b49ad880d26fd0c2604f817b0066297c4c881910546380495a86b329c621cc412930d11465af425495d50611228e276852d0946125c252874318061b4c37b951d0b4e4d544ee487b8a7e362a04fc033054628a443d935b013e2c9c52684a902ca29844c48a3328bd027e0f78e012982) (q (ReplayFast.packedGroup 6 0x34fc0518c9483070bb4019825329c621b42ef887510724c9c43986410712060c13f81f5878a157a0c1c2ed29c621cc41287b910ea20e43fb861f0066094c05181f503ee250c6528947059a58b4a24832b077e338c2d385bd0b7630e4175811d03e62b9416a40178066094c02180bd101a0b9429f80170306353c1a88d4a830700cc129855f0a7e0e241e2818306110f16ba58a172dfd02f61c4965d0abe143c05e40178086094c051801685cb1b7c341427f8f761e9439b827f194a339c672972519d109fe97e8d911b1e364c30f83c483071eec42f881710da177c39b887310ea20e499387a112c61aec0c185470ab231cc73996f51d2e09fc9828e2684ff093c412967b24a609fcb7884cd098a50ec17286fa8ab316b41a8819318c1151e40b88750f421cd463a96252e8e3a649828e2883073a6c74e8c71055658940c193051d291306679830919bd112e1c0864d0c5a182a176c6b30d76350a16ac05b2c1e33241d98c3c83ef187c359871f10da177c97e861f0d661c7c43a87a11a223094b1297471b1a4c146b941f599d2350ca70886d0bbe5dca051c3892cba200c067838d2d4a085c0bd82fb07ca26e200bc033008607d429f86d90d66187c2c4871f10ea21cc43687f70f724cc441281f7194e325c4a48c052c520efc166832b289213042638cef10ae121408d82eb0b4e16f416a83210d9a17d40f99355002e161466580a3284907de30f86b30e3e21b42ef92fd0c8a187c359871f10ea1e846898c272c4a5d1c6cc93050d1107d629f861f19ea353c32086bb2ef2182a0c1c6b329c626cc43a85ad0f423894638974719e1010e4db82530306504c02140718d66538a021c0430a8600cc021818304f2065c29f8d31141a282462b86bb24b621d443987f710721ee499888250efa393436a8d7f059a1d7ca24832b077e391c2d3840702360bac176881303e607dc0fa811d26aa1b34190960f2936016c703807127aa392c497917e8307094c0c18043006614fc2a18d3119aa19342258e4b18ae496c43685df0a8e381c3c98e4d0f920e046bf4547a4b621d4127862d083258c4b958e470ac62bac724444b9a623354a70886d0bbe4bf46bf4043808626da132c6350895010e129804303070e249f5836b2f620e7c19e957101ad02f62898679129e5d72021c253006602f40c1864b0712151c69d8c6119be496c12d880310ea010cbab82c10ca651143b68e13053a4eb4a6a80a70472010476d8ff504ca2bb2021c54700861e4c2ac4817a4b6538463941838a8e34ec630925b10da177c97e8d88817b34cc40b803304a60e2466b8d8118b218b4a138873104a1aec50a855f09da0efc72b8519017a060a40bc64d18b218b47218d330d76182c1c08d808eef51a4a2c944f18a9182e36f96208ab3156469d8e7718c239d473994e110e620946c49629289253ec73845598c16151c36f8e591cae34cc35994e110e6209429285590b4e16c49aa8e52839302d405b94d5004a01e40e440439cee390c6308e13008639ca344ce2b1a56332c6ba861f0dbe05d22fdc53f1b75094e29182530d1200ca21bc419086e17ea392c62f0d011c563d097468d13149c94992c30bfa02545f4855b0bef5af4a9e8b268a471a242fb86890a4509ce31182ab049e09ca344c25300261c9434485430e291c96009853f0a8e25f2373c0591b391a0e36a86e11b251a060b88419086e4a12338c7770e49182e2a38e54886f19f421b42a188c61034301425384a60a843408de08bc309fcb6945cda2ea40340c59136854300cc12982a08b1f1a7c25c43ef9c063a92150c77d054201641f7456799d614fc67b43ef9b2a14fc6d042a18bc23a2212bc6b30ded094e12b8253006615742af8651076a2b942878513094a02544a7860b05ce1b3c4bb84610b9a0fbc3998a7c84a700cc12985670542364402c858e85430a84359858f8efa1cd2150d7710dcd094e019825704a61df42c786711ac6270c6ef86b32e360dd41c082a1196d19c6a74886d0bbe4b4429f83751aca272497e8cb905435d2cb7f94c1021a252c98342538efa094c29f82a10cb2195433842538c3e09f422894e910da204493a8909194a3624bce885b04a63092150c6df0a7e0a843598d9f06f21892150c53f0dbe538cb68977110ea0dd44bc87a12dfe5934b37810d030a35d46138a6f0541163e36a86df1bbd163631f85ad0b1e163410783d11df119c630f827d06131b7c678835119e9095e18482570ce21a0c29f961b288a0dcc19f85430d135e9c72646838d121a0a345d0e51d311a26b0d944506e60cfc40b4683ac365114bd08e57067e0dca12bc9b7101a095c338c5230bef14fc41145238ce2375a21bc6890d061a2c2fb852284af207c2a1853f1c9a3354359825706f610da40fc97d102f151c38a480d8efa00ca3e9ccb300b2342a39fc73f28b11f2636a96d28f57336c02c8ca28c771b0438540bd817a0852184c9b70c760c244db46818a7e37b2184c68106121dde2a38776861314fc2a383091b011dde29f8e548c7718ec392ce730a86392a31dc63b1046375a38ad7b91ce918ee31d85431b1217e637085f88c7735fc72183790dc205c431d46e39c3a01646b946579b0e39b22d2c657042e1692340c53f0ce3151c6e5463b8c3e1904968962110fe1a044c74625938a4b422fcc2d306f217b648496191d61) (ReplayFast.packedGroup 6 0xa40e181c507121f1441192932c8e18cc364872b0f261284a60964b0416281406e85f3001a249c3e087fd0f160fd43cc88e5014e116c7de4793891a13943768ad30f25208e31987172542041ca9e848d0102138c2728733030a1a7437695f70ca20fb23e2c0290712208c43287c5051b53041464865904600a4b008393007e1d0c56f92a08f8b208c014960107261d0c41180290726070c1ba803f097e065ca9e848d09c613941e886ed23de441c8e09175241e1f1418c86f50aa251b46d245c1a982170240fc50120211f0650285f313d20034020878b103e1ff23c9c48d0f261f02429c00d0aa629ea014c85329aa29f401488531722535442fc3930b99215e027897290ab04e4946975313cd214e0e7802907261a1c02b81ca8ebb14e429997a08b83170410c47258c0a4dd2237c651248a19d2014c029108a1b24b70432380260644262929312160cac6cb8d6719521c9461440298746211439380130052129422383a1071200fc191813b09aa56f42374323805212940e580a9a9aa29f200dc01b032100a64228633258621141d0838b07120dd401f8029025a004c319877b0cea19dc5698191098a193c2d380a906520a443e3875c8053138c0e586330cea19dc569864f2992123495c8029005a0ba4ba88322908b0e84411c38915c1207e1fa929a8b8322b4110446f94fa1c5c23786af0b824a4c05a4817a28e062c80f41f7a52607da1e4c48d079120364e981848fa71b0ca98431593fa0c5488043d9874a0fd4abd83d88f831a14a0047b18a0605a23d3c42f2fa91a0e36a86e10d051e8e24684e68f271c8434284b88e4312845b1464b8466192a36cc191098a075c36a86d88dcf1c64b5c46d98d6e1a5e64782568d1f2a4c4af45ef898a17ac2f7468b80ae0a02344c3df09c51a16348869709c91a0e36e8dae8d03011c53844d389ae134a2ccc13b2b7a13545fe968c8b2f064448584bb0b5a18840e98cfb0d023a322c2c1d1039e04ecb4645678b0a159c91a8401244510ee21f843b0526166495c427784ee165c2754547880a100c2a389df2039192e11390a68c172a643a484f50092011482b4585880616122fad1410312433a0a9c9e311ae054a2ebca992aa5133626691708b9f00bc01583ed010204aa255c03d0e690e36255838c81ff5ad407f8448807b12ec299803c84c70354131829282a745a40a981572131151e7dd8547209116161fe84052451159e1ff840724490efe201847b267a0efa285c50d0a1602122acc5c5132d151e0c7902689f313e4849815522e1148e024804520a513e60ac8151217913a64f0916e899b5b7c89944c58322345402c8d1e89833c7c79944ab92ae230c36a87b100b21a14657448795020e62236c501091a1bac270817b12d5112e220852c87cb330402c8cae8793015c25284e4878b100c02d43bf880613e21c6d6e50a9a281c69c431f896e10ec25c40439c4e11b472a403f863e00cc021803f16a6148a1a8c5311ce50c7e2a6803f26b5010e01f80430a9a4d6a184c6b7077d00fe01f8309063e0d440c1888907190d460c1854d0f46060c1a887c1078a0f2439a8ddf2eb6364a1e2c36d0e610d460c1838d0f824d1c1c4836d0392254c105854d0a6627747888e12863f060c2a687a3078a060c18483e5063e15342998e7706a24aeca08431f863e060a1f2c7c103050f160c1854d0f46060c01f8309078a0e361c683c98a9a14ccbdc81ee878b060c01f83090f820c7c1c6841d0a9a380429986231cee1c8c43a896310720eec73886391222337ca7d8192871b14cc73a43518146173cb849613076649344ee43218d163792176c6e71bd10236296902280a31f4c662403f83060c8402886350ca210742a6803f00260dcc34993331f060b1c30c912127e616dc2fb403f8e3218d47488651083a13a4999803f0c320b1c13080b12e1259fc2568a7c80a3060c2a68e010612060c02885330c8231846eb972d1b110146190841d07120234488868f00a102360c183210612004c320853318c234ec73b8cdf29c21aecb1282ab10ea39c4a5387a10c72169c04682b280a310743d3838d05da0e5c028432183060c24009831f8a6615342968c611c26029c811964703ee29320e4d64703910c2629b818285db0e2c4a996a710061e9c1c693ab02f60aec549924307ca247a028c05114261c4c955968885d71b042eb83c885ab59b453e427f86da094a0fbc0b52ebe02da0fac027064d060e019801716a6094a08dc98506b23f3a05ec5ad0955005e1298043002e0e24b2e836b0df24fac130825f006222c430b86110c1a02f43778486817b0f9423040a38ca253544698094802f010c1298033002e02f41c481f507121df40c1856704fe028c29f8e868147028c155853f1b2a046c1c081f684ff3a8c7528da118ee0cac1c082ab03ef481c8ec839723e9060e6a2853f1aa1046e744832b1b29028e29f8c6a802f00cc1298043017a065c40682e5002e1cd435980a31a823644166832b0e4221cc43687b9266220942ef811b28920efc97e84071026339c46d832081471cd435983890a7e35346ce82cd0656028c74d81830982200c3d3966f2dfe59b47138c732e3a5d3a0c1c38125fa0c7c44040a38e6a1acc0518cf3089631ca00bc03304a6010c05e880d05ca005c17694e310e621b42ef92d10306350c688972525fa)))) (q (q (ReplayFast.packedGroup 6 0x5d64986838d001a00fc0888021291e532c09d87692c1613b425f84a1094614b4b4c84270cee2bc43148179073e00a41ba83890716273436c4179809e0e442cc81ce8223008408881f70bed0446088804d004212940eb80970f5e008401f800d094613fc0b39759069224fc12183730e3205e44c8835b06ba14b40f884d3123d07dea6a811083af044400681cd072253541404111801a0744bac839103964a7498687428043157c088803f03ee07044628111001a4a740eb96bd007e04440fb81c109c61a1404b804d001a4a740eb8743040a1c640bc899106ba0db41ad852d091a00847fb821f08760ba40184205801a00fc0eb8111253a07dc3a1839703821a1415a8729252613ec1208263040a1bb456994c12aee594215ac1d70222003494e83730e8507de0fb800d02224a7401f82e103ee2b0c088800d03ae0c6a0fbc00d007e044494e81d703ee04e40e194cb0692092c123829b0ef62a5433b8cfd1b4e0e0496541f7801a044494e81d703a20e443a14111807e54ec0eb803f02221bac0fb411183ae29f40eb800d00ae058c0e6847906920e5412581110cee1dec15a42bb801a073c0e583910d15075e2af94d5007e0c8c00681d7261a591c15d975883af00fc191800d039e0e341c48391072a1d4c0eb8013089655d20ebc77b001a5d645db81d6871b073c1c8921083af00fc0068585091a064419184bf0a5a11940eb821f09f204e40e194cb0ae20d2427484cd0a46214411183c48647003402b929d29aa072a18dd29d0e850ba6a9b81f085c305e42369574857712343e942ad8496232c2f3426389c612345c582e884831c5c24688c883ef00fc59383c914f906b601b803b2199054e18d91bc828f45ac896818b200901f607695ca80830104b0081ad22d50106816916a8053154c906400d807e54ec0064021891a1a14a0684e2801b00fc246800d004200a4b2e839d028e0ab454896bd00821c641b6817902f60d6c1ae89910a5a07dc09c81c100fa302454b407dad7a14b42138ff9091a12fc0cb821f00fa1dec54589c702a6064203ec24900fa179c49d832282a7054c9d181df0f061e1c3c4875715321fbc2a384f508f6115c83a41f7acba07443d8828f03ee13fc25184d30d7e247c12081f083ef123434284e309ca12e418f86ed087e0a4c0fb4041805200fc010800d028e0e741568a9125963fe41b994c104c604ec0e082e105761b24949871709f6289c23180411515098e1ce82ad29822a44b5e872925963fe4bde81d10f62098c15dc0230955098e0798717091a138c27d82e904c60aec4d642ad94fa5b3c0e741479ff2123425f819700ae5ef40e693252a7a4a8427184e5010201fc0a386ed0ef621ac0c893a31122077c3c38a9910525bfc2e783ed2572123c2b389cd09ea48fa146c661039900a6006839300521a1c0068285ac021d0a014c00d071600fc7fc8021005220a4950402980ae0e4c1c5838906ea00fc24681cb00524a4ca2f85cc805300fc02b9211094a00a210fc3cd0d9a12e2102c48d09c60cb417441f78e4211220ebc48d0d0a54c2020c95711861d7402c8290803731d41558cf4801b006c422803f2706003442283a30036075c1d0840f00260e2c1c48021007e008c39a84bb07ca14cc36a821f1bd1003600d8845007e4e0c1d0801b03ae29f40e1803f09c6071402a85f3108a0e8cb5e87270082004c1c483750042065c3bd8a8b0322131425d848d252612e435b8a950cc6242ca49827711ce11cc501800b0019075e00d83a3108a004c1d0838b0712008401f81d7270653540118735097607dc97384bf032e072c467813b0ed2154c25080dc83af157c0eb81f7a526591a0ebc013007e1dec467819109764a4c5db8969071a0eac275401b908a0e8401081f7007e123402b801307160e241ba81d7254254f4949808100fe1394a608d230dda08143bd85970bca4b3400d41d780ae00fc59383c9094a1bb4271855f0ef6064425d84ad02221b1c2ee40dda2461154826402989ca1b4c376877b032213140eb84bb0d6e5b42010c03f00520374156804f0272015c1d0839d058a0b04163894f10ae0f7401084dd09b226b4174402181ba00a4156839d007e2a441d082c505820b1c0278139129e215c1ee836d07e621540e0805702761974a6081852c2e0a14508803f0042054c14643dd807e21540e0805702720dcc0bd835b06ba0c8c49d89ad07ba0bec0f892730c624e7a191c48d09fe138434894b10fc60f1c29642ad864600fc01483e3058a0b1c06e82c12bd60e741b688230f620c141568688864700a401f83232a7a1174029840b07c61ec44a7445d87c600fc01483232a7a1ec427f82c50d7e0374604957e87c703741d043df8f5632d2191c0dd005200fc271832302d2014c1d082c12bd60f7c4a7432389c6014c08383a1073a0744bde848d058257acb2c84e506e6194464e845d07c61a841ae86e7251a00c4318927303e10ab63d884ff06090a161ce836d00260e8416084c50bd60c8c2f7828521610a3614492cb051a19240538995203d0a364e38a0315162b1c23e82ad27990386294855c81bb00a41c487c50716037414686330b8103763e280dd07262b9a06ec7c5005200fc1c481c310461c5c0e28197091a4a4c36496470f26037426b88c90be600340208acf1eea3bbc0708f5a81bb065c01f84bf0cba) (ReplayFast.packedGroup 6 0x14a6844dd800a51ba266c00510b9042e002810a8997001430c44c5800a1aba260c545090112ae002871911e1123e09c816982520cf40b444818a862f2223ec9791aca4bf465c447b85da1cd2158c641056111e62a48e7288ef37c45a4446d968e14fc59d445d8daa1b8458744558c0a1834337443782e210da225c3ab174614fcbdb43ab87562f7a0fdc29b0eee21b42ef853f17ba0f940fd443b86d62914140440f867e1c4c362833f0d42231c187431d870654e217dc31d05f50086aa1802087e700141b58d0912020b5ca6786ef06ce2bac08f8725072a0c2a1f6c383194d0f965ca838116f50f8e5c9838116f10f1635994e310e6209443a88390c3e37fc21a8c372cee5a5c024822708ee0f121ebc3890e020dac0bd880c87a7219c58343c98d321a841e48ff6878b056c1e243ab8a7e2f4a0b1c00502c64f2437f43a7960e14fc582434f8a9a005a18ec5450a922cca17dcab30a7e2ac214fc545110d0a6e5f0853f17a9082e31f9712816b02dcb36807b016907ee320953903f61cda0d8c1b1033e069486e41fb8dbe2e4a061c6d52f0d02d6a2f80b5016e0a6c01380c2833b2eac1bc8b9c817706740fd80bb223907ee0cf81a92075024e34c809283db1e9439b408f8296023a01ec03d1ff106761ba819c83430ed41eb414f859a053a098c14b026102ae02280aa831f0bec0e7414f87020c72069c0d3069d04c60d18130823f225410540e38c5a2432059c6c30fa1006624c8190800b3eb400280190c0e17fc07140058166047c00c80050d3a181c30786a91e8e1034270889e8167129405940e38cde038a059c11f0c0e17fc0a7866f023e02cc0a7c0051efa13ea08fc0190c0e17fc33a80e3800a19fc7d185531e7900662af84a50abe00640028f7d0c0e17fc33780b3800a063caae40198166181c2ff8675236e0062059cf830abe129430886ab016650d4b36960107260e5c1878529135102ce2af86070bfe19d40598fb129aa580c27e86708167001430385690bfe15ac33a85dc803300142b4856b0bba5572002cf831f5a02cc252814f0d3a1a5438680b301c6006408f877d002600141d9860f0bfe5804224852c823f02cc0a781a101c7181c2b485ff0ad650d41228675275d006600c814f016607b42b5856d0a022ea407180051e7a3e8c7a68f051e5a3dd41178899023d07b60a781a180321bc434e86a90d561a544ed8f051eea530c14f414f8ad615b4059850117521c241d38019000a0ecc2b496052bae56bc5ab40b38166544a071c0e325de3d52059c4fb016656342af801903423bc400283b30c1e17fc224855f0032053a0d0c5bf1de222ea059c0190abe068477880b3000a0ecc30785ff0892053e7688b2481673bc400283b30c1e17fc0d08449016613ec3a5855f003215a418087b715ee2c945a688b90996053c7a281fb03d9068627d855f1de23e0c00c86950d3a1c2c0d088a90d521edc2738f0f16690e9e34e86a90d4615a434a824305fe224a0f6c00500761d149b08a5d1e6e3c5cad88eca8343181c2ff80f50755053ebe8814e81c7012c0228ee8816700141fe83ff1f39023e0d081de803302cc00680190d3a1a549f340198032023c2528fac811f006438486070d5615a42ff856b011e02ce00c877d0a022e0c3b0408f801a1fe418793af286a19d2029c24506150066a8984fb07c6006426084fb0efa1a7434a870f060200340f6872c803313ec3be869d0d5200642df938500a637d47878ef11461006634e86950e1e0e9c1f984fb0e961df4378800507661a7435485690ad615bc77883e5006612fc272954f003202cc043808f2c06038c1e98f371e623b9422b8e5a87cb18443558367000a00ec2b481731e2e3c9c78d8f2b09020f4c118857317c6298c74585412ba10e9e34a86a90d3a1df430785690ad615b41258ef107ca00cc270803d081a0fb462083a687cb13ec3be942107c90fce27d877d0f6e0c040068ef10f7e0f96354869d09ca181c307856b0ada56d42308f0f10010f8e19f929c87bb2efc29f8bc087a705647bf40e39dce00141d98f4b00760f4c79c8f3b1e6e3b9407195d087a73b9c002803b0902182c02d875b1f3a551c776414f9e72053c78543ab8cea520a1c6c10d0fe5063e79e8f050312063c79696011db90d6ea4a8a39043109a680991a704d247621a4d42114f9062e89d91790316404a191d465187d0c5e3359606862b0c5490d415394e60c5c0a9431b878e12e2174d49514724f2a170c2c70c1a18142e9866e856f055c0ad91628367205c8c241a78f961ecc15b419d8366069c0ce90408483486490a86f523e506660cc824113ee43a215dc17117550ad68e48a792215098e0408083069109060d1819d21b906668b69105033244ba09dc13b175508361c98280807f00fc2964205810205da0fbc6910b1d075e0c08a7c82f3250410f413b82e22f7a088c8eb259e083201fd709095a59fa01ec8c50f1e218c20683d2804325740bd8030801b00f401085f7022204ec006403d804200fc27e8111004212940bc836d001a0e4401f80230276004c54e948f0cee1cd401e92ca82f3003408887430277004cbac8bb68223044401f8501004104460068021007e2a7427e811100ae05e409d81c114f904ee0bc8021057617dc08881c3073e008401f84d5027656f402784a317fa0dca0bcd4d5001a)) (q (ReplayFast.packedGroup 6 0x8048f0807b291a05348b2424387f20fd48f384a123b905367ff80e5006a43f40f18223032e13440a681c520ba116cad5875b0ede24ac41585fe829b078c87e814d064a088c0cb91d918261e044f68773001a1f34adf420983c60c9460a4201a3d245941008fff084e078c111815723ca039401a91e100960fdc5cd85532cc1080621391e103c611048f291dd22ca055c07682230f31078e03f807b0106474c49f8243049646d48cb91eb03c64594200840523ca08048f08209084e47a422091dd14aa0e941db87e50fbe1e5c3f494cd2b0a09e42288f61126908268f2824b080a090c8cb807b010601fc49f91b523d2088c03d948d225608240ac81510bfd0826076803900921cec3ab97d304110806200807b016e474c121824b080247a48f58201088255e2100d1d3049610141219197007201ec041807f127e46d4024916523ca03b4111860f0e8a1e340cb820105c6003498b460f829605640a890fd23ce567c8574405a3d610148f24401a3a61004305d1650fe2176cac691d68803474c8b28fff01ca090c8cb803900f6020c03f893f236a012412591eb0446065c30591e70c1e10048e191dc8c1f065c11191d300f6020c03f893f236a01241219197007245947ff80e5262e45940ac815123ce110c857460b82b2101c2a895c08c0f470c8f345ffa3ce17c625290ae8baf152469d435d86ba47a2198c787066220221aec58523ce13f41ae90fd0b0a479c8f284a5215e175c82e95a3106615348b280ed02fa27ac89545d7a2ca0d7487e81610b7a569489545bd82a20624008459b8b7a0cc4574435d86ba4792221c4a523d1102e4c491e086bb0d748f484a50abd0d768b280ed02fa153485780fb06ba1fc4a3f435da15e03ec8b280ed02fa15342c291e706ba0624a3f435da9aa44ac07d916501da05f42a6947f23d2166c26891e1081612fc096854d1ece475c2eb839b06ba591c22192e909f1175e12981808b374594076814b02fa1534adc884c8a27238c289959a8b0b13b42af4513a0ba109ca2f4115822a5a32104d45f20b905f60be81a521f900be017820882fb065c0d4819f20ba44ac08693b5012e165c0be450fa84253543f844b78296054487e9421215d12a6254905f08a64182254c45713e1121e1149450889f19142d6844f2e2910fe027894c886f155407684032842065c055c5d709e90226044804501ca00d405595c08813144c287894e877f13ec9a1435f985210dc6cb410b821617c2149c323109909be31692592c4609ba0aad3b52d4503a643180572aea102441d848d0de21ef4375804f0d8600340748939022a11c40aa841d2a6210fc2c2948b2c5606042b78293065e0d7c0a18829090d055602b8a9f107503a637887bd091a547c43180572aea20ec37584bf0d86003407481730e32050c27d815f12d61c441308a9f043e159c2cd40e98d8612dc2288a9f0d861bc4213953109523ca477a8ec91e4a055407483be89531b0c46c814286533944b6d872c85970b2c2628719065212a468f43658c7e0d92286c50d1c0e150c709450d8bfe387c28680131c39143628686070c16504c694460b8c1e385c3058c488c1f14342ff93471c3d182e6b985ff1c3e0b34b14832b1c3623cc3198c5e8c0f33243038d290bfe387c2fb80131c3a5c2c5a98db88c0f17fc70f8be90bed180e35986d52da109a6069945f04d117fe2ff8bb10a8a384a2ffc71b0bee153400b8b228bef384c2998e148bdb16c436a943d05ae0dd447e84f68a1b36e46b986e30dc20de416980130bda387a238c6eb0d861234262443b929e19d21f9c53f16910f8e19f8ff88087010c23a84711c110c764e2831c84cb149420e82650a4a107431a86511d224e3498780f52bb2144c2af43ab8da21bac19f86c50e1a14344c642e58a0a14244a742838abe13f40fd42178826180c72041fb87e60eac2af877d0a261494252850f05061c6c17d843b042e0b94b2381fb07c64b2a172d3fd2c8e1d0a10bc2fb28260e1c4ac80b505ca085c23c443b85f610ec16a847905ca25a2141d4070bee0bec0dd945f0e860d6414145ef847a4e1a225c39d027e0e8a1f9c55f280e1df40c08aa108950eae2af85ef0efa144c25284970a1e253c33c85ff0bee0fcc172c2e50b4e13b4a4783a106ea0eac35986968bff58ac2cb948f06d609ac2a386ef15d6047a2f7c55f0efa144c252850f0bdd17dea038aa08bdf060427694070bde0e3c0d78a8514fa028c32f45ef85ca19e42d3812f0c3617bc1d586b32a5517be0c08aa08b7f16fc55045e78d66169ca9545cf8a7e2e122e6c53f168d11e623c83ed17a111e62a4853f17b90fb62a2847887cb45e40d2910a842f129454a41a1892a085c0d0438587ca0e141f6419d833a0df46fd8baa8b8304b42d387c685771b6ca25416f82de0aea2dfd3bf037516669cd8b568507166414145b9872a0e5c1b04599837a4b2a2cbca53074500f63c78ff9049600f218bc36b073d001600283168223001408844d3800a134a17ec00505f9163e00285b88b0b00143974573800a536217ac00505e90be600282f880bb001402e456f800a24520a1c005028515b60029684865f0014197456b800a4c222b4c0052bd9159e00295ee8a8f00144804541800a565a08ac00502290a4e00282928a5300145134523800a511a27dc00529ad13e6002946289d3) (q (ReplayFast.packedGroup 6 0x16cca218b97179a1b84166848505de04743ed4095811a06445b88bb501122ad40808beb28262e24a7088750fee4b745e18bd70a7e03a45e6408d811204045f58ab516e2187c35986030e3e0dd443a89630fee02dc5be941317120eec5f18103176a029c96e8bc30cb202540464103acae0c9a080c08900260644080836d2c6e2e5c5b8810328262e249a3962917c5040e5cb808916fa02f41948be48203004c080819081d303a4462410189362e9a044cbe716e201fc5d381010322040c5f586b324b221cc3dc808917c602dc5be8b970ebe504c5c440b796e21acc05b925881132dc40818beb03221acc92c886d0bbe04140448b7c820b2dc40818beb03221acc92c8875264e01fc5d386310ca6096c1c382c1053a4d44b5b820f0b4e213c5f2410380fe22245d3410180262f9c5b88beb0c5a040c5f18101055d040e5b88beb00fe2e9c9cd887512c604140818bcc820b1c64375848d0a0223142388547021e05541128b88820714fc5eb4101956a15fc26794fd076607cc13a8bb481730dac16b89aa816f21b42ef8089a5fa2e5a03fcb7100fe2fac5cb9377265621e4a34407f8026126c0c8407d89561cb2022c0132c52064200ac033156900468b2801502fa00441ae91e50aa62ad200ac01523ce00440be835d23d212943f894d523ae479482e84570aa62f0c2378be700461cb200ac011002a12fc26390fd2c76011441987f11116165c1c64045802215440be835d156900562a884ed002205f41ae8bcd002a478427183f9008a276445240158aa20d740be801107a22ad41ae817d0aa200445e684ed096e3d8c8f4804521fa01f44628191093e12b427291dd0da61bb41ff8be509ea204c40380150202040c3f083b92f461ad4a4e407da15e1fc4a6a80b6808b0044287942120ba20cc3f8810d0fe6475c8f28359026a4762008d1e50022479c05c90fd032e011403f912a808b00448f3840322ca15540228fff01ca02e487e819706ba131c452860b024602248e940458022479c8b291e50aaa0d74082804520ba517c0908775101e1dc400891e722ca02e487e814b008e47a403e855100c613d2090c04520ba03c405c90fd22ca129c986912a80234594a5291e522ca02e487e814b008a4174008819701da110c85780fb024207148ec813123a6059c0a6884d0ee21dac3f7878303b21fc40788513081505361ae8104824302e487e8443215e03ec8b280ed032e20cca3f40b9817242bc22191e723ca45942a880b9215e0d740ac8033097e10da05cd16513b202e4022905d038244ac8b2818903c502e68b2804520ba070450d912a808b011425f9165029a47a425290af0172037c0cb812117da43f2090c14d008a12fc8b291e9094a42bc05c80df032e136425091e123ba116c1fa87ed0f12268a022c14d008a44ac0908a1721f904860a6916523d2129485780fb0172037c0cb8201024105368b291e702b202e41ae8551112e1e1c54c91e5080613d4082c4bf006502e6022912b22ca0d7408290fd0386476405c91e70aa200cc25f91e5026b15440ac840309ea2a64a5940b9808a44ac08290fd03864764027800d0da2459405c835d23ae47942a984570066136c26a844517fa099a082c00d0da245948f480452256037c05c835d1ece04b408291d30c1602448f2813523ce129485791d70736238c2a9856d23c2135c0194135a2ca47940a580df032e0d742aa8403006612fc0554105a2ca47a4022912b06ba022408284a523ce4794091c14b032e15542018033097e416409a4105808a44ac044800d05c6065c85783231f190226192812d001a45948f480111ece0c6460991b501121fc41ad8295053213a4b234089801a1b448b291e906ba12948f385510066231427181912366107c0918277095a079c7904045817205ac0e5804503d6459406f91e9020a05748b28197094a12b48f391dd028215441ff84bf114901160f5916501be01141ae91e90112055c0a684a5095a465c8e9803323ce0adc8ee8039045e12fc1ff805a84031d8c3c289a283d742bc8b285bd23c9078e0cb89a282af003418091d6829b45942528336811305ac8b2800d14020c1c8eb407f898e153c46f404b83ce107a008c07f011242bc02591e7002244ac0e181c521fa02de82e842d23c9022602591e7002244ac111819700fe070c0e2916521fa47a482e84c70aa212b406f91dd07fe1a0203fd51103c5012e03f8083032e0d748f484a5215e012c87e80890a3a264c045c4bf001a0b8c14940898a0245941ae94a50065012e008912b009604343b44011a2ca02dc82e805503c6055c045808902d6088c1ae91e5294a00cc25f801123d22804220807d094a202c8f3881d09e902dea6a808a80fb11048f2807d23b9022e044842702d6078c0cb8fff22ca176c0ab87510f9d02260f18197011641748b2815702d6088c03d91e5029a02dc8b28fff0bb602220a6c3fd0299022e0459164829b477420186068117012c8f281e3044601fc03d806d032e154ca2f816b209e055c1ae8fff15b600d48f2808b03b222e421787872b820cd48ee847323d60cb42e98b50809745940cb822303c647840a6912b04023ffc82791e901ca00d4025820923d609148cb824301ca00d40ab95c1262a15443b291e703d617c2104c1e302ae012c111819707f64c5a100c20100f602da0a6d1e90412) (ReplayFast.packedGroup 6 0x504c14b40438d6a14e415b804308460ecc3ca854f11d9010e0218d81089e335a15bc2b72cc6003459542e5853208f410c934706da22245a982bd05ca14cc74b8d991d2a02f429c8cef056e394a172c36d1d4e368c75480bd19f20ab6b31800d00310a66009934716a6064414c85331d310a6611e801311121cd45a9819104320db42998d9f1d3a16a429c88ef1cae0adc67a423d80262d4c11e82639ab2064211ecb53268e098c11d823c84c7098c1b68b5306ae08ec14c93e92616196416f817e85330e1414c426391122d4c05fc23b017e3a3a11ed42f1d1508ee299854500fd08661b686c905ca08f410c82490476098a10cc23d0e2e1b24172848d0dda131416f82dd06da4d1c4448013055a0e2401083e709c213fc281944103c608642d142ada68e0b9411e87170d92123437684c505be21841b687311112004c15682ef079212ca177c6ed065a0bbc273882902790ab638b86c905ca123437684c505ba4d1c11e836d1112004c27f85032882078c10c82639036507211ec7170d920b9424686ed098a0b7c430836d268e2224009951b0bfa0e8c376848d04c60ab49d6941d0b3a08f41f38a2f079d0b963648b5305ca0b5c934872c85df0cb4b3493dc85cb2d4c150c1ff0e590a6627b888312c61b541b685610c3a53ac93c94f116a61cc45af8475085233b49248c6c852f31c46a583bb1d290a1e1438cb70a7e32e2143d4df2a7632ea132c54d1c0107fe006892480eb01d4327829880eb193c03a415f8a8e124c24a8296829b1adc36a8c7e81930fa406440d588c203520a1c2c70449027e0a68abf04ca21b42ef82a1013e13b40a68abf154a0994436927510e6209455493771556504c5538309157a1444649409f813e2ae41438abb0c82053455f8aa504ca21d441c89630286057c2d385c503262adc571943f154e504c172415f829a2afc132886d0bbe0a8404f8ab902861ba4552814d157e0994436927510e61ee455493771556504c55382cd02be0c9400f863b156d057e04f8ab902861ba4361871082870bec1438abb029a2afc132886d0bbe2af427b8375013e2ae443988250dda2aa4542800f154e51242d394432b01027e1438abb029a2afc132886d0bbe21cc97b809f157a1accb928aa8813f0bec04f850703fd027e17d86eb029a2afc1438abb04ca21b42ef92f706ea2a9443a932712c621cc1778aab0e32003c55386bb11362adc3608aa92836120c27084e509620f440a1815f013e5a8a172c2e515550bbe1438abb0c822a94172d72d15510a1e1728ae3029a2afc132886d0bbe0a1a172c2e51572324cac089b105f50b960a68abf04ca21b42ef8875264e4bdc1ba82c1025e19dc3fa8b6a85432b8c143d2fd155105360ff8013157a0a1c55d814d154e2a945429347156e58a455442878c662acc38b8543155e1944569812f0ad2119c15081890a7e157c2848ab0829b2a945f486d100fe50e40098abb157a190431186d515522a14a098ae311424bf4155824f110653ac5cc87a1257e20e455b85a7050e053476086370b021d64b7d426583fe0b9455d8ab305de2ab4132958085df4d7c2a186b90d662abc55b857b15790b963be807115790416375878f091a1b0c7fc816310750136026810485c3013420442b7809a1092046c04d0119003e026800e8507013414142b3809a0eaa157c04d05c90a66026843a83f701340fd4021809a008214bc04d07ad0a5602682e082f301340bc4293809a1a3a13dc04d0a1509de02685d284eb0134b9b426f809a1bca133c04d052d090e0268a0a80cf0134033423f809a247a11bc04d0d610176026805c845f01349564225809a263210ac04d2a69084e026897e841701344b84209809a25ba100c04d12cd07ae026896083cf013498c41e5809a256a0f1c04d12b107660268954831301344a74171809a252a0aac04d128902560268940806301340184085809a0212037c04d042901b688890ef0aaa443a035c6b30c3e1c74439882510ea20e499385630c7e16b421a8dff0dae59dcb4b806b012a19940ad84152c2221043c8827b03ca084a035d525041501a60b8886d102249d42b2404f8aee212a026c155009a0ed446e404d809a013c0e5806b00d201b4037965d07120c120bec03300fd055e3fd84f682ab065c413804d087d053632190ec826b52c4a0084b509c21b341964131a2f2067c89d41239bfa2fe2090cbdd17be16c45ec411da23206944f740c9a886104c979823f0dda1954b4f848d193a058404284632c7a032447b410d82e2393a082c6d112e21312074c58d1062212c06780e92cee0934bbe41018c72594a074c5630c7e1634417883d082a4c1a05bcd4f016e2bfa05cd6130e6902de0068b8c814b19643bc4095846608dc3334019802600640099293164a2b34317819106da22249418b0916a22d3402285ed15ed023638b8633065d02261df84db280d01fe044807f174d02260808beb156a2dc4044808d032202545be80b71712538405288750e2a2ed205bc0890556093c0808beb017207cc159826f0f3619ec5cb85df07024b42052c0890556093c35d94e12c4a09bc43a8be303e620e43608639280a064a04ac08902022fac5b8941317121aeca70887510e6258c3d080952d8a109c3dc825b0e32022455a88e90cb21074265863917c6226c0fe943f249a16d45f280a50b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x570a025c0ab0d0e1d0cb00808f0022089c11a822d2382484c02591a2811f022c8ba80df0a9a002488380ab2182052401b8047024a419c906814b0e921e1c0474125824a48340a5c3fd03e90496085808b22ea037c2a68009220e02ac8608149006e011c09295c08117483405590c10012441c0a59175032e03ec076855328fe022c0be414ba41a00248839175034a154c03f412581560922085d1750012069488340aba2ea08440c68061a2ea48340049107034a483c167814b005303b420180aa80130024133802900c258ec2af803280c300a4133800900c21a1c2af82ad2d8e05f2030c0290abe099c00488208053099c00491750052042caa68a172182018489b410b801245d40cb819f289a44da06fc0ed241900a60048a17069900260a8920f22ea056425f8551001248241ff84f515321e1c01480df241a03b4bea842728be5b1c0ef40dfa2ea0544907855102b212fc00492090052403407287a7241900268ba8151241e154425f80290012109c90680c182b203b4bea400983c2482c1d484df22ea054490781590aa212fc7c2832d0d9a13ec906840309ea20144038a9901821d8c3c3945f080645d407681590aa2403490884ad21821d0ca5f810b0012065c9da8124818354ec8ba8151241e1544b63807f20ce037c0f0920b09be00a43ab9471018244dc13c81c3052627420f0d20d097e00a40a8920f07f245d40ac855109ea20143f483db0b121324904880b0fde0f449578f8501da0a6423f82230b5e19749098471249505468ba815122ea48342a980ed03c21364905953b097e00a400c834d055a419cb6387ed1eed0ab60e09421049353543a1415182a20d020f0c4d924160fd40fa402980521144906855f08a60782014c2490052099c0194029849245d4014917500fe067c0a29136849345d412482ad241e154403f96c70356067c90391370bd2112a124c24904cf00a48ba4249832e12fc1249175055a483c906845704ce419c0e08686855b1364905845324190926124805684cf03b420188a484935534a108f850da2483422984572416419c29481c7123108462a89211094a483a0fad209094248420f0c3eb241504968ba803702b24d848f7917502b20784198812482f30554b564177801a28b207ac33b2ab60c2a059c3cd0166028cb8440b3a6aa03d436683cd01661a9425c84130c1218e4a9f841d0bca145c04296b501e2119a059c17902ee020403c93550c721b341e6953f03ea179413380f50a2e02ca0fad70927e6159a0bcc177010203d431c86cd079a54fc982935524ba23ac2b385e52aea0a820bbc0f50c721b341e6953f26aa4974b5a94d502ee23acb4883270ace009c05884eb2aea56d42314177879a18e49aa96b529aa497410181f512660f3431c93550d9a54fcb5a80f5010a02bc0bc870902ed07d61e686392d6a53549aa8933079a18e4b5a925d040603d4366953f26aa0214aa280af02f202540bb86fd05f20e8a0bbc6392d6a028c08040f5879a497431c86cd2a7e5ad40fa817726aa084407a8303060e0e8a108d4d51c66118a0fac079025207d40584135891a04d2095c24903cd042e076879e817b01fc05d807f017a27ec00c40bda84206ba00ccb09007a2d44320801916365cb45664019904200543758acd00320ab4246854715ee02f40859575076611645a683cd0a59042e05e80150dd612342a387190d86042a05ec0150dd612342a387190d86086441d812b275a41f200acacd1612064415686b3007a2d4400a8ae328262bdc195925b10e62094a2496970b4e2d3c15b9443104100565848191055a1acc01e8b510e3202f45a7821105ae54cc00a837f2e3508461568af71332496a01ecc4f002a00f4584848d05ce2b8c2ba8305169e084417786eb0d8623142a3878f05961702177c2ad03221acc3e4852110fe169c2d5873d26be0bba182c015007a2c241738575091a1b84376886115ee0c144409331104a0c640c8944b2a420c2218cc5c90f1d0c1600a8b090aea2b8c5a087c90a8606448548b2c85cf00f403f876d019e2f1201ec01509320644375807f0d261b0c24687bd118a218c3c7803d119a50a409c85d902860b9c4fc42ef868a2c92172c52d09690ade5e2855f09fa2ca20abc37b0556055a156c01916a90a66076845326c908f611e8b3f162e0a6459b86b92ee22c1214cc29916762c5c15685d1114d0ab6318881926a22b8a14cc641162e2b24b968b0480431be4010424f8c3a24b211ed7cd00262cf2110c0c92a3d086624882df0989013e20e856e808b01142eb8b86808b15142e7404396a6010c396804304324d1c1b6873111122d4c0098683006601141108b39009e14dc73a404f806614dc2fb8b331ce2003416b85b1009e540a110c5371ce501165a980430a6600ca021c889268e004c10c836d0e622d4c11e829905ca010c299836d0712550c44480130bba2d4c4e682ad0442011467e88351b4e0e048e340459112004c5a989cd0d060db43988b39008a093c63d8da50556130a127c8ef185235dc0c9824f0832211a022cb530c8215841b68731180e32a466680450832326416b93eb0aee09343a640438086365c63689cd1d1e3a34b148d4711de5cc2021c043106a36742d588ef19e6598c14bc00d168d010e1c486f900421a0c59c85b1008638946cd93632a060e044258cf10fce) (ReplayFast.packedGroup 6 0x1ce2095c9b117e5042e006823a805f00bcac44109801a054207fc07b0bdd03860dd809e81a34a749d6810906c502360e780bb00fd00fe31a8448800b00fc00282c1011a57fc025408d81c200fc04682c5058e03440b2898908c60d5a068c0d1000a5af2070c2e1011900fe046800d287200fc2a682af002d00fe04682c5058e001401f8393072e034400697b101c2042c4b281c108c603fa085d6bd020e0a32070c03f0726001402581ce81a300fc1c9960129aa073c00280a30aba0d5a046c06f000a156c930819105820b1c01f8393072e0234368943906d6038409480d104a64f4c2f5812b04810346068807e81c3500400b872c811b49842ad800d00fe16fc02b872d06ae15e409a403fa422001600280e1007e153404685b701ff01dc9ad408d8ef600fe070803f011a077c03f817d0a5a0034246814900ee1b4418d818880ef140c27f8188800b03fcb368441087a0b1c9f994d52c0200fc00681cf0da20e4c1ca8077061a5be4353800481ff028c070808d01fe0d5a070d439001a03840859439001a05ac1b6803f03ad03860b59439001a00fc070813305a905aea1c803f02d6010c96f966d02ed05ae01f82852872003401f82810217028c1ab403f811a00fc00684a50abe042a01fd439011a00fc07f84a502171dec03f40ff8abe0abc0fd829a807f00fc38080ff0a9a157c157825281ff50e408584a5007e0b04163816b10be073c256852d0c6a03fa0b5c2c700de5354b3693f3087a073c002877b07260e54b748190821702343008609025206244ba817d12f619ba01fd601094a157c01f87170a5a12b404d403f894a157cb0082c1058e042cb6e813f2bfe57ac0069439007d042e252855f020e023416081e100fe05f4006848d029212bca1c818907c2042c1928395072e0bdc0e881e70a52311c2f5846b23fe419422d837682170234252855f03c201fc006817d058201bc0c8814903120b1c0859439095a041cb00816b054e07b41c9836b188e17ac055866d000a112412681d883db12942af806f0322052416282c7073a162cb74893b09c5079e1c484a50abe58040e8815d031200841de852c83c312943bd408d85820b1c0cb808d01a350842df4099abfe06fa046c08d032e0b04b0095ff037e0e4c3a1408d832e02344a69421011a02ec1c98686811b077c0cb82c1058e55ac0688869004e009404c808d0a5a159c01f820d1915077e170855e83b306442b885eb08ca242c9cd887510da1e8493a967b06a630ea0eac2c5058e0cf40f3866e833f01bc1d0418d831a39542978e4a831b14d41a840b98d9615341a7827f2a5901163968bcb008a0fb40c695051ced01165e58045031a0a7a022cbcb0e5a010c00994f91bae39d41b8837d01725c04022418d8e5a07ec2ae40b9817215142a48c6081732dbc29f8b6c80e70dac004401f8a4a0064299801f033e06342928b1915961c645e2892502da1234375850108e22d0c2a383c903aa054200fc525003222f4292801900e61b840cf862d003e2b8c2ba92fd110621fc41c873d2736496433e86b324922d245ad841b26aa2cc42d380b3032602e200fc19f0c5a149400c818d0e8e07645a486b328261c740a8887306560b343dc814b003e07cc92e8b4283b314940b7419f8a4a00642958d02831b14ac0c685251a0600620c6c5f90a4a23020a8caf502a205be299801882db4d3405940c987d20324271415195ea14fca9d8af2826f1dec00c413386da060205ec2a9017904961b9800881f70cfc03783a300de19dc1b580fb04f201bc19f842081f70dac00980fb024a2c0458888ff158904962d385c90ba2004c48d88fb0faa4cac993887911aa16645b040fb80260f8c00b806f067e0e841ba85c90ba20dac07d87a525b621b409281b50e4504962e485a7024a235429b8e82824b20bc92a88fb2ded03ee13c85c9024a19341f1833f00de03ec418888107420dd40f6412587c60dac19f806f0026005c21040fb8b9217442d3836b00de03ec29980131b4103ee0da801104fa1c8c0e9886d0dba213c2ef85e081db01bc1b58afc80df01bc09b800d058e0b14092801902661dea037c0ed01f601bc16382c5024a004c099815080df0b14349816d00de0b1c092828b26b503ee16282c7025204cc07d416d858e0b1409982c7058a049403781538ef600ca0a8c40f05c903062aa80c08237046c85f410b8d9a042a0a5c6b711190526281848e82871c6410c405d82aa017209dd2e700fd04de16382c5024a01bc39641338a2a145c042412583b2157a076c397001101be37582c7058a09ec092834704de1a64160806f2ea64a342ec8395072e43cc159874f0d9612fc22a836122421bc42f5920122da480c8d091bf240a0564076803904620124ae84125858e0b1413d8713044a578416097170bb219b433580930dd643cc159874f0d961a4c80887a9026e04e426681250c2e119c1ab4125800a07c40b883ac82170f2c13b96f881f7050c38940df82a60ad2055d1f5242e1bd490e408f827605bc0b68dea81170a7c14d40638daa0dec39f96d280c314ccbcf404ba9aa2c9a004c009241e012c2a8917480970184004c009220e02ac86080fb011615348ba80df021651fc031804b2415018e04580ab241a1d0c0478063021645d406f854d0012441c86080fb0292114c26888e30266419c3b8945f0fde)) (q (ReplayFast.packedGroup 6 0x2d2a118c013162108be0098b3e845b004c5b2422b80262342113c01317c108960098daa8447004c659421d802637da10cc01317e9084e0098db48423004c685420d802634020fac01317f107c60098e8683df004c75141ed80262e3a0f4c0131779079e0098dc683cb004c60741d980262dda0ebc013190107560098c44836f004c5f841ab802614b2098c131035606dc89141bd802654ec29641b580261af20d3c0132ce906961b580528343012c10e4017837a005c43f873d0349005e0d084111852069c6138543184626c461686dd17fe5c34b698b690c92005c56241a1802630cc0d38c2f082230a44818907036a30946138543184619640d08c2d00d61b2c61841a58026069461941a184424bcc1f481a0837b30940dac53f184d069e0098c27082230a461981a71846157c276877d18621b5429f8c25046e084c0da85e6834f150c61341a5a8d24e6ca2c944f29d20af46188c2129fa30ba00bc01706d6003200bc49d158a004c2a6800d05ae598c61380170a86308c1c4839f01ea157c47088290d7e11120cec01317c22e940bbc5f91729004e691801282d7069c19c416982c215ca0b2c5630c8e5caa022c1970a921514022415d82ba152c2608e5882bb12045f04121811e1acc30f871d10da177c27b837510e620943dc88750f421fdc32e809f02ba0e145ca9413170e51240a585a7024207cc081960f16de2ecc1d980a7123a59ec331843282bb023c359861f0e3a21b42ef8ba5110a2e52047c263011e02dc0398641011e02dc5f48bfb17562dd40ce80e2811f0b8c04f808f17bd003e1c497b1062e003c19d86bf1811055e0de81ab21dd054ea54855e8277003400c40fd82ce1c244da4083867e00349db401f8026007c2964043878605e2009c0130086003404140e987060df46af404382ba010c07480fd00b201fc2998ba481fb03bc074c0e90a7608ec6cb40e98086057402c853b2e7d004e021801306e21cc4074815301fa14cc09d40fd82ae057402c943901f9055e0ae8059010614cc0ab8b950b22309a0abc15d010614cc1b8873100b2188423a8641184e029c0ab8ca7071602d4804415382ba03a402c83710e6250e46d3864102ba242c02c835f010503a61b88731287203a46de8de31be60d0c6b38621091a5b0c0ae8de30daa08840e985ad11de0a1c0a9823a81d350e41b8873103de14cc0ae86d5002611ec6dd84750c42059444192d10a7611f44c18375174a077432c80e903a50596310864102ba004c41c8eaf0b4e16c42d6832103a610c4a2184172f41020e0218d230032004c04141538716054a0aec01302ba348c491415d8026348c0c8815d001a35620aec3710011054e32c80e88277167c7144133832230a402c8c3a8217467c8d686f5236103b6304974c812b260c14840838a66161a03dcd9900f63634299953b1b4501ee29f8d9880a704ec02980150e4a042c0b440538276157c16b80150cee014c392836725621b3ca97807b0106193c2e586752422021431a964701ee02540998310812b0b5c3688719093e13142ca979702d5020e09d80ed05ae00543928367256219dc36887190bc610349088083093e162c26284e30ddd020e16b815d062101ee09d82d7002a1c941b392b10cee1b3c31882770cea4e342b5899d01ee024403d830d0622080c2be809503ee0bd203dc2d7002a1c941b381650fb9014e041807b00a61fe209dc2d7002a054c39283672562041c09d81c5263505aea09899c82770b5c00a81530e4a0d9c9588bf7094a04ec0b2c0150e4a0e249584053810a08bc029413b8aba08ac09d4153802a111c07682d70e4a4ac433b86cf0da21c6418687f902ce02140a982a309a65e5c1c4835682a70b5c00a86770e4a0d9c95886d10e320e240a9855d092e4ba4a6384c482bb254c08f4153802a1c9495882d70cee1fe4223830d02ce02141b394130d9e1574bcb8525133a591c07b401582ba03b4002815302ca157c3bd801482a705ac1ce815d2f62508416b830b000a0b1ca09815306ce560c070416b858e057416b82750b720e54302860d08aa50640ea840d020e019a0aec2d7061a0c442dc833d02a70a540f44135867a0cec0424133918e0b92085c2d706ce4ac42f4815d1209019e30b826104be019a01cc55f02a500de64d8018805f00dc01a810b035a3f3409980370072042c85281ad005e15f409a80351f9a260433b8176805f04d401b80390216429401a8fcd035a0c4c856816b130200bc0bb832d21ae168413690d082d700d401b810b1f9a04cc0d64135806a00dc0858fcd035a04cc09a816b02ef00dc01c810b214a06b453588c714b105ae09a80370072042c85281ad007650e453b95dd0afa19da09ac035006e042c7e681ad2cda04ce22090d48217006408580350266015c7e8800d00fe06947f3410b8266042c00c4133807200ec09591a9095a46ba095c3070011042e02b800d00fe53540dd40cda5ce157403f40a5a8422932047c10b001a02dc0528181011e0334293914a819b003405b810b024a02960218b7517f6504443685df0a7e2f4c43988750a862f1c5ce92fd16fe0e1cb2b80a50c8e04aa052c62d0d7614fc5e980a50abe141428481e2814b2f1c32c825b070e4c9c5e988f511f2029414e80cd041e07941108bf30ac6506c42796f10916122428f83fb07aa21043f5825504a2) (q (ReplayFast.packedGroup 6 0x283c37693d9098900ee01d9399017e01bc00681090eaa22ac586403b891a0f3492e803b00921bac17e95748093012492e9355048a0f3436685e502561f8a024c03b24ba123437682f9001100ee9cc83cd0c7200ec2ac873512ea12ea01dc0770d3612349aa925d0c721b34948803b122e283c270403b897e49749aa8245079a1bc4280957505d604a41818307010a3da47bd8f811ea2036c01d815b07fe01242434077897e0f3421380b307d216247cd83d91f2101be13c80c903ea01bc3be87350abe1414284829300de003c03b40c98a8a07ba03bc00d045901be0f8853f03dd010e0219556807b0014079963f05ae0322002c00503be010200ac0f30739001600a9211000a00f200ac0f3002a01bc16288a2807b157c00f4015802a001401e8077011d00f60ef8005003e498401e40f387260022072c1970b7d03862a6953b0305032607a82c8815b03f404ac39d011b01041d0405babfe0e7a02ac1c104ad0106020805b00aa1f5a020c055008200144924041811a016c04a83970726074414781cd2c025ef40cb800d05c60dac58e8041259603e40ed909b22ba08a4056408d80aa016c0468a170ef5023602d808d02c21dea046c393039e015404681412a9a043c06486bf137607fa064c0550726073c3ec88e0811b03cc02d805505820624a7f8651042e1dea02dc05500660e4c03f8131028a055a02ac05b07260154046813100fd023602d8019000a0232055c2850d66074c36a88152e79023602d83971ff206440558393019212ec1428055011a0a9c00c94d50366051c37a8641136503261b5813a8157016c1c983970a02008c0c8807709fe140c11b82590d661b5467e8c7d0c9a18b450e962080b7016c05582890ef502ae0028077003e498204ac01f25cd016e973839300b6007c0e794d503c229f202dc05b00aa0e5c7fc809500461cd400f800d06d614cc17640958ef6015202dd601072e0e4c002805b003e025438280e0812b0b04af580c9251a065c00284bf062a444c8c4902301ca27b202dc00500b604e40c484ff026d016e16382c12dba00141c981bf013d015602d8393012a015403f8257037d01560e08054812b58041c98397103e055c03f81d101e65ef40c88019001a0dac0a484bb051a008c093947b09c6044c4d6405b800a006202ac393011a58041cb80190066001400681392f620f8c0c884bb004600a40c8828500320014a2c8873104a0a9c25d836500aa12fc04681bd298202ac02d85a70561016e0c882850d6600bc0999355113a4e8c04a95570ae2039436d810b2a3a22fc0fc818500b502ae2468191044249b410481d31b4a0de40554289804602fa13bc0a7013d053e326812384ee048c13382630702022c0da81d904921b5439b88810f724cc403981ed029e1d7c10c96b7036d09de0918005013d048e13382630702022c0da82490daa07d409192d100222204412827700e607b213bc32b061213b42af807f05120e543a0408b8116083e03f8533044d022e10785070115083e2af8276834f083c97981a6832707b435b86cd26aa497431c83cd2a7e20dc2d385c711d60764b2596910d4a1a7c27c81930b4a099a14ec71905ae11c4090427d86ae54ec1ee415782ae0f9212bc097260108f60c1853f1591061620383ff28e9023e047823c822726ec53e81130309023e3e1808f054a09f436f875511fe2b8c160829d0cee1acc2d3925910e620942c28256854b09f43e185cd0eaa190415280e2853b062c1f9427d8a7e08d212fc0190a6608d20c5c18b047a08461f1812483171df4047c5370031006e15381750cba097c606861f15aa006c047818b001a0e2418b418b84fa310a00dc545003505d6004818b0422062c311836b15c62c3c130845d016e19040ba4211961e5d6c58f418b8cba062c047821105560a72108c65d0316023c108831d1961062e006818b055632c4320972d00e60a1a0c5c009053e00341b5893700220e5c90d82af2cfa062a157ca91259612940b3874103210a7e1c98010853b00240088393013204c2128c6d10111011659e8251008a2f4a128c251053a377c2fc8d92853b0034128829f10fe1cf414e429faee6504c674429da8d231a214dc2db05b2082c1d4823e85331adc36d962d106e06da047c08f0e6909660f183a083cf4edcbb393b481d3357c21581e704b2074c0748dbf05860a7a12cc29d13620a62074c0e91b8a0a6c21540e984b2370c0f38c1d01d20e0414340e983ce0a7460e80e917420abc0e981dd0a1a14dc0c18b12855f079c156c6b329c65c8cb8d425983ce30d431686b3053a1b8415685a70b8617540e9864711de0a1c160825917420e0cb10425987160962156c45f05390a7e14d8dc4853b36dc2a18dba853717ec365850c853317ec286425d8a0249820c6c18d0a79059e292854d037a060a0acc41302ce0212014d23d24c212fc0cb918902b200a491c415daa6206aa050c25d0141004e009815c8117004c045412580260492091c01302450a5600986568527004c6d94291802611a2028c01300a10a2e00983ee850b004c232427f802621f213dc0132f1509e60098b5884ef004c85542758026341a137c0131add09b60098bd484cf004c5c0426380262e7a130c01316cd097e0098c9084ab004c736425180263a22124c01317f509060098e04846f004c75b42358026) (ReplayFast.packedGroup 6 0x2e62027c04f043a5cb4112404f8efa075a00dc389071603cc1ba801a8093004c1c4838b01e60dd4021801b8022006c32084f710fe1cf40248059002e0aac071805080930a1c155807103a9010e0098389071603cc1ba801107c6190402182ab050e5d6c07182228087005c370953910fe495415f862511f60792009c0cd00860a0c00940438092004c0218176809308ec024804f00262e94a098b7b01f60a74396404f809208ec5d28b9517be004ca098b7b25fa21fc39e86b324b22dba024c04904760672024c07f009214e413e40498542004c024941101de21cc412887512c6013c11d8b6f17b6510c1f485a7287e51245ec92f117bd013e03f80130092027ca08886d0bbe03bc97e887512c621cc38c858928464bdc241837504760204b2b8b6f04b6196402786eb00ee226c5ec86c109620b7c0b8805d0ade06ac922817f009501de002817b0a025954aa8404f8026504443685df25fa020497b83750b1201dc6ac800502f60b0c11c9655031a2f62024c23b170d004e009808b0369004e0248005002607a41a58263016607b413d804f036e04b49aa83550431013e02480b303da0d2c13d8263002607a40278883264e022c12480db000a58bc10c80f9016d02ce131801303d201240278881104a022c12480db000a51242d39355036e16ac10c80f90165013e06d92fd04ce013c13e8543044d012600981e904c6083c04582490a4a01240f680b52a720dd408181d92c5206da05ac1ed06561adc3708883110220e441296972c5a0a6410c81b7091a064a024c01303d2083c292808b04920d2c13186e105ae09ec1b5804907025b4c12781b6808714cc03f4013844e010c2138013070e02d404f81d9014e034a009c01304c6099c1c086e12da6220c95f80c9034e210c0ec40d3837a408a064c0c90832089a064c0c9036e189c2138263024617f430281d9025e0dd41c093eb04ce07b4069816303fa517c13b8ff4825f048c0ec85fd019206dc2b080050696098c370924904ce09ec1c3826902c5048e097814f04cd032600280c9025a04bc13a8122808714fc1364025808600920c6d5f5004906260d28024817302e4012403f807e00920c2c19f0049014e029802481f703ec012407580ea0092080c65d020104be097802482f721bc012405780ae0092002c005004905e639280248147028c012416dadaa00920b1c76d0049056e367802482b312f4012415589de00920a3c44700490516178802482871974414413b9b9e009209cc65d051d04c6b978024825b5adc012412b8ace0092094d5e1004900de01b802482431974a5541178afe0092089d38d00490446469802482174ccc01241098d26009207fc5c9004903f6328802481f3193c01240db8c6a0092064c631004902fe32e85dc816f19d401240b38ce6009204ec6770049021635986bb016d010e0d2800c807b34249f5809d06d61be40109543062e00f499292110356185c302836b1aba010ca7284ad04d5020629d853316f501de29d8533024101be12380fe807b0dac01e4057800a2bf201bc005074100b61258158804b00b42a28024805b015c01680e1006d00b6016803680af009401b853f2a762f4201bc0bf00ae00da007c50309fe003a02bc07300ae1cd403b84ba80af015c040848d0dd6151c03780771be617e46d34081817e00de006803680ef14cc0124057804a01dc02b807e80ef0994019402580ee3a3c012826480ef009423c854d004a060c5a340259b3a021439a806f00ee353435d808117ba12341c1802510e621b499888250bbe0aec18492f7025a13b4ba48e9a810b1404042855f1d1d0216040853b17b901de0408bdd00ee1234037854728261b4c3758cf30e6a5c34359887f0e7a0092040c077091a367403786e118e618b414b854710c2504c37587bb19e61cd41c08c7880ef37a46ce85f900dd019e2518088804b01bc9cd871f1d2e18ac0128e2680af14bc5e84015802a0e8a01dd53b011d00b6a9d846c804b00b40b6802d26aa4974122803b0bca195420e802502221c64092403b805a4d542e380b2805b00ec3384025a4ba04ac0128049005a015c21e94d500ce573c05940678092149401d818c80af497410183cd0c721b342c7817901360b6c24884fb022d012692e820300ae2c84248804880af49741018127009305549cb402d879a4d54016812b24b900b636985a700de07dc27686fd06de1cd2012d25d040600ec9aa83cd0c721c64012934d02da0fc401686fd28f6055403384cb2826196a016c36b24ba080c012934d00764d540b683f10d9a050c11f83cd02aa151c31c81eb01221134292818c804b1c6401d93550c7201242e380250b2a4a9c2c985470402132a012c03b26aa0f34366836b00ae00b40128143024e51ec1218f090a4a03f202bd25d079a00ec101836b05ae019c11f836702f611e2024c2d724ba080c9aa8245079a1794507840d28f605e4033823f01225eba01dd25d26aa09141e686390d9a00ec38c804905ae080c43084710166179450789170fc651ec033823f060e05e40488366809300ec38c848d26aa0f3436680490dd655d49a6854102c621c2024c03b091a49749aa8245079a1b3402484b900ae1bb410285e480af0f3424686cd009212e402b871926aa4e9c0a184c50f46020416e81010b260172024c719091a49749aa82450d9a)))) (q (q (ReplayFast.packedGroup 6 0xe82032c6a10d4e14040b4406380b2012202ec09f00250166027805906b2049400d819727f9016602c800d067e023402740598026006409283e30e59013e027800d067e0052027c07d011100be0c8828503220174a2c886d24ea20440318059009e004c017890b13420194034892104360e2c033885b111e001412680cf02b101760c886b3005e03a49af88750c56272c027817d091a12fc0098de30a86373411081d3078a4be40b280fd06ea0934002926b0bd5013e0178197009e064402489d5071a242c09980a71fce06a47de404f832e060401781ab034100be0c882850d6600bc6b38de30a8a004c0be804f2e360ab42a185eb03a607746e6404f832200bc6f1854502fa004c6b380052d8605b40a2942d00ca169c477804e805f00bc02e837500d30644142892100d25162017c191050a00bc30182a90bd62484033c0330a86016444789a50cb207740358da480bb0644142805d28b221b4408927500ce160c4904067832217ac0b6888f00b2086a02ec1810179016e3bd84a525cd00ee0038743008200ec00d80ac80ab0bfca5d404f8156369416981d2808b00143a9899f000e02c4043829f0c9601dc3d687b507ee417a01dca95013900de00c8012805b0e1c00c4021800e55ac06c811b021606aa00cc02100ce065c016804100320e72016c0670b2e065c00c80668043065c01d8066803f01541ba807106ea00dc0108d0906c60b7c016801f002500b61ba8197033204f49da804480430dd401b802d0042016a016c02d00260086003800d00420dd401e402d80420dd40cb81b9276e0252010c55f06ea0084024802d00ba00dc027812100dd013e0098375037e004ca5495ff12da068c4df402d8042017401b8375000a0e842af809d0092004c01694b9009e27943b380f680430084039c36b003d00862a6837500421be4003800d0306057c039800d0da215340c184fd02ce0ebc2714073ab7a157a02ec54d06ea015402e8007001a08540c1405d80aa00dc1ba805d0d1a1b9202ac37506d6001c0068013009206fc009805502ad01be0098099074101160a18398806f00dc1ba804500de504c1ba8041012a4c2c1ba80072c0203443a1406f806e01bc009825b06ea02540f3815680df00dc1ba80490efa01ba022c045009101be01b941304b6157c2cb806f145d0116009803b82a6055a01bd413003f00340034019a76e055a003c007003208d4a9d853f045d006612f8007800e006417d40078032249400380190ffd001e0038019011e0e2401b83250efa062404280c30c5a028443988250076007c5a4403b800e00640478389031218b43be80a110e6209401b8325010a030c29f8045003f161437d401980e6007c583803b02a202943658018814b001c5a48acb24b621cc3dc88250ebe052ca248b4303e6169c0c6403b800e062200fc18b0b0d001e01d89250076023c003838905f5001e00480a515c6191401d808f0166030c13f80a9003e0a9c1b58151017602d42af8ae503920e5c05b916b1fce0ccc05f80070aba12848be40bfa30602de01d808f0166029400f80b50abe1ffc5718645018609fc05482a706d6054405d84ed032e1adc05b866910962124412873d0f3a1bdc45f80a104e609c42dd822b1cd502de0528ae30c8a00ec04780b3018609fc054801f054e0dac0a880bb0abe0e5c2a6855d094212940d68aa3016d02ee35b859a816f00ec05d853f045e22bc05b40bb846a22d405bc9f3136502d601d82fa803f029401d854d003e0bea059c03b05f600ec04780a501661534004855f074e146c28c801f01ae28941cb81390196031c4fa83c101be0b4450b83690c1a185c06a40a5816600ec17d80a50e0d02ce01d8b28803f2b8c01d8011055608f456540198032007c12e403b807602cc3be80b48167084401dc03b00e714cca9d8018807700ec0598b491596190405b80732a760544583814d0aea0ab45e281dd168902de00980b316921acc1e9403b8eaa11dc01d816e816b1c6400f8104816754ec12f40a982ea2b52052c08f100605040b0855e8143021438f409f832e02940d040898302012203bc23302d5019e0cb80498026307c044855f002601240cd80130092019c4a6404980ee5084024407780ee54ec0444077a9aa004c04f80a1036201dc00980890abe0e442ae81fb023a29f40a882310656144413040a18112501c2af409f80262a8404482510abd022605a80a9013e012405b80892842004c05980bb0e5a06ac09286d1091a3fdc291815d063e0a6c050838e816f022400980b3033604dc34f8089015204943688049284205741a440b380920224a1094d514fa04da044c0a9024a1b44024809f011102a63968357016602d400f809f0092019c0d59421002602a42468221043e02ec08883911ff21dec05f89bd1cd102d6546801281671cb40f58013299e012404f9421002a4ed408784ab016609ac2a3825110c251ec08f95bb29624d540d540b386ce5d649f98281189d027e30986090e3201244ba81731e4a1cb41ab84bf08a2118426c8f291e32030421381ab1f5d022e04a80f30b2d020694e859680ff039c0758fe680ef06bc0e6801280e300141cf405d837e004a027c11301b1012655080128037004c024838907160dd4320801b0efa00cc027805d002e30ec21c8c0680bb187c32080e3050e359c15586e1107e) (q (ReplayFast.packedGroup 5 0xe600683e30071006e00d8286807700ec01e4029801203ec014802e807b016c106403b80120e2c067818504aa14e40174031801a0024018821301f606141c582228063003c256800d0e02129401e8031007500f601180090716033c0c297851b0900ee0048cb10252061408b8cad06ea4b6403d4031801203ec01d802e8047003438081cf14c20dd41c583e3005e008c0188029007714cc6cf4029805217e497e887f0e7a51a4621402980520902018ca61006200341f1800d0e0200bc004800f03560a440888531052900c653081cf06ea0e2c007800d0e0200241f18023005e00c435992ff035604440304031801a0f8c38086d52da621fc39e945904de00a6299828a8047003438083e300a20a1c00d945910da204493a85831ba9006e2fc8cb0801f006caa6800f0091006e011804b001a049c0148a410035008e0099421034100662a681828013008c004801900260124974962b020e00c404b81ba8013006400494212a9a059c2ab401980120064044854d2a76094a00fc1250da2078c12c8135018a21640e78c0901da045200cc0090abe153400f8019001a060c03997b107120b5c07a833d0a0a0e7caa292ca803300240098049003200b40a98359037603940788742804700242a681832a76002200dca4d18364842007c04b03950026007801b0092008c1ac80088047006c0098019001d006e0078197001a006c01e400f801e0124020802f024a016c0218a7c801f0224020802f0ef6008c02781c5012e065c020802f024a003c25287330356563c04a897506760cf4026800f008200ec7b0843d138213fc3818e408047013c04b81250da20104017800f019e016425289750e6653040d584a12b1e082c026935b09fe008c3768101023e0c42027c00f29821ccc0cb812500b21294027803b8e86008c01d405980821dec017404f8122006c0c7400f80b20034020804f25ce00bc0078032809f498402e8059001a065c0278041005e580400d831680bb01640068041242201741b5802e80bb49849088059004600cc02d96bc80b3484402c8013009e3224b5e81bb02ae041c0c34059809e004ca6a9211037e20b40dd404f80ba2c9c0068043832e01a2020c063032e00340208033067e010a020c48d00de0104031806b00ce003436886eb12ea1312020c04f00b2018c0358067001a1b4437584c5035601040cb801b2cfa05243c785470c2a182404d83c7095a081c02f406f80ce018c00686d100d61bac7d784c480d701ac0278063001a0c040198197008501ae035805914f9010e021809480d7018c006819700b201a6a6a801b039d019e031800d032e013c17980410036) (ReplayFast.packedGroup 4 0x4a000c00f14fa0124000800f149900060048003017206ac00880030012001404e80ff0002003419f800f030a0e2c17483e30212056c07d86d105c6065ca6a86f10046110409583f100161a84356809300ca0ec402685f3015e0114467400b8012000c00683e3000a027409d833f001e53541878a75004e00ac05880790282072a001c0310aba00c4004855f09da001404e85a70a9a00a4a6a8011001e012405181cb039e065c00680730032058426d83eb06ea0e2c1c884d5037a0ba406d84410262284403a86090c7a0be40018017279a12a400e94b500160ff41fa85f4802f1a0c00b40318052535400480050022003c02480a30396065c039802f013a1dec4678a4d0aa6104c4c383eb094212fc06e4029801e29f2011c009000a05e2008c687001f00442af84a5001d005e1ef829512fa005c1b78dd3021a399200bc295002e038c6b04011809200340088701067e006e02d802e8023008ca6a802900360464018945910ee1dfc0ca800f094a06cc01a800f094a006c00687010de200bc0188015060e008c00484f109e600144d78095002201fc97681c70572011c0364031801a1c0400d86f1005e003c2528551036500a600d800d0e021bc401785330521006e011800d0e02003c2528031005200ec01c802f0036033c2fc85391ba5))) (q (ReplayFast.packedGroup 3 0x2540e1838b038a17cc1748852802b004c0088003001e00240028975000200240ad809d25ce06ac2508497007e0244a4f80b109ba0a8a009c77b002300340018125005e0f8c019400f80020044b2387430012049402b800e80230024002839f0012000400681c50222049402b8003130600ba007c00300350036000818100170024000803706b2014c00980030016022c0169759276e4efcb5d400b8016000401b83590026000c04580832d75002e0048001006e0d6402983750026000c09f8081005a0082001c00101c2004c0a9815701c20224000855f00124ff40298003027e0274a4780148007038400081532d76) (q (ReplayFast.packedGroup 1 0x340078009000a1b4400094c112ea00540018391067a0bcc04e814725ce134c00f84a102aa0152001c003024a0044006819700120014000805b013a) (ReplayFast.packedGroup 0 0xe000400480250015000600981250022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34171 : (runProg 6 (evenMask 217) (s34171,get4 s34171 0) p34171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h46 h47 h63 h64 h78 h80 h86 h91 h96 h104 h106 h109 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s34171 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,Z6830,(R u1 Z4 1)⟩,⟨Z888,Z4498,(R (R Z7735 u30 30) u104 104),Z888⟩,⟨(R u4 Z1834 4),(R Z5059 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z5581,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3883,(R (R Z7052 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1135,Z4677,Z1135,Z1135⟩,⟨Z2056,(R Z5176 u86 86),Z2056,Z2056⟩,⟨(R u57 Z2918 57),Z5800,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4126 u86 86),(R Z7244 u46 46),(R u1 Z401 1)⟩,⟨Z1326,(R (R Z4799 u78 78) u91 91),Z1326,Z1326⟩,⟨(R u106 Z2271 106),Z5296,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3088,Z6150,Z3088,Z3088⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4291,(R (R (R Z7475 u46 46) u80 80) u104 104),(R (R Z648 u78 78) u109 109)⟩,⟨(R u63 Z1571 63),Z4935,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2608,(R (R Z5456 u91 91) u109 109),Z2608,Z2608⟩,⟨Z3458,(R Z6552 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3775,(R Z6879 u46 46),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),Z4538,(R (R Z7802 u64 64) u128 128),(R Z969 u91 91)⟩,⟨(R u117 Z1907 117),(R (R Z5090 u86 86) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2756 53),(R Z5680 u109 109),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,(R Z3988 u78 78),Z7087,Z225⟩,⟨Z1179,Z4721,Z1179,Z1179⟩,⟨(R u106 Z2173 106),(R Z5210 u91 91),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2938 121),(R Z5832 u109 109),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4166 u86 86),(R (R Z7303 u46 46) u80 80),(R Z462 u42 42)⟩,⟨Z1365,(R Z4838 u78 78),Z1365,Z1365⟩,⟨(R u47 Z2308 47),Z5334,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),Z6266,(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z710,(R Z4341 u91 91),(R Z7522 u30 30),Z710⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z4967,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2662,(R (R Z5486 u91 91) u109 109),Z2662,Z2662⟩,⟨Z3531,(R (R (R Z6669 u64 64) u104 104) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R (R Z6931 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z4616,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1968,(R Z5111 u86 86),Z1968,Z1968⟩,⟨(R u63 (R u53 Z2808 53) 63),Z5702,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨Z306,(R Z4029 u78 78),(R (R (R Z7136 u30 30) u64 64) u128 128),Z306⟩,⟨(R u96 Z1217 96),(R (R Z4751 u78 78) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u47 Z2190 47),Z5231,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z2974 121),Z5864,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4210,(R Z7377 u104 104),(R Z543 u91 91)⟩,⟨Z1435,(R (R Z4876 u78 78) u109 109),Z1435,Z1435⟩,⟨(R u47 Z2414 47),Z5386,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3337,Z6350,Z3337,Z3337⟩⟩,⟨⟨Z742,Z4386,(R (R (R Z7596 u30 30) u64 64) u128 128),Z742⟩,⟨(R u106 Z1743 106),(R Z5004 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2692,Z5527,Z2692,Z2692⟩,⟨Z3574,Z6736,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3859,(R Z6986 u104 104),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),Z4650,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5157 u86 86) u109 109),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2866,Z5735,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z340 4),(R Z4090 u109 109),(R Z7184 u46 46),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),(R Z4775 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u111 111),Z5278,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6030,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u68 Z581 68),Z4246,(R (R Z7428 u80 80) u104 104),(R u68 Z581 68)⟩,⟨Z1495,(R Z4896 u78 78),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5420 u91 91),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,Z6486,Z3412,Z3412⟩⟩,⟨⟨(R Z784 u32 32),Z4411,(R (R Z7672 u64 64) u128 128),(R Z784 u32 32)⟩,⟨Z1799,(R Z5034 u109 109),Z1799,Z1799⟩,⟨Z2715,Z5557,Z2715,Z2715⟩,⟨Z3633,(R (R Z6783 u30 30) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3727,(R (R Z6842 u30 30) u104 104),(R u1 Z9 1)⟩,⟨Z914,Z4517,(R (R (R Z7747 u30 30) u64 64) u128 128),Z914⟩,⟨(R u68 Z1848 68),(R Z5067 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),(R Z5655 u109 109),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3910,(R Z7062 u104 104),(R u1 Z176 1)⟩,⟨Z1155,Z4683,Z1155,Z1155⟩,⟨(R u57 Z2100 57),(R Z5181 u86 86),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2926 57),Z5814,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4133 u86 86),(R Z7259 u104 104),(R u65 Z421 65)⟩,⟨Z1335,(R (R Z4806 u78 78) u91 91),Z1335,Z1335⟩,⟨Z2275,Z5307,Z2275,Z2275⟩,⟨Z3098,Z6170,Z3098,Z3098⟩⟩,⟨⟨Z653,Z4298,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),Z653⟩,⟨(R u96 Z1582 96),Z4945,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2613,(R (R Z5473 u91 91) u109 109),Z2613,Z2613⟩,⟨Z3472,(R (R Z6600 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R (R Z6900 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z4546,Z7810,(R u4 Z978 4)⟩,⟨Z1925,(R (R Z5095 u86 86) u91 91),Z1925,Z1925⟩,⟨(R u53 Z2760 53),(R Z5684 u109 109),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z249,(R Z4001 u78 78),Z7098,Z249⟩,⟨Z1185,(R (R Z4736 u78 78) u91 91),Z1185,Z1185⟩,⟨(R u106 Z2177 106),(R Z5215 u91 91),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2942 121),Z5839,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4173 u86 86),Z7321,(R u106 Z482 106)⟩,⟨Z1397,(R Z4850 u78 78),Z1397,Z1397⟩,⟨Z2388,Z5354,Z2388,Z2388⟩,⟨Z3204,Z6276,Z3204,Z3204⟩⟩,⟨⟨(R u47 Z714 47),(R Z4346 u91 91),(R (R Z7545 u64 64) u128 128),(R u47 Z714 47)⟩,⟨(R u65 Z1689 65),Z4974,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z5491 u91 91),Z2667,Z2667⟩,⟨Z3539,(R (R Z6686 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R Z6941 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4626 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1973 u104 104),(R Z5129 u86 86),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2819 53),Z5720,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z317,(R Z4037 u78 78),(R Z7148 u46 46),Z317⟩,⟨(R Z1231 u86 86),(R (R Z4759 u78 78) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2197,Z5249,Z2197,Z2197⟩,⟨(R u121 (R u106 Z2978 106) 121),Z5968,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4221 u109 109),(R Z7393 u46 46),(R u4 Z548 4)⟩,⟨(R Z1444 u91 91),(R (R Z4880 u78 78) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u63 (R u47 Z2420 47) 63),(R Z5391 u109 109),(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,⟨Z3353,Z6382,Z3353,Z3353⟩⟩,⟨⟨(R Z752 u80 80),(R Z4392 u109 109),(R (R Z7604 u64 64) u128 128),(R Z752 u80 80)⟩,⟨Z1750,Z5010,Z1750,Z1750⟩,⟨Z2697,Z5533,Z2697,Z2697⟩,⟨Z3581,(R Z6742 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3866,(R (R Z7008 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1088,Z4656,Z1088,Z1088⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5162 u86 86),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2883 u64 64),Z5747,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4095,(R (R Z7192 u30 30) u80 80),(R u4 Z347 4)⟩,⟨(R Z1309 u30 30),(R Z4780 u78 78),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2240 u111 111),Z5282,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3027 121),Z6074,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z595 u80 80),Z4257,(R Z7439 u80 80),(R Z595 u80 80)⟩,⟨Z1499,(R (R Z4906 u86 86) u91 91),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5425 u91 91),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3420,(R Z6496 u30 30),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z843 65),Z4470,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1808,Z5039,Z1808,Z1808⟩,⟨(R u53 Z2721 53),(R Z5562 u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3642,Z6793,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R Z6852 u46 46),(R u1 Z14 1)⟩,⟨Z935,(R Z4521 u109 109),(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),Z935⟩,⟨(R u68 Z1860 68),(R Z5074 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z5660,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3967,(R Z7071 u80 80),(R u65 Z206 65)⟩,⟨Z1163,Z4698,Z1163,Z1163⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5190 u86 86),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2930 121),(R Z5820 u109 109),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4143 u86 86),(R (R Z7286 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1339,(R (R Z4811 u78 78) u91 91),Z1339,Z1339⟩,⟨(R u106 Z2280 106),(R Z5318 u91 91),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3102,Z6214,Z3102,Z3102⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4306,(R (R Z7500 u64 64) u128 128),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1633 96),(R Z4952 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2639,(R Z5477 u91 91),Z2639,Z2639⟩,⟨Z3498,(R (R Z6628 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z6910,(R u65 Z34 65)⟩,⟨(R u4 Z986 4),Z4596,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z986 4)⟩,⟨(R Z1945 u46 46),(R (R Z5099 u86 86) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2780 117),Z5689,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4017 u78 78) u109 109),Z7119,(R (R Z275 u78 78) u86 86)⟩,⟨Z1195,(R Z4742 u78 78),Z1195,Z1195⟩,⟨(R u106 Z2182 106),(R Z5219 u91 91),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,Z5844,Z2946,Z2946⟩⟩,⟨⟨Z514,(R Z4181 u86 86),(R (R Z7356 u30 30) u104 104),Z514⟩,⟨Z1409,(R Z4856 u78 78),Z1409,Z1409⟩,⟨(R u47 Z2403 47),Z5364,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3208 u128 128),(R Z6294 u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4359 u91 91),(R (R Z7566 u64 64) u128 128),(R u47 Z718 47)⟩,⟨Z1706,Z4993,Z1706,Z1706⟩,⟨Z2677,(R Z5503 u91 91),Z2677,Z2677⟩,⟨Z3547,(R (R Z6710 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3832,(R (R Z6958 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4633 u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1977,(R Z5133 u86 86),Z1977,Z1977⟩,⟨(R u117 Z2835 117),(R Z5725 u109 109),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z328,(R Z4043 u78 78),(R (R Z7157 u64 64) u128 128),Z328⟩,⟨(R u57 Z1245 57),(R (R Z4763 u78 78) u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z2207 47),Z5253,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z5990 u30 30),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4228,(R Z7399 u80 80),(R u4 Z557 4)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4885 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u47 Z2461 47),(R Z5395 u109 109),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3373,(R Z6412 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z4397,Z7635,(R (R Z756 u80 80) u111 111)⟩,⟨Z1765,Z5025,Z1765,Z1765⟩,⟨Z2703,Z5538,Z2703,Z2703⟩,⟨Z3591,(R (R Z6763 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3875,(R (R Z7021 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1099,Z4662,Z1099,Z1099⟩,⟨Z2038,(R (R Z5167 u86 86) u109 109),Z2038,Z2038⟩,⟨(R Z2907 u128 128),(R Z5790 u109 109),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4102,Z7202,(R u68 Z361 68)⟩,⟨(R Z1314 u30 30),(R Z4787 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2259,(R Z5287 u109 109),Z2259,Z2259⟩,⟨Z3052,(R (R Z6100 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z609,Z4270,(R (R Z7448 u30 30) u80 80),Z609⟩,⟨(R u96 Z1539 96),(R Z4914 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2560,(R Z5443 u91 91),Z2560,Z2560⟩,⟨Z3427,Z6526,Z3427,Z3427⟩⟩,⟨⟨Z859,(R Z4483 u109 109),(R Z7699 u104 104),Z859⟩,⟨Z1816,Z5045,Z1816,Z1816⟩,⟨(R u53 Z2728 53),Z5567,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3651,Z6798,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R (R Z6868 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z964 u91 91),Z4528,(R Z7792 u46 46),(R Z964 u91 91)⟩,⟨(R u53 Z1879 53),(R (R Z5080 u86 86) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),Z5675,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3984 u78 78),(R Z7077 u80 80),(R u65 Z213 65)⟩,⟨Z1173,Z4704,Z1173,Z1173⟩,⟨(R u106 Z2164 106),Z5201,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2934 121),(R Z5825 u109 109),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z440,(R (R Z4158 u86 86) u109 109),(R Z7296 u80 80),Z440⟩,⟨Z1349,(R (R Z4818 u78 78) u109 109),Z1349,Z1349⟩,⟨Z2285,(R Z5325 u91 91),Z2285,Z2285⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6236 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z706,(R Z4328 u91 91),(R Z7512 u30 30),Z706⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z4960 u91 91),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2658,(R (R Z5482 u91 91) u109 109),Z2658,Z2658⟩,⟨Z3506,(R (R Z6650 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3799,(R Z6917 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4609,(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u68 Z999 68)⟩,⟨(R Z1950 u46 46),(R (R Z5107 u86 86) u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2785 117),Z5694,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z281,(R Z4023 u78 78),(R (R Z7127 u64 64) u128 128),Z281⟩,⟨(R Z1208 u32 32),(R Z4746 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2186 106),(R Z5227 u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2951 57),Z5850,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z526,(R Z4194 u91 91),Z7368,Z526⟩,⟨(R Z1420 u32 32),(R Z4871 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u63 (R u47 Z2409 47) 63),Z5369,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3319,(R Z6330 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z722,Z4373,(R Z7582 u104 104),Z722⟩,⟨(R Z1736 u42 42),Z4997,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2681,Z5523,Z2681,Z2681⟩,⟨Z3566,(R Z6725 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3839,(R (R Z6970 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),(R Z4641 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1990,(R (R Z5140 u86 86) u109 109),Z1990,Z1990⟩,⟨(R u117 Z2848 117),(R Z5730 u109 109),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z333,Z4058,(R Z7173 u80 80),Z333⟩,⟨(R u121 Z1270 121),(R Z4768 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z5261,Z2224,Z2224⟩,⟨(R u57 Z3002 57),Z6022,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4234,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u4 Z564 4)⟩,⟨Z1476,(R Z4890 u78 78),Z1476,Z1476⟩,⟨(R (R (R Z2502 u80 80) u104 104) u111 111),Z5400,(R (R (R Z2502 u80 80) u104 104) u111 111),(R (R (R Z2502 u80 80) u104 104) u111 111)⟩,⟨Z3384,Z6442,Z3384,Z3384⟩⟩,⟨⟨Z780,Z4405,(R (R Z7659 u64 64) u128 128),Z780⟩,⟨Z1789,(R Z5030 u109 109),Z1789,Z1789⟩,⟨Z2709,Z5552,Z2709,Z2709⟩,⟨Z3596,(R Z6773 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3879,(R (R Z7036 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1129,Z4666,Z1129,Z1129⟩,⟨Z2047,(R Z5172 u86 86),Z2047,Z2047⟩,⟨(R (R Z2911 u104 104) u128 128),Z5796,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z387,Z4111,(R Z7223 u46 46),Z387⟩,⟨Z1319,(R Z4793 u78 78),Z1319,Z1319⟩,⟨Z2267,Z5292,Z2267,Z2267⟩,⟨(R Z3074 u64 64),Z6126,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z637,Z4285,(R (R (R Z7460 u64 64) u80 80) u128 128),Z637⟩,⟨(R u63 Z1566 63),Z4928,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2583,(R Z5448 u91 91),Z2583,Z2583⟩,⟨Z3451,(R Z6538 u30 30),Z3451,Z3451⟩⟩,⟨⟨Z877,Z4490,(R (R (R Z7722 u64 64) u104 104) u128 128),Z877⟩,⟨(R u4 Z1827 4),Z5052,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z5572,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3677,Z6810,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,Z6831,(R u1 Z5 1)⟩,⟨Z899,Z4501,(R Z7736 u30 30),Z899⟩,⟨(R u4 Z1836 4),(R Z5061 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z5582,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3884,Z7056,(R u68 Z173 68)⟩,⟨Z1137,Z4678,Z1137,Z1137⟩,⟨Z2083,(R Z5178 u86 86),Z2083,Z2083⟩,⟨(R u57 Z2920 57),Z5809,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4129 u86 86) u91 91),(R (R Z7247 u64 64) u128 128),(R u1 Z402 1)⟩,⟨Z1328,(R (R Z4802 u78 78) u91 91),Z1328,Z1328⟩,⟨(R u106 Z2272 106),Z5301,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3092,Z6162,Z3092,Z3092⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4293,(R (R (R (R Z7478 u64 64) u80 80) u104 104) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨(R u63 Z1572 63),(R Z4937 u91 91),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2609,(R Z5457 u91 91),Z2609,Z2609⟩,⟨Z3469,(R (R (R Z6566 u30 30) u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z970,Z4540,(R Z7803 u104 104),Z970⟩,⟨(R u117 Z1909 117),(R (R Z5091 u86 86) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2757 53),(R Z5681 u109 109),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z236,(R (R Z3989 u78 78) u91 91),(R Z7091 u46 46),Z236⟩,⟨Z1180,Z4722,Z1180,Z1180⟩,⟨(R u106 Z2174 106),(R Z5211 u91 91),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2939 121),(R Z5833 u109 109),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4168 u86 86),(R (R (R Z7306 u64 64) u80 80) u128 128),(R Z464 u42 42)⟩,⟨Z1367,(R Z4840 u78 78),Z1367,Z1367⟩,⟨(R (R Z2320 u46 46) u61 61),Z5335,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R Z6270 u104 104),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z711,(R Z4342 u91 91),(R (R (R Z7530 u30 30) u64 64) u128 128),Z711⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z4970,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2663,(R Z5488 u91 91),Z2663,Z2663⟩,⟨Z3533,(R (R (R Z6670 u64 64) u104 104) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3809,(R Z6934 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4621 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,(R Z5112 u86 86),Z1970,Z1970⟩,⟨(R u53 Z2809 53),(R Z5717 u109 109),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z310,(R Z4032 u78 78),(R Z7141 u46 46),Z310⟩,⟨Z1218,(R (R Z4752 u78 78) u86 86),Z1218,Z1218⟩,⟨Z2193,Z5232,Z2193,Z2193⟩,⟨(R u121 (R u106 Z2975 106) 121),Z5866,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4217,(R (R Z7382 u64 64) u128 128),(R Z544 u91 91)⟩,⟨Z1436,(R (R Z4877 u78 78) u109 109),Z1436,Z1436⟩,⟨(R u63 (R u47 Z2415 47) 63),Z5387,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3341,Z6358,Z3341,Z3341⟩⟩,⟨⟨Z743,Z4388,Z7597,Z743⟩,⟨Z1744,Z5005,Z1744,Z1744⟩,⟨Z2693,Z5528,Z2693,Z2693⟩,⟨Z3575,Z6737,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3860,(R (R Z6991 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R Z1070 u86 86),Z4651,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5158 u86 86),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2878,Z5736,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z341 4),(R Z4092 u109 109),(R (R Z7187 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1288,(R (R Z4776 u78 78) u109 109),Z1288,Z1288⟩,⟨(R Z2237 u111 111),Z5279,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3013 57),Z6038,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4248,(R Z7429 u80 80),(R u68 Z586 68)⟩,⟨Z1496,(R Z4898 u78 78),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5422 u91 91),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R (R Z6489 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),Z4413,(R (R Z7674 u46 46) u104 104),(R u1 Z814 1)⟩,⟨Z1802,Z5036,Z1802,Z1802⟩,⟨Z2716,(R Z5559 u109 109),Z2716,Z2716⟩,⟨Z3635,(R (R Z6787 u80 80) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,(R (R Z6844 u30 30) u46 46),(R u1 Z11 1)⟩,⟨(R Z915 u86 86),Z4518,(R (R (R Z7753 u30 30) u64 64) u128 128),(R Z915 u86 86)⟩,⟨(R u68 Z1853 68),(R Z5069 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z5656,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3943 u109 109),(R Z7064 u46 46),(R u1 Z180 1)⟩,⟨Z1158,Z4686,Z1158,Z1158⟩,⟨(R u57 Z2102 57),(R Z5185 u86 86),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2927 57),(R Z5817 u109 109),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4134 u86 86),(R (R Z7264 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1336,(R (R Z4807 u78 78) u91 91),Z1336,Z1336⟩,⟨Z2276,Z5310,Z2276,Z2276⟩,⟨(R Z3099 u128 128),(R Z6174 u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z654,Z4301,(R (R (R Z7488 u64 64) u80 80) u128 128),Z654⟩,⟨(R u96 Z1587 96),Z4948,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2623,(R Z5474 u91 91),Z2623,Z2623⟩,⟨Z3475,(R Z6606 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R Z6902 u80 80),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4589 u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z1928,(R (R Z5096 u86 86) u91 91),Z1928,Z1928⟩,⟨(R u53 Z2761 53),(R Z5685 u109 109),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z250,(R Z4005 u78 78),Z7099,Z250⟩,⟨Z1186,(R Z4737 u78 78),Z1186,Z1186⟩,⟨(R u106 Z2178 106),(R Z5216 u91 91),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2943 121),Z5840,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4174 u86 86),(R (R Z7342 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1398,(R (R Z4851 u78 78) u109 109),Z1398,Z1398⟩,⟨(R u106 Z2391 106),(R Z5355 u109 109),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3205 u128 128),Z6286,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4350 u91 91),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u47 Z715 47)⟩,⟨(R u65 Z1692 65),Z4976,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z5492 u91 91),Z2668,Z2668⟩,⟨Z3540,(R (R Z6688 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,(R (R Z6942 u46 46) u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4628 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1974 u104 104),(R (R Z5130 u86 86) u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 (R u53 Z2820 53) 63),Z5721,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨Z322,(R Z4038 u78 78),Z7150,Z322⟩,⟨Z1235,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1235,Z1235⟩,⟨Z2198,(R Z5250 u109 109),Z2198,Z2198⟩,⟨(R u121 Z2979 121),(R Z5970 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4222 u109 109),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1447,(R (R Z4881 u78 78) u109 109),Z1447,Z1447⟩,⟨(R u63 (R u47 Z2421 47) 63),(R Z5392 u109 109),(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,⟨Z3355,Z6394,Z3355,Z3355⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z4393,(R (R (R Z7622 u64 64) u104 104) u128 128),(R (R Z753 u80 80) u111 111)⟩,⟨(R u106 Z1752 106),(R Z5021 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2698,(R Z5534 u109 109),Z2698,Z2698⟩,⟨Z3585,(R Z6744 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3868,Z7009,(R u68 Z161 68)⟩,⟨Z1092,Z4657,Z1092,Z1092⟩,⟨(R Z2029 u111 111),(R Z5163 u86 86),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2892,Z5748,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z351 4),Z4097,(R (R Z7196 u80 80) u104 104),(R u4 Z351 4)⟩,⟨(R Z1310 u30 30),(R Z4781 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2241 u111 111),Z5283,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3028 121),(R Z6078 u104 104),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z599,Z4258,(R (R (R Z7443 u64 64) u80 80) u128 128),Z599⟩,⟨(R u96 Z1527 96),(R Z4909 u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5426 u91 91),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,Z6506,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),Z4478,(R (R Z7687 u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1813,Z5040,Z1813,Z1813⟩,⟨(R u53 Z2724 53),(R Z5563 u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3644,Z6795,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R (R Z6855 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z938,(R Z4522 u109 109),(R (R (R Z7768 u30 30) u64 64) u128 128),Z938⟩,⟨(R u68 Z1864 68),(R Z5076 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),(R Z5672 u109 109),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3974 u78 78),(R (R Z7072 u30 30) u80 80),(R u65 Z207 65)⟩,⟨Z1165,Z4699,Z1165,Z1165⟩,⟨(R u121 Z2123 121),Z5194,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),(R Z5821 u109 109),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4146 u86 86),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1340,(R Z4814 u78 78),Z1340,Z1340⟩,⟨(R u106 Z2281 106),(R (R Z5319 u91 91) u109 109),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3103 u128 128),Z6226,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4314 u91 91),Z7501,(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1634 96),(R Z4957 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2645,(R Z5478 u91 91),Z2645,Z2645⟩,⟨Z3501,(R Z6630 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3789,(R Z6911 u104 104),Z35⟩,⟨(R u4 Z987 4),Z4598,(R (R Z7832 u64 64) u128 128),(R u4 Z987 4)⟩,⟨(R Z1946 u46 46),(R (R Z5100 u86 86) u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2781 117),Z5690,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4018 u78 78) u109 109),Z7123,(R Z277 u86 86)⟩,⟨Z1198,(R (R Z4743 u78 78) u109 109),Z1198,Z1198⟩,⟨(R u106 Z2183 106),(R Z5220 u91 91),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2947 57),Z5845,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z515,(R Z4182 u86 86),(R Z7357 u30 30),Z515⟩,⟨Z1410,(R (R Z4868 u78 78) u109 109),Z1410,Z1410⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z5365 u109 109),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3209,(R (R Z6310 u30 30) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z719,(R Z4361 u91 91),Z7569,Z719⟩,⟨Z1712,(R Z4994 u109 109),Z1712,Z1712⟩,⟨Z2678,(R Z5504 u91 91),Z2678,Z2678⟩,⟨Z3548,(R (R Z6712 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R Z6961 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4634 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z1982 47),(R Z5134 u86 86),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2836 117),(R Z5726 u109 109),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z329,(R Z4050 u86 86),(R (R (R Z7162 u64 64) u104 104) u128 128),Z329⟩,⟨(R u57 Z1248 57),(R (R Z4764 u78 78) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,Z5254,Z2217,Z2217⟩,⟨Z2999,Z6002,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z560 4),Z4229,(R Z7400 u80 80),(R u4 Z560 4)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4886 u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u47 Z2463 47),Z5397,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3375,Z6416,Z3375,Z3375⟩⟩,⟨⟨(R Z757 u111 111),Z4398,(R (R Z7642 u64 64) u128 128),(R Z757 u111 111)⟩,⟨Z1773,Z5026,Z1773,Z1773⟩,⟨Z2704,Z5539,Z2704,Z2704⟩,⟨Z3593,Z6767,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3876,(R (R (R Z7026 u64 64) u104 104) u128 128),(R u68 Z165 68)⟩,⟨(R Z1100 u30 30),Z4663,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2042,(R (R Z5168 u86 86) u109 109),Z2042,Z2042⟩,⟨(R Z2908 u104 104),(R Z5792 u109 109),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z366 68),Z4106,Z7203,(R u68 Z366 68)⟩,⟨Z1315,(R Z4790 u78 78),Z1315,Z1315⟩,⟨Z2261,(R Z5288 u109 109),Z2261,Z2261⟩,⟨Z3066,Z6106,Z3066,Z3066⟩⟩,⟨⟨Z615,Z4278,(R (R (R Z7449 u30 30) u46 46) u80 80),Z615⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z4915 u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2576,(R Z5445 u91 91),Z2576,Z2576⟩,⟨Z3428,(R (R Z6529 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z864,Z4485,(R Z7701 u46 46),Z864⟩,⟨Z1818,Z5048,Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z5568,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3671,(R Z6802 u46 46),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R (R Z6873 u64 64) u104 104) u128 128),(R u65 Z21 65)⟩,⟨Z966,Z4529,(R (R (R Z7793 u46 46) u64 64) u128 128),Z966⟩,⟨(R u53 Z1885 53),(R Z5081 u86 86),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,Z5676,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),(R Z3985 u78 78),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u65 Z214 65)⟩,⟨Z1176,Z4710,Z1176,Z1176⟩,⟨(R u106 Z2166 106),Z5204,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2935 121),(R Z5828 u109 109),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z446,(R Z4161 u86 86),(R (R Z7297 u30 30) u80 80),Z446⟩,⟨Z1358,(R Z4819 u78 78),Z1358,Z1358⟩,⟨Z2287,Z5328,Z2287,Z2287⟩,⟨Z3158,Z6238,Z3158,Z3158⟩⟩,⟨⟨Z707,(R Z4334 u91 91),Z7514,Z707⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z4961 u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2659,(R (R Z5483 u91 91) u109 109),Z2659,Z2659⟩,⟨Z3527,(R (R Z6652 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,Z6923,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4610,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u68 Z1002 68)⟩,⟨Z1955,(R Z5108 u86 86),Z1955,Z1955⟩,⟨(R u117 Z2787 117),Z5695,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z302,(R Z4024 u78 78),(R (R Z7131 u30 30) u104 104),Z302⟩,⟨(R u96 Z1213 96),(R Z4747 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2187 106),Z5228,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2953 57),Z5855,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z532,Z4198,(R (R Z7369 u64 64) u128 128),Z532⟩,⟨(R u96 Z1431 96),(R Z4872 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z5382 u109 109),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3325,(R Z6342 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u47 Z723 47),Z4374,(R Z7584 u46 46),(R u47 Z723 47)⟩,⟨(R Z1738 u42 42),Z4998,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2683,(R Z5524 u109 109),Z2683,Z2683⟩,⟨Z3568,Z6726,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3841,(R Z6976 u104 104),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R Z4642 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u47 Z1995 47),(R Z5141 u86 86),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R Z2857 u127 127),Z5732,(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨Z334,(R Z4062 u91 91),Z7177,Z334⟩,⟨(R u121 Z1271 121),(R (R Z4769 u78 78) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z5265,Z2225,Z2225⟩,⟨(R u57 Z3003 57),(R (R Z6025 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4238,(R Z7412 u80 80),(R u4 Z566 4)⟩,⟨Z1479,(R Z4891 u78 78),Z1479,Z1479⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z5401,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3385,(R (R Z6446 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R Z781 u32 32),Z4406,Z7662,(R Z781 u32 32)⟩,⟨Z1790,(R Z5031 u109 109),Z1790,Z1790⟩,⟨Z2710,Z5554,Z2710,Z2710⟩,⟨Z3613,(R Z6775 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3880,(R Z7038 u80 80),(R u68 Z169 68)⟩,⟨Z1130,Z4668,Z1130,Z1130⟩,⟨Z2052,(R Z5173 u86 86),Z2052,Z2052⟩,⟨(R u57 Z2914 57),Z5797,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4114,(R (R Z7226 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1320,(R Z4794 u78 78),Z1320,Z1320⟩,⟨(R Z2268 u42 42),Z5293,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3075 u64 64),Z6140,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z639,Z4286,(R (R Z7464 u46 46) u80 80),Z639⟩,⟨(R u63 Z1568 63),(R Z4929 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2585,(R Z5449 u91 91),Z2585,Z2585⟩,⟨Z3454,(R Z6540 u30 30),Z3454,Z3454⟩⟩,⟨⟨Z879,Z4493,(R (R Z7726 u64 64) u128 128),Z879⟩,⟨(R u4 Z1828 4),Z5054,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z5577,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3679,(R (R Z6817 u64 64) u128 128),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,(R (R Z6838 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z911 u86 86),Z4502,(R Z7739 u30 30),(R Z911 u86 86)⟩,⟨(R u4 Z1837 4),(R (R Z5065 u86 86) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),Z5584,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3885,Z7057,(R u68 Z174 68)⟩,⟨Z1151,Z4681,Z1151,Z1151⟩,⟨(R u57 Z2095 57),(R Z5179 u86 86),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),Z5811,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4130 u86 86) u91 91),(R Z7248 u30 30),(R u65 Z415 65)⟩,⟨Z1329,(R (R Z4804 u78 78) u91 91),Z1329,Z1329⟩,⟨Z2273,Z5303,Z2273,Z2273⟩,⟨Z3093,(R (R Z6166 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4294,(R (R (R Z7482 u64 64) u80 80) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R u63 Z1573 63),Z4943,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2610,(R Z5461 u91 91),Z2610,Z2610⟩,⟨Z3470,(R (R (R Z6568 u30 30) u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R (R Z6883 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z4542,(R Z7806 u104 104),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),(R (R Z5093 u86 86) u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),(R Z5682 u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z242,(R Z3993 u78 78),(R (R Z7094 u64 64) u128 128),Z242⟩,⟨Z1181,(R (R Z4733 u78 78) u86 86),Z1181,Z1181⟩,⟨(R u106 Z2175 106),(R Z5213 u91 91),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2940 121),(R Z5835 u109 109),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4169 u86 86),(R Z7310 u30 30),(R Z466 u42 42)⟩,⟨Z1394,(R Z4842 u78 78),Z1394,Z1394⟩,⟨(R u106 Z2385 106),Z5336,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),(R Z6272 u104 104),(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4343 u91 91),(R Z7533 u104 104),(R u47 Z712 47)⟩,⟨(R u1 Z1663 1),(R Z4971 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z5489 u91 91),Z2665,Z2665⟩,⟨Z3534,(R (R (R Z6672 u64 64) u104 104) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R Z6937 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4622 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1971 u104 104),(R Z5113 u86 86),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2810 53),Z5718,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z315,(R Z4033 u78 78),(R (R Z7144 u64 64) u128 128),Z315⟩,⟨(R u96 Z1226 96),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u47 Z2194 47),Z5233,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2976 121),Z5869,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4218,(R (R (R Z7387 u64 64) u104 104) u128 128),(R Z545 u91 91)⟩,⟨(R u96 Z1438 96),(R (R Z4878 u78 78) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 (R u47 Z2417 47) 63),Z5388,(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3351,Z6370,Z3351,Z3351⟩⟩,⟨⟨Z745,(R Z4389 u109 109),(R Z7599 u104 104),Z745⟩,⟨(R u106 Z1746 106),Z5007,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2694,Z5529,Z2694,Z2694⟩,⟨Z3577,(R Z6738 u30 30),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,(R Z6992 u30 30),(R u4 Z158 4)⟩,⟨Z1077,Z4653,Z1077,Z1077⟩,⟨(R Z2026 u104 104),(R Z5159 u86 86),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2880 u64 64),Z5744,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4093,(R Z7188 u80 80),(R u4 Z345 4)⟩,⟨Z1290,(R Z4777 u78 78),Z1290,Z1290⟩,⟨(R Z2238 u111 111),Z5280,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3014 57),(R Z6042 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4253 u91 91),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u68 Z587 68)⟩,⟨Z1497,(R Z4899 u78 78),Z1497,Z1497⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5423 u91 91) u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,(R (R Z6490 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z823 1),Z4414,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u1 Z823 1)⟩,⟨Z1803,Z5037,Z1803,Z1803⟩,⟨Z2717,(R Z5560 u109 109),Z2717,Z2717⟩,⟨Z3639,(R (R Z6789 u46 46) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3730,(R (R (R Z6847 u30 30) u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z916 u86 86),Z4519,(R (R (R (R Z7758 u30 30) u64 64) u104 104) u128 128),(R Z916 u86 86)⟩,⟨(R u68 Z1854 68),(R Z5070 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z5657,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3947,(R (R Z7067 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1160,Z4693,Z1160,Z1160⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5187 u86 86),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2928 57),(R Z5818 u109 109),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4141 u86 86),(R (R Z7271 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1337,(R (R Z4809 u78 78) u91 91),Z1337,Z1337⟩,⟨Z2278,(R Z5313 u91 91),Z2278,Z2278⟩,⟨(R Z3100 u128 128),Z6190,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z657,Z4302,Z7492,Z657⟩,⟨Z1593,Z4949,Z1593,Z1593⟩,⟨Z2634,(R Z5475 u91 91),Z2634,Z2634⟩,⟨Z3489,Z6622,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z6903,(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4590 u109 109),(R (R Z7817 u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z1931,(R (R Z5097 u86 86) u91 91),Z1931,Z1931⟩,⟨(R u53 Z2762 53),Z5687,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z251,(R Z4006 u78 78),(R (R Z7106 u64 64) u128 128),Z251⟩,⟨Z1189,(R Z4739 u78 78),Z1189,Z1189⟩,⟨(R u106 Z2180 106),(R Z5217 u91 91),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2944 121),Z5841,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,(R Z4177 u86 86),(R (R Z7352 u64 64) u128 128),Z493⟩,⟨Z1403,(R Z4852 u78 78),Z1403,Z1403⟩,⟨(R (R Z2398 u78 78) u109 109),Z5356,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3206 u128 128),(R (R Z6290 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z716,(R Z4354 u91 91),(R (R Z7560 u64 64) u128 128),Z716⟩,⟨(R u65 Z1698 65),Z4977,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,(R Z5495 u91 91),Z2671,Z2671⟩,⟨Z3545,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R (R (R Z6945 u64 64) u80 80) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z4629 u109 109),Z1023,Z1023⟩,⟨Z1975,(R Z5131 u86 86),Z1975,Z1975⟩,⟨(R u63 (R u53 Z2821 53) 63),Z5722,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨Z323,(R Z4039 u78 78),(R (R Z7151 u64 64) u128 128),Z323⟩,⟨(R u57 Z1239 57),(R (R Z4761 u78 78) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2200 47),Z5251,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z5974,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4225,(R (R Z7397 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1461,(R Z4883 u78 78),Z1461,Z1461⟩,⟨Z2454,(R Z5393 u109 109),Z2454,Z2454⟩,⟨Z3357,(R (R Z6398 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4394,(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R Z754 u80 80) u111 111)⟩,⟨(R u106 Z1755 106),Z5022,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2699,Z5535,Z2699,Z2699⟩,⟨Z3586,(R (R Z6747 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3873,(R Z7010 u104 104),(R u68 Z162 68)⟩,⟨(R Z1097 u30 30),Z4658,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2032,(R (R Z5165 u86 86) u109 109),Z2032,Z2032⟩,⟨Z2898,Z5750,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z352 4),Z4098,(R (R Z7198 u46 46) u80 80),(R u4 Z352 4)⟩,⟨(R Z1311 u30 30),(R Z4782 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2242,(R Z5285 u109 109),Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z6082,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z602,Z4265,(R (R Z7444 u30 30) u80 80),Z602⟩,⟨(R u96 Z1530 96),(R Z4912 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5428 u91 91),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,(R Z6510 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),(R Z4481 u109 109),(R Z7688 u30 30),(R u65 Z849 65)⟩,⟨Z1814,Z5042,Z1814,Z1814⟩,⟨(R u53 Z2725 53),(R Z5564 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3645,(R Z6796 u30 30),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z6859 u46 46),(R u1 Z16 1)⟩,⟨Z940,(R Z4524 u109 109),(R Z7787 u46 46),Z940⟩,⟨Z1871,(R Z5077 u86 86),Z1871,Z1871⟩,⟨(R u117 Z2750 117),Z5673,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3977 u78 78) u86 86),(R Z7073 u80 80),(R u65 Z208 65)⟩,⟨Z1166,Z4701,Z1166,Z1166⟩,⟨(R u121 Z2125 121),Z5199,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),(R Z5823 u109 109),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4154 u86 86),(R (R Z7292 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1346,(R Z4815 u78 78),Z1346,Z1346⟩,⟨(R u106 Z2282 106),(R Z5320 u91 91),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3104 u128 128),(R (R Z6232 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4322 u91 91),Z7510,(R (R Z678 u30 30) u46 46)⟩,⟨(R u96 Z1637 96),(R (R Z4958 u91 91) u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2647,(R Z5479 u91 91),Z2647,Z2647⟩,⟨Z3503,Z6634,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3792,(R Z6913 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z4602,(R Z7835 u104 104),(R u4 Z989 4)⟩,⟨(R Z1948 u46 46),(R Z5103 u86 86),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2782 117),Z5691,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4019 u78 78) u109 109),(R Z7124 u46 46),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1203 u32 32),(R Z4744 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2184 106),Z5224,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2948 57),Z5847,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z518,Z4189,(R (R Z7358 u30 30) u46 46),Z518⟩,⟨(R Z1415 u32 32),(R Z4869 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2406 47),Z5366,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z6318 u80 80),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u47 Z720 47),(R Z4362 u91 91),(R (R Z7577 u64 64) u128 128),(R u47 Z720 47)⟩,⟨(R Z1734 u42 42),Z4995,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2679,(R Z5506 u91 91),Z2679,Z2679⟩,⟨Z3550,(R Z6716 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,Z6964,(R u4 Z144 4)⟩,⟨(R u53 Z1033 53),(R Z4637 u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1984,(R Z5135 u86 86),Z1984,Z1984⟩,⟨(R u117 Z2844 117),(R Z5728 u109 109),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z330,Z4054,(R (R (R Z7169 u46 46) u64 64) u128 128),Z330⟩,⟨(R u57 Z1250 57),(R (R Z4765 u78 78) u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2219,Z5259,Z2219,Z2219⟩,⟨(R u63 (R u57 Z3000 57) 63),(R Z6006 u104 104),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u4 Z561 4),Z4230,(R (R Z7401 u30 30) u80 80),(R u4 Z561 4)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4887 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2472,Z5398,Z2472,Z2472⟩,⟨Z3376,Z6422,Z3376,Z3376⟩⟩,⟨⟨Z762,Z4402,(R Z7650 u30 30),Z762⟩,⟨Z1787,Z5027,Z1787,Z1787⟩,⟨Z2705,Z5540,Z2705,Z2705⟩,⟨Z3594,Z6768,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3877,(R (R Z7030 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R Z1101 u30 30),Z4664,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2044,(R (R Z5169 u86 86) u109 109),Z2044,Z2044⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z5793 u109 109),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),Z4109,(R Z7205 u30 30),(R u68 Z372 68)⟩,⟨Z1316,(R (R Z4791 u78 78) u109 109),Z1316,Z1316⟩,⟨(R Z2264 u42 42),(R Z5289 u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3072,Z6108,Z3072,Z3072⟩⟩,⟨⟨Z621,(R Z4281 u109 109),(R (R (R (R Z7452 u30 30) u64 64) u80 80) u128 128),Z621⟩,⟨Z1553,(R Z4918 u86 86),Z1553,Z1553⟩,⟨Z2581,(R (R Z5446 u91 91) u109 109),Z2581,Z2581⟩,⟨Z3430,(R (R Z6530 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z869,Z4486,(R (R Z7704 u64 64) u128 128),Z869⟩,⟨(R u4 Z1822 4),Z5049,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z5569,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3674,(R (R Z6805 u64 64) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z6876,(R u65 Z22 65)⟩,⟨(R Z967 u91 91),Z4530,(R (R Z7796 u64 64) u128 128),(R Z967 u91 91)⟩,⟨(R u117 Z1900 117),(R Z5084 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2754 53),Z5677,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3986 u78 78),Z7082,(R u65 Z218 65)⟩,⟨Z1177,Z4712,Z1177,Z1177⟩,⟨(R u106 Z2167 106),Z5206,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2936 121),(R Z5829 u109 109),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z452,(R Z4162 u86 86),(R Z7298 u80 80),Z452⟩,⟨Z1363,(R Z4822 u78 78),Z1363,Z1363⟩,⟨Z2293,(R Z5332 u109 109),Z2293,Z2293⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6250,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z708,(R (R Z4338 u91 91) u109 109),(R Z7516 u104 104),Z708⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z4963 u91 91),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2660,(R (R Z5484 u91 91) u109 109),Z2660,Z2660⟩,⟨Z3528,(R Z6654 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R Z6926 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z4613,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1959,(R Z5109 u86 86),Z1959,Z1959⟩,⟨Z2806,Z5698,Z2806,Z2806⟩⟩,⟨⟨Z303,(R Z4025 u78 78),(R Z7132 u30 30),Z303⟩,⟨Z1215,(R Z4748 u78 78),Z1215,Z1215⟩,⟨(R u106 Z2188 106),Z5229,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2955 57),Z5857,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4205,(R Z7373 u46 46),(R Z540 u91 91)⟩,⟨(R u96 Z1432 96),(R Z4873 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u47 Z2412 47),Z5383,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3331,(R (R (R Z6346 u64 64) u80 80) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u47 Z724 47),Z4378,(R (R Z7587 u64 64) u128 128),(R u47 Z724 47)⟩,⟨Z1739,Z5000,Z1739,Z1739⟩,⟨Z2684,Z5525,Z2684,Z2684⟩,⟨Z3570,(R (R Z6730 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3854,(R (R Z6981 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u117 Z1065 117),(R Z4644 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2016,(R Z5142 u86 86),Z2016,Z2016⟩,⟨Z2859,Z5733,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z335 4),Z4080,(R Z7178 u30 30),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z4770 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z5266,Z2230,Z2230⟩,⟨(R u63 (R u57 Z3010 57) 63),(R (R Z6026 u64 64) u128 128),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u68 Z574 68),Z4241,(R (R (R Z7422 u64 64) u80 80) u128 128),(R u68 Z574 68)⟩,⟨Z1481,(R Z4894 u78 78),Z1481,Z1481⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),Z5412,(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3386,(R (R Z6448 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R Z782 u32 32),Z4409,(R (R Z7666 u64 64) u128 128),(R Z782 u32 32)⟩,⟨Z1793,(R Z5032 u109 109),Z1793,Z1793⟩,⟨Z2713,Z5555,Z2713,Z2713⟩,⟨Z3620,(R (R Z6778 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3881,Z7039,(R u68 Z170 68)⟩,⟨Z1131,Z4673,Z1131,Z1131⟩,⟨Z2053,(R Z5174 u86 86),Z2053,Z2053⟩,⟨(R u57 Z2916 57),Z5798,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4122 u86 86),(R (R Z7237 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1322,(R Z4795 u78 78),Z1322,Z1322⟩,⟨(R u106 Z2269 106),Z5294,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3086,Z6142,Z3086,Z3086⟩⟩,⟨⟨(R Z646 u78 78),Z4289,(R (R (R Z7467 u64 64) u80 80) u128 128),(R Z646 u78 78)⟩,⟨(R u63 Z1569 63),Z4930,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2602,(R Z5450 u91 91),Z2602,Z2602⟩,⟨Z3455,(R (R Z6546 u30 30) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z882,Z4494,(R (R (R Z7729 u46 46) u64 64) u128 128),Z882⟩,⟨(R u4 Z1831 4),(R Z5057 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z5578,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3690,(R Z6823 u104 104),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,(R Z6839 u30 30),(R u1 Z8 1)⟩,⟨(R Z913 u86 86),Z4506,(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z913 u86 86)⟩,⟨(R u4 Z1838 4),(R Z5066 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z5654,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z175,Z3886,(R Z7058 u30 30),Z175⟩,⟨Z1153,Z4682,Z1153,Z1153⟩,⟨(R u57 Z2097 57),(R Z5180 u86 86),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2922 57),Z5812,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4131 u86 86) u91 91),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1331,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1331,Z1331⟩,⟨Z2274,Z5305,Z2274,Z2274⟩,⟨Z3094,(R (R Z6168 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z651 u109 109),Z4297,(R (R Z7484 u46 46) u80 80),(R Z651 u109 109)⟩,⟨(R u96 Z1581 96),(R Z4944 u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2611,(R Z5462 u91 91),Z2611,Z2611⟩,⟨Z3471,(R (R Z6597 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z6896,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z4543,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u4 Z976 4)⟩,⟨Z1924,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R Z5683 u109 109),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z248,(R Z3994 u78 78),Z7096,Z248⟩,⟨Z1182,(R Z4735 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2176 106),(R (R Z5214 u91 91) u109 109),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2941 121),Z5838,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4170 u86 86),(R (R Z7319 u64 64) u128 128),(R u106 Z476 106)⟩,⟨Z1396,(R Z4843 u78 78),Z1396,Z1396⟩,⟨(R u106 Z2386 106),Z5352,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3203,Z6274,Z3203,Z3203⟩⟩,⟨⟨Z713,(R Z4344 u91 91),(R (R Z7538 u64 64) u128 128),Z713⟩,⟨(R u1 Z1668 1),Z4972,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2666,(R Z5490 u91 91),Z2666,Z2666⟩,⟨Z3538,Z6682,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R (R Z6940 u80 80) u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4625 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1972 u104 104),(R Z5127 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 (R u53 Z2817 53) 63),Z5719,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z316,(R Z4034 u78 78),Z7145,Z316⟩,⟨(R u96 Z1228 96),(R (R Z4756 u78 78) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u47 Z2196 47),Z5247,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2977 121),Z5958,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,Z4219,(R (R Z7391 u64 64) u128 128),Z546⟩,⟨(R u96 Z1439 96),(R (R Z4879 u78 78) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z5390 u109 109),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3352,(R Z6378 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z748,(R Z4390 u109 109),Z7603,Z748⟩,⟨(R u106 Z1749 106),Z5009,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2695,Z5530,Z2695,Z2695⟩,⟨Z3579,Z6740,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3862,(R (R (R Z7000 u30 30) u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1082,Z4654,Z1082,Z1082⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5160 u86 86),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2881 u64 64),Z5745,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4094,(R Z7191 u80 80),(R u4 Z346 4)⟩,⟨Z1302,(R Z4778 u78 78),Z1302,Z1302⟩,⟨Z2239,Z5281,Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z6050,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4254 u91 91),(R Z7435 u80 80),(R u68 Z592 68)⟩,⟨Z1498,(R Z4901 u78 78),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5424 u91 91),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3418,(R (R Z6492 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z840 65),Z4416,(R (R Z7681 u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1805,Z5038,Z1805,Z1805⟩,⟨Z2718,(R Z5561 u109 109),Z2718,Z2718⟩,⟨Z3641,(R (R (R Z6792 u64 64) u80 80) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R Z6850 u104 104),(R u1 Z13 1)⟩,⟨Z917,Z4520,(R (R (R Z7762 u30 30) u64 64) u128 128),Z917⟩,⟨(R u68 Z1859 68),(R Z5071 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z5659,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3963,(R Z7070 u80 80),(R u65 Z202 65)⟩,⟨Z1161,Z4697,Z1161,Z1161⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5188 u86 86),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z5819 u109 109),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4142 u86 86),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u65 Z427 65)⟩,⟨Z1338,(R (R Z4810 u78 78) u91 91),Z1338,Z1338⟩,⟨(R u106 Z2279 106),(R Z5315 u91 91),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3101 u128 128),Z6206,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z663,Z4303,Z7494,Z663⟩,⟨(R (R Z1605 u91 91) u127 127),Z4950,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2635,(R Z5476 u91 91),Z2635,Z2635⟩,⟨Z3491,(R (R Z6626 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,Z6904,(R u65 Z33 65)⟩,⟨(R u4 Z984 4),Z4594,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u4 Z984 4)⟩,⟨Z1937,(R (R Z5098 u86 86) u91 91),Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z5688,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z258,(R Z4015 u78 78),(R (R Z7117 u64 64) u128 128),Z258⟩,⟨Z1192,(R Z4740 u78 78),Z1192,Z1192⟩,⟨(R u106 Z2181 106),(R Z5218 u91 91),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2945 121),Z5843,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z512,(R Z4178 u86 86),(R Z7353 u30 30),Z512⟩,⟨Z1404,(R Z4855 u78 78),Z1404,Z1404⟩,⟨(R u47 Z2402 47),Z5359,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3207 u128 128),(R (R Z6292 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z717,(R Z4358 u91 91),(R (R (R Z7563 u46 46) u64 64) u128 128),Z717⟩,⟨(R u65 Z1700 65),Z4991,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,(R Z5500 u91 91),Z2673,Z2673⟩,⟨Z3546,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,Z6946,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4630 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1976 u104 104),(R Z5132 u86 86),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2833 117),Z5723,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z327,(R Z4042 u78 78),(R Z7152 u104 104),Z327⟩,⟨(R u57 Z1242 57),(R (R Z4762 u78 78) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2202 47),Z5252,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u121 Z2981 121),Z5986,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4226,(R Z7398 u80 80),(R u4 Z555 4)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4884 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u47 Z2459 47),(R Z5394 u109 109),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3359,Z6402,Z3359,Z3359⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z4396,(R Z7633 u30 30),(R (R Z755 u80 80) u111 111)⟩,⟨Z1761,Z5023,Z1761,Z1761⟩,⟨Z2700,Z5537,Z2700,Z2700⟩,⟨Z3589,Z6750,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3874,(R (R Z7015 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z1098 u30 30),Z4661,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2033,(R (R Z5166 u86 86) u109 109),Z2033,Z2033⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z5789 u109 109),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4101,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u4 Z353 4)⟩,⟨(R Z1313 u30 30),(R (R Z4784 u78 78) u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2248,(R Z5286 u109 109),Z2248,Z2248⟩,⟨(R (R Z3050 u91 91) u127 127),(R (R Z6098 u64 64) u128 128),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨Z603,Z4266,(R (R (R Z7447 u30 30) u80 80) u104 104),Z603⟩,⟨Z1533,(R (R Z4913 u86 86) u109 109),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5429 u91 91),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,Z6514,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),(R Z4482 u109 109),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1815,Z5044,Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z5566,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3647,Z6797,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R (R Z6862 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z956,Z4526,(R (R Z7790 u64 64) u128 128),Z956⟩,⟨(R u53 Z1874 53),(R Z5079 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z5674,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3982 u78 78),(R (R Z7076 u80 80) u104 104),(R u65 Z212 65)⟩,⟨Z1172,Z4702,Z1172,Z1172⟩,⟨(R u106 Z2163 106),(R Z5200 u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2933 121),(R Z5824 u109 109),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z436,(R (R Z4157 u86 86) u109 109),(R Z7295 u80 80),Z436⟩,⟨Z1347,(R Z4817 u78 78),Z1347,Z1347⟩,⟨(R u106 Z2284 106),(R Z5322 u91 91),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6234 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z705,(R Z4326 u91 91),(R (R Z7511 u64 64) u128 128),Z705⟩,⟨(R u96 Z1643 96),(R Z4959 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2649,(R (R Z5481 u91 91) u109 109),Z2649,Z2649⟩,⟨Z3505,Z6646,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3797,(R (R Z6916 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z4606,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u4 Z990 4)⟩,⟨(R Z1949 u46 46),(R Z5106 u86 86),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2784 117),Z5693,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4021 u78 78),Z7126,(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1207 u32 32),(R Z4745 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2185 106),Z5226,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2950 57),Z5848,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z523,Z4190,(R (R (R Z7361 u30 30) u64 64) u128 128),Z523⟩,⟨(R Z1419 u32 32),(R Z4870 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z5368,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6326 u80 80) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u47 Z721 47),(R Z4364 u91 91),Z7579,(R u47 Z721 47)⟩,⟨Z1735,Z4996,Z1735,Z1735⟩,⟨Z2680,Z5521,Z2680,Z2680⟩,⟨Z3563,Z6719,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,Z6966,(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R Z4638 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z1986 47),(R Z5139 u86 86),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2845 117),(R Z5729 u109 109),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z332,Z4057,(R (R Z7172 u64 64) u128 128),Z332⟩,⟨(R u121 Z1268 121),(R (R Z4766 u78 78) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,(R Z5260 u109 109),Z2223,Z2223⟩,⟨(R u57 Z3001 57),Z6010,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4233,(R Z7402 u80 80),(R u4 Z563 4)⟩,⟨(R Z1473 u61 61),(R Z4889 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z5399,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3382,(R Z6426 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z779 u32 32),Z4404,(R (R (R Z7651 u30 30) u64 64) u128 128),(R Z779 u32 32)⟩,⟨Z1788,(R Z5029 u109 109),Z1788,Z1788⟩,⟨Z2706,(R Z5551 u109 109),Z2706,Z2706⟩,⟨Z3595,(R Z6769 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3878,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1102 u30 30),Z4665,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2046,(R (R Z5170 u86 86) u109 109),Z2046,Z2046⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z5794 u109 109),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),Z4110,(R Z7221 u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨Z1317,(R Z4792 u78 78),Z1317,Z1317⟩,⟨(R Z2266 u42 42),(R Z5290 u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3073 u64 64),Z6114,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z625,(R Z4282 u109 109),(R (R Z7457 u46 46) u80 80),Z625⟩,⟨Z1564,(R Z4919 u86 86),Z1564,Z1564⟩,⟨Z2582,(R Z5447 u91 91),Z2582,Z2582⟩,⟨Z3441,(R (R Z6532 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨Z875,Z4489,(R Z7712 u104 104),Z875⟩,⟨(R u4 Z1825 4),Z5051,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z5570,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3675,Z6809,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R (R Z6877 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z968 u91 91),Z4533,(R Z7797 u104 104),(R Z968 u91 91)⟩,⟨(R u117 Z1903 117),(R (R Z5088 u86 86) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),Z5678,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3987 u78 78),(R Z7085 u30 30),(R u65 Z219 65)⟩,⟨Z1178,Z4714,Z1178,Z1178⟩,⟨(R u106 Z2169 106),(R Z5208 u91 91),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2937 121),(R Z5830 u109 109),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z461,(R Z4165 u86 86),(R (R Z7301 u80 80) u104 104),Z461⟩,⟨Z1364,(R Z4823 u78 78),Z1364,Z1364⟩,⟨(R u47 Z2306 47),Z5333,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z6254 u30 30),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4340 u91 91) u109 109),(R (R Z7521 u64 64) u128 128),(R u47 Z709 47)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z4964 u91 91),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2661,(R (R Z5485 u91 91) u109 109),Z2661,Z2661⟩,⟨Z3530,(R Z6666 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3805,(R Z6928 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z4614,(R (R Z7848 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z1967,(R Z5110 u86 86),Z1967,Z1967⟩,⟨(R u53 Z2807 53),Z5699,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z304,(R Z4026 u78 78),(R (R Z7133 u30 30) u46 46),Z304⟩,⟨(R u96 Z1216 96),(R Z4749 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2189,Z5230,Z2189,Z2189⟩,⟨(R u121 Z2973 121),Z5860,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z541,Z4206,(R (R Z7376 u64 64) u128 128),Z541⟩,⟨(R u96 Z1433 96),(R Z4874 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z5385,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3335,(R (R (R Z6348 u64 64) u80 80) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u47 Z725 47),Z4385,(R Z7588 u30 30),(R u47 Z725 47)⟩,⟨(R u106 Z1740 106),Z5003,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2690,Z5526,Z2690,Z2690⟩,⟨Z3572,Z6734,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3858,Z6985,(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),Z4649,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2022,(R Z5146 u86 86),Z2022,Z2022⟩,⟨Z2865,Z5734,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z339 4),Z4086,(R Z7182 u104 104),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z4772 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z5277 u109 109),Z2235,Z2235⟩,⟨(R u63 (R u57 Z3011 57) 63),(R (R Z6028 u64 64) u128 128),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u68 Z580 68),Z4242,(R Z7423 u80 80),(R u68 Z580 68)⟩,⟨Z1485,(R Z4895 u78 78),Z1485,Z1485⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R Z5419 u91 91),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3390,(R Z6470 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z783 u32 32),Z4410,Z7671,(R Z783 u32 32)⟩,⟨Z1796,(R Z5033 u109 109),Z1796,Z1796⟩,⟨Z2714,Z5556,Z2714,Z2714⟩,⟨Z3632,(R Z6781 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3882,Z7042,(R u68 Z171 68)⟩,⟨Z1134,Z4674,Z1134,Z1134⟩,⟨Z2055,(R Z5175 u86 86),Z2055,Z2055⟩,⟨(R u57 Z2917 57),Z5799,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4125 u86 86),(R Z7242 u104 104),(R u1 Z398 1)⟩,⟨Z1325,(R Z4796 u78 78),Z1325,Z1325⟩,⟨(R u106 Z2270 106),Z5295,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3087,(R Z6146 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4290,(R (R (R Z7473 u64 64) u80 80) u128 128),(R (R Z647 u78 78) u109 109)⟩,⟨Z1570,Z4934,Z1570,Z1570⟩,⟨Z2607,(R Z5455 u91 91),Z2607,Z2607⟩,⟨Z3456,(R Z6550 u30 30),Z3456,Z3456⟩⟩,⟨⟨Z885,Z4497,(R Z7734 u30 30),Z885⟩,⟨(R u4 Z1833 4),(R (R Z5058 u86 86) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),Z5579,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3691,(R (R Z6828 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34171 ok34171)
