import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28610 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 131948912164916) (lf 1400875) (lf 1400875)) (node (lf 51132727140427) (lf 1044959918455324698) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958125) (lf 12751994942) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 94561490010117) (lf 10403029131) (lf 10403029131)) (node (lf 3288702993) (lf 9298122883533751631926) (lf 3288702993) (lf 3288702993)) (node (lf 48934106488855) (lf 91268860657676) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 7674692312553558081592) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3691175955) (lf 131950321729614) (lf 3691175955) (lf 3691175955)) (node (lf 101717040758936) (lf 139651667968076) (lf 101717040758936) (lf 101717040758936)) (node (lf 1826911) (lf 7674737325460087685134) (lf 1826911) (lf 1826911)) (node (lf 1007707) (lf 122059079008326) (lf 1007707) (lf 1007707))) (node (node (lf 15100813465) (lf 837764096744439852) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 138553498501216) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 8191201127926667378710) (lf 130307766132933) (lf 130307766132933)) (lf 3457315))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 1026940568519524404) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886822541) (lf 16845766704) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389533805) (lf 14496825432) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 100064484048948) (lf 13758505101) (lf 13758505101)) (node (lf 12282388643) (lf 1008908577555464250) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 8191291194421656813580) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007267) (lf 7969930289725995352120) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 16107217008) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 9372081008709192351820) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604059) (lf 828750302298963988) (lf 8523604059) (lf 8523604059)) (lf 139105000128700)) (node (node (lf 88255274378863047984037892) (lf 138550008840236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 139654889193596) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798886) (lf 828750302701617178) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359031))) (node (node (node (lf 319495) (lf 3539313) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 131949449314356) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 16845946950) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 103365099356196) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715087) (lf 837769595309211702) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 8265105217603160948794) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509769) (lf 6789095451536813932558) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566565) (lf 7969930291925018607676) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627475) (lf 1135024762902249558) (lf 12550627475) (lf 12550627475)) (node (lf 16980091053) (lf 119854821228622) (lf 16980091053) (lf 16980091053)) (node (lf 53332690051161) (lf 114359142055956) (lf 53332690051161) (lf 53332690051161)) (lf 3162371)) (node (node (lf 10847144912192639614982) (lf 963870381587218484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 9298194966416557129828) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 103364428267546) (lf 62129454243913) (lf 62129454243913)) (lf 3522881))) (node (node (node (lf 1187973) (lf 3391869) (lf 1187973) (lf 1187973)) (node (lf 12819243151) (lf 981884780365332534) (lf 12819243151) (lf 12819243151)) (node (lf 1080978823225868432) (lf 720657313635139596) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1974385) (lf 118758396592166) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 12483338298) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 13690847308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 7674593210272011567118) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783975) (lf 108864805060676) (lf 17114783975) (lf 17114783975))) (node (node (lf 87971266199692) (lf 138547525812344) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325175) (lf 125358687682646) (lf 17114325175) (lf 17114325175)) (node (lf 123709957996704) (lf 972865490509299734) (lf 123709957996704) (lf 123709957996704)) (lf 3260685)) (node (node (lf 3825541157) (lf 1144016568389681204) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1022401787740766228) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 11141382182) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 3277149) (lf 286739) (lf 286739)) (node (lf 1417387) (lf 14630469684) (lf 1417387) (lf 1417387)) (node (lf 51132727140365) (lf 124809066578008) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 1044942876427747396) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 837764097616855084) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 9298167919530025418806) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151126) (lf 7010591487311040937996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974965) (lf 8560136028093227171896) (lf 974965) (lf 974965))) (node (node (lf 118209782145171) (lf 139647037456462) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638710399003) (lf 9371927886321861476428) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338139) (lf 8560226076996030562318) (lf 6510338139) (lf 6510338139)) (node (lf 2056411) (lf 118761215164496) (lf 2056411) (lf 2056411))) (node (node (lf 3422855203) (lf 9298077842039919706156) (lf 3422855203) (lf 3422855203)) (node (lf 55530505150531) (lf 15301804132) (lf 55530505150531) (lf 55530505150531)) (node (lf 134705543946405) (lf 891795195766030358) (lf 134705543946405) (lf 134705543946405)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 1135026961187029044) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062963875027697804) (lf 15235219512) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315693645) (lf 15570567272) (lf 7315693645) (lf 7315693645))) (node (node (lf 5301739535) (lf 9060335668) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834789) (lf 1135009369000886330) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061571270) (lf 122055186694156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023635) (lf 118759604551736) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 1106040) (lf 14563877015) (lf 14563877015)) (node (lf 4094124077) (lf 15301640270) (lf 4094124077) (lf 4094124077)) (node (lf 8523604047) (lf 8560027921910960783380) (lf 8523604047) (lf 8523604047)) (lf 14093884496544902529118)) (node (node (lf 125905692565667) (lf 9298122878036193493036) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 9371972927815693402198) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 87971265740826) (lf 128108608413863) (lf 128108608413863)) (lf 3522871))) (node (node (node (lf 1368199) (lf 3539315) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 7527109351664846848054) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 15235416144) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211047) (lf 11006607396) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 12214919222) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 9298122885732774887482) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687640) (lf 828750301896310798) (lf 123159866687640) (lf 123159866687640)) (node (lf 16913440996) (lf 12617220156) (lf 16913440996) (lf 16913440996))) (node (node (lf 14698373275) (lf 119855828107354) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 1135030259721961550) (lf 516155) (lf 516155)) (node (lf 12986944728738600517712) (lf 127553281785876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795)) (node (node (lf 15503532199) (lf 1135007169977434164) (lf 15503532199) (lf 15503532199)) (node (lf 7047028807) (lf 9298240003512342544486) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 8560226083593100328986) (lf 62129454227497) (lf 62129454227497)) (lf 3195205))) (node (node (node (lf 1253521) (lf 3506557) (lf 1253521) (lf 1253521)) (node (lf 12819193999) (lf 1135007169977630774) (lf 12819193999) (lf 12819193999)) (node (lf 6107619411) (lf 81373255860236) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 7010609521500759752752) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 102263642062906) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1035940071326990412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 7305739393590442262542) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16577781943) (lf 13154091076) (lf 16577781943) (lf 16577781943))) (node (node (lf 103364831641740) (lf 918828887084269612) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228325425) (lf 139652339056726) (lf 4228325425) (lf 4228325425)) (node (lf 811075) (lf 6789140491931134230550) (lf 811075) (lf 811075)) (lf 3244303)) (node (node (lf 7046897705) (lf 1008918473160097844) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 1022425976996937748) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 855785095008075832) (lf 909421) (lf 909421)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 16107044916) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947084) (lf 1022418281489170468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 1044943975939375174) (lf 1859787) (lf 1859787))) (node (node (lf 1155085) (lf 11543830572) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 918836583800078394) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881991) (lf 8191183108030599725068) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007735) (lf 104465953177656) (lf 1007735) (lf 1007735))) (node (node (lf 963870386017198214) (lf 14630838362) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178115550791936065562) (lf 8486529206778466173004) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701903) (lf 999877188910809102) (lf 69825498701903) (lf 69825498701903)) (node (lf 14020088513050675347548) (lf 999917870841036888) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013838499) (lf 94566053691436) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 15436021862) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 114359276273686) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375405))) (node (node (node (lf 565253) (lf 3457387) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 1144037459110920244) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784583) (lf 15235252284) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315497005) (lf 6936804524210208047140) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 119855827861556) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 123157785346106) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 720658413281001486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859795) (lf 122058139484216) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 17046741118) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 16912449614) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612375) (lf 8560117993903508357140) (lf 140202699612375) (lf 140202699612375)) (lf 115457101795695841518534718)) (node (node (lf 1026915284114751620) (lf 8855473077860397006892) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 9371954915616207143002) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 6936804518712649908250) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473723))) (node (node (node (lf 598023) (lf 3424633) (lf 598023) (lf 598023)) (node (lf 8707709974640019669132) (lf 837769594302578742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461164236816) (lf 1044959923018727518) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927759) (lf 8560081975002093977638) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 1026920779524898870) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669479) (lf 8855446063959214129210) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 936836692953399310) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 107764890763326) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684894363) (lf 1035953267547095140) (lf 12684894363) (lf 12684894363)) (node (lf 1040447) (lf 1144039658134208590) (lf 1040447) (lf 1040447)) (node (lf 1585320401323098192) (lf 7969687076654419230742) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211529)) (node (node (lf 15503646887) (lf 12482723892) (lf 15503646887) (lf 15503646887)) (node (lf 5973352521) (lf 1044959917515800588) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404901) (lf 10335518746) (lf 132506789404901) (lf 132506789404901)) (lf 3162439))) (node (node (node (lf 1646745) (lf 3408255) (lf 1646745) (lf 1646745)) (node (lf 855780697633505422) (lf 125356540198966) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14430134467) (lf 6789095450437302304780) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 108863462883376) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 981896878013235276) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 117661435084876) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956382669815962) (lf 8560117990604973473806) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466164312) (lf 8560226107782356140102) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079631) (lf 1008900880973856812) (lf 4228079631) (lf 4228079631)) (node (lf 175926021685296) (lf 131956025983066) (lf 175926021685296) (lf 175926021685296)) (node (lf 1859779) (lf 6936804516513626652694) (lf 1859779) (lf 1859779)) (lf 3277077)) (node (node (lf 15637749927) (lf 112158239719476) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 124805308399638) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 999900283084193848) (lf 892971) (lf 892971)) (lf 3178841)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 1080981565829988404) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 1022431475763118118) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 999913477223727184) (lf 1663147) (lf 1663147))) (node (node (lf 9887797121270329483268) (lf 94566926450732) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691421747) (lf 918836586618650682) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 104463000387596) (lf 135804250415255) (lf 135804250415255)) (node (lf 811059) (lf 7674737348549831868472) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 15301927012) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 1035940072535146572) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 720658413683654676) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852565098911132447113276) (lf 14898937948) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 138554572243056) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029942616103) (lf 999881586957320214) (lf 61029942616103) (lf 61029942616103)) (lf 3391797))) (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 1135032458745249844) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 1022431477910601798) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 8560118002699601379364) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 9060679732) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 12483231802) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691792317210438467608) (lf 7969669057857863204878) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007157) (lf 107764756545596) (lf 2007157) (lf 2007157))) (node (node (lf 3959644179) (lf 1008923973335646294) (lf 3959644179) (lf 3959644179)) (node (lf 68723570810925) (lf 1080981565829988430) (lf 68723570810925) (lf 68723570810925)) (node (lf 139653010940122) (lf 8560136008302017871892) (lf 139653010940122) (lf 139653010940122)) (lf 1148555360443678910)) (node (node (lf 56628540137507) (lf 837769590141796404) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035937878814244998) (lf 9372081016405773746266) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243941) (lf 8560117997202043240474) (lf 62129454243941) (lf 62129454243941)) (lf 3375425))) (node (node (node (lf 1187975) (lf 3539321) (lf 1187975) (lf 1187975)) (node (lf 11879669903) (lf 112162400469046) (lf 11879669903) (lf 11879669903)) (node (lf 132506252353737) (lf 720654015100207116) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974511) (lf 103365233573926) (lf 1974511) (lf 1974511))) (node (node (lf 5570207763) (lf 1135007169977434117) (lf 5570207763) (lf 5570207763)) (node (lf 105015642742935) (lf 9298185936127558189114) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 6789140487533087719438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800631) (lf 118760007204926) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805747853) (lf 1080990363332509798) (lf 10805747853) (lf 10805747853)) (node (lf 8523341879) (lf 138546787582030) (lf 8523341879) (lf 8523341879)) (node (lf 123709622460577) (lf 846764700942696470) (lf 123709622460577) (lf 123709622460577)) (lf 3326217)) (node (node (lf 3288670247) (lf 1026922976333217844) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 1022431474152505358) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 972867690203643940) (lf 132506789388489) (lf 132506789388489)) (lf 3457357))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731336846) (lf 138550679928886) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1761367) (lf 10738565132) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 122057602613296) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83572884127876) (lf 117656804573262) (lf 83572884127876) (lf 83572884127876)) (node (lf 8120639541) (lf 126457528238156) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057741) (lf 103363622961166) (lf 68725987057741) (lf 68725987057741)) (node (lf 13872496543862660726840) (lf 8560262136579375169606) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6375530511) (lf 7896026213243641315372) (lf 6375530511) (lf 6375530511)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 101165136543766) (lf 57731139018789) (lf 57731139018789)) (lf 3277079)) (node (node (lf 12416589993) (lf 119852807864372) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 1022407285701640218) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 972880884343177276) (lf 811083) (lf 811083)) (lf 3293529))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 90119) (lf 90119)) (node (lf 3959791659) (lf 8053702708) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921869) (lf 124807187529788) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941731) (lf 891820489096872004) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 94561490010119) (lf 11476770955) (lf 11476770955)) (node (lf 7583703085) (lf 8265123229802647207990) (lf 7583703085) (lf 7583703085)) (node (lf 65427317907527) (lf 7010555458514021908492) (lf 65427317907527) (lf 65427317907527)) (node (lf 1085498367919390896) (lf 7969840217733447778360) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5838921751) (lf 131950455947342) (lf 5838921751) (lf 5838921751)) (node (lf 101717040758936) (lf 963882478497087564) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332690034775) (lf 108861181181966) (lf 53332690034775) (lf 53332690034775)) (node (lf 1007675) (lf 127556637229126) (lf 1007675) (lf 1007675))) (node (node (lf 15100813457) (lf 9297996777246626889772) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 139653010145376) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 8560136009401529499670) (lf 134705812644037) (lf 134705812644037)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1035947767908483124) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697860) (lf 1022420481854636088) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584194637) (lf 122056528871516) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758734477) (lf 100064618266676) (lf 13758734477) (lf 13758734477)) (node (lf 12282388627) (lf 1026922976333381690) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 114358605185036) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 936849883737489464) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 16107233392) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 14362001486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 972865490375082004) (lf 69825364418639) (lf 69825364418639)) (lf 139105000063164)) (node (node (lf 88255274414891845003001860) (lf 139649520484396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 8265123247394833252438) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563297027211302) (lf 855771900465889306) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408183))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 138546787582004) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 1022435876628267088) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484269) (lf 104464611000356) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456911) (lf 918834388602028086) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 8412679170193105797178) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 7969687072256372719630) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566517) (lf 114361826410556) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111123) (lf 1144031962157006934) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198956) (lf 1135026961187029070) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690051153) (lf 118757188632596) (lf 53332690051153) (lf 53332690051153)) (lf 3227907)) (node (node (lf 11342766243) (lf 981884780365135924) (lf 11342766243) (lf 11342766243)) (node (lf 4899528773) (lf 9298240002412830916708) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 104463939911706) (lf 66527500754985) (lf 66527500754985)) (lf 3547567))) (node (node (node (lf 1253509) (lf 3416479) (lf 1253509) (lf 1253509)) (node (lf 16040583345) (lf 1008906378532208694) (lf 16040583345) (lf 16040583345)) (node (lf 1080987069898653840) (lf 6051198665889813790732) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129454063665) (lf 122056931524646) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 12483354682) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 981896874993238092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 91268994875406) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114783959) (lf 8191291225207982391364) (lf 17114783959) (lf 17114783959))) (node (node (lf 103364831690900) (lf 139647037456504) (lf 103364831690900) (lf 103364831690900)) (node (lf 139650796044470) (lf 131955757547606) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709555343520) (lf 87970997305366) (lf 123709555343520) (lf 123709555343520)) (lf 3326221)) (node (node (lf 7046766629) (lf 112155421147188) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1022407285298987028) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 828759099197292592) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3342685) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 15033172020) (lf 11611234467) (lf 11611234467)) (node (lf 59929625468997) (lf 15235022940) (lf 59929625468997) (lf 59929625468997)) (node (lf 1958115) (lf 13154648132) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 94567060324396) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 1135007169977974838) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038389123694614) (lf 7231952416195958210572) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958563) (lf 103366441533496) (lf 958563) (lf 958563))) (node (node (lf 819738705199775878) (lf 14362386518) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124558541550665770) (lf 8412724216084984234060) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690001999) (lf 114358739402766) (lf 53332690001999) (lf 53332690001999)) (node (lf 2056379) (lf 13959397456) (lf 2056379) (lf 2056379))) (node (node (lf 2886000675) (lf 11543363628) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 138553766936676) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041039229124) (lf 8191246163922941165590) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162407))) (node (node (node (lf 106501) (lf 3506535) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 1026943867054456884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062962225558880396) (lf 12349038648) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693613) (lf 91270471270436) (lf 7315693613) (lf 7315693613))) (node (node (lf 5301723147) (lf 1089588) (lf 5301723147) (lf 5301723147)) (node (lf 33538930286629) (lf 1144016568389845050) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 127552744914956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023603) (lf 999900278654992440) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 16912523388) (lf 10805780629) (lf 10805780629)) (node (lf 8389107771) (lf 15435874382) (lf 8389107771) (lf 8389107771)) (node (lf 123710025195735) (lf 96766955749396) (lf 123710025195735) (lf 123710025195735)) (lf 14093884496544902529086)) (node (node (lf 774711505958748292) (lf 9298140892434703007788) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98530627489893313900199942) (lf 9371981935014948159574) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 999887088542007322) (lf 131407143297191) (lf 131407143297191)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 837769591484006454) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 1044959922616074328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751535) (lf 122056797306916) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 963870384875814966) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 981886981401952314) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311374549144) (lf 846764700405825550) (lf 119311374549144) (lf 119311374549144)) (node (lf 2023543) (lf 8560289152679581302844) (lf 2023543) (lf 2023543))) (node (node (lf 981886983751221386) (lf 1135026961925505114) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341883) (lf 1144037459110920270) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401457348696) (lf 720660612841160726) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 127005875314855) (lf 1144014369366392884) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 1135033558257041510) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 114359544709146) (lf 66527500738601) (lf 66527500738601)) (lf 3227973))) (node (node (node (lf 1384593) (lf 3539325) (lf 1384593) (lf 1384593)) (node (lf 12819161231) (lf 117659958689846) (lf 12819161231) (lf 12819161231)) (node (lf 6107586627) (lf 720658413146783756) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488242360368) (lf 103365904662576) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013756563) (lf 1135009369739460666) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 112158239735884) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868826) (lf 7674674275065304383502) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16577650871) (lf 122058944790596) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127759) (lf 94563234906156) (lf 1812127759) (lf 1812127759)) (node (lf 4094107697) (lf 123159932829786) (lf 4094107697) (lf 4094107697)) (node (lf 811043) (lf 7305658333195195957270) (lf 811043) (lf 811043)) (lf 3178773)) (node (node (lf 11342766245) (lf 1026932871938015284) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1022431474555158548) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 936849888300892216) (lf 893027) (lf 893027)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 1532075) (lf 983092) (lf 1532075) (lf 1532075)) (node (lf 100344827939107644646129676) (lf 1022420480512458788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859755) (lf 13288865862) (lf 1859755) (lf 1859755))) (node (node (lf 9887652990688889487364) (lf 963864887317676076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030833321) (lf 112162668904506) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804653084887) (lf 101164465455116) (lf 135804653084887) (lf 135804653084887)) (node (lf 974947) (lf 7674728341350577111096) (lf 974947) (lf 974947))) (node (node (lf 963870385950048390) (lf 15033475168) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124557991190806554) (lf 8855464088253328293964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510338127) (lf 9530212366) (lf 6510338127) (lf 6510338127)) (node (lf 14020088513050675347516) (lf 14496268376) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476983971) (lf 117659287601196) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 138553901154406) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 972859989058846742) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440941))) (node (node (node (lf 1155205) (lf 3539307) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 1035953265466703924) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 16845865020) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 7231952429390097743908) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973581) (lf 126452897726516) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 125356808634426) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 6124994650483552600078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 127555697705016) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 17046683655) (lf 14563942553) (lf 14563942553)) (node (lf 4094074925) (lf 17046683726) (lf 4094074925) (lf 4094074925)) (node (lf 1144037465621479638) (lf 101165002326036) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 140204310257855)) (node (node (lf 1026915284316102788) (lf 1035922480349102124) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023060679) (lf 8486529214475047567450) (lf 127008023060679) (lf 127008023060679)) (node (lf 8781695141208057757862) (lf 7674674281662374150170) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506491))) (node (node (node (lf 598033) (lf 3449251) (lf 598033) (lf 598033)) (node (lf 8707709976289488437388) (lf 9297996782744185028662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 16846143582) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735119) (lf 96768163708966) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 1035927978913873974) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 9298167921729048674362) (lf 135802102669463) (lf 135802102669463)) (node (lf 52233044189267) (lf 87970460434446) (lf 52233044189267) (lf 52233044189267)) (node (lf 8121147447) (lf 108864402407486) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094669) (lf 1035953267681312868) (lf 10403094669) (lf 10403094669)) (node (lf 4228341815) (lf 126451891093582) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179345) (lf 693636812161368086) (lf 123710025179345) (lf 123710025179345)) (lf 3227913)) (node (node (lf 8486322021408760414342) (lf 963872580610506804) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047094345) (lf 15234859020) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659625) (lf 122056126218266) (lf 128108608659625) (lf 128108608659625)) (lf 3211591))) (node (node (node (lf 1646761) (lf 3441023) (lf 1646761) (lf 1646761)) (node (lf 1071961176731369638) (lf 126456051843126) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14430134419) (lf 828750301762093068) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 114361021104176) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243006692703223812) (lf 1035940073541779532) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279136297) (lf 119860458373196) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817037) (lf 101164599672846) (lf 53332555817037) (lf 53332555817037)) (node (lf 13872496543863466164280) (lf 114362497499206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375563279) (lf 1080958476085526572) (lf 6375563279) (lf 6375563279)) (node (lf 175926021652528) (lf 14630715482) (lf 175926021652528) (lf 175926021652528)) (node (lf 1859747) (lf 7674674279463350894614) (lf 1859747) (lf 1859747)) (lf 3326229)) (node (node (lf 11879653541) (lf 1135019264605519924) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 1022425977131155478) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 1044936279357980728) (lf 909411) (lf 909411)) (lf 3211609)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 117655797940276) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 16845684774) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 13959954512) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11610988683) (lf 94567060668460) (lf 11610988683) (lf 11610988683)) (node (lf 3959857203) (lf 9298077849736501100602) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 8191237151226128269324) (lf 122609976631495) (lf 122609976631495)) (node (lf 679987) (lf 891813887463702584) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 15435874309) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 9298239989218691383372) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087639) (lf 6789077440436839301140) (lf 6376087639) (lf 6376087639)) (node (lf 139104664527037) (lf 15570108508) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894275619) (lf 126455380754476) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 139654083887216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 65427989127239) (lf 10067083286) (lf 65427989127239) (lf 65427989127239)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 1080990361923141684) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465358) (lf 1022435875957178438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 101166076067876) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957261) (lf 138547525812276) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 675618015605342222) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389599349) (lf 7969885255928744820796) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107389979) (lf 1035945571099918422) (lf 6107389979) (lf 6107389979)) (node (lf 12685107373) (lf 1135024762163740750) (lf 12685107373) (lf 12685107373)) (node (lf 139653010940118) (lf 103364025614356) (lf 139653010940118) (lf 139653010940118)) (lf 1148555360443547838)) (node (node (lf 10846928731713944436742) (lf 918834384642424884) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8486466154191170060422) (lf 8486529217773582450784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 101165404979226) (lf 66527500755045) (lf 66527500755045)) (lf 3408193))) (node (node (node (lf 1253511) (lf 3187075) (lf 1253511) (lf 1253511)) (node (lf 12819243175) (lf 918834387595395126) (lf 12819243175) (lf 12819243175)) (node (lf 132506252353681) (lf 6493893502061884063756) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718439) (lf 104464745218086) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 1135007169977434119) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 9372026955618059157562) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961242) (lf 90169483231246) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798679) (lf 12751437886) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894357) (lf 126452897874022) (lf 12684894357) (lf 12684894357)) (node (lf 12819325111) (lf 1144052852273938510) (lf 12819325111) (lf 12819325111)) (node (lf 123709958062288) (lf 855771900197453846) (lf 123709958062288) (lf 123709958062288)) (lf 3178765)) (node (node (lf 3825541159) (lf 1080966172666970164) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1044959917650018318) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388457) (lf 1044925284241702948) (lf 132506789388457) (lf 132506789388457)) (lf 3408207))) (node (node (node (lf 1812045835) (lf 100064618266629) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176328683662) (lf 139650191573046) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 48934106587159) (lf 6789140486433576091660) (lf 48934106587159) (lf 48934106587159)) (node (lf 132506789224625) (lf 127555160834096) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 119855827861582) (lf 1237015) (lf 1237015)) (node (lf 101717040758936) (lf 131955086458956) (lf 101717040758936) (lf 101717040758936)) (node (lf 1567305453124927564) (lf 104463134605326) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 13872496542763149099064) (lf 118760544075846) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6375858199) (lf 837764093925867564) (lf 6375858199) (lf 6375858199)) (node (lf 97322144410151951708749891) (lf 126458870415456) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280644) (lf 7010609507207108591638) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408159)) (node (node (lf 15637815465) (lf 123151745400884) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 1022420479841370138) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 999902482107449404) (lf 811051) (lf 811051)) (lf 3342681))))) (node (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 3959775267) (lf 138546787237940) (lf 3959775267) (lf 3959775267)) (node (lf 51132727140421) (lf 124807858618438) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056429) (lf 936856485370658884) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 94567060111404) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 981884782378696758) (lf 7583703081) (lf 7583703081)) (node (lf 52232641372183) (lf 96766418878476) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367650955440) (lf 846777891189915704) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 84023517546404981246148614) (lf 9060679758) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416516248) (lf 981896877006602316) (lf 12416516248) (lf 12416516248)) (node (lf 53332690034767) (lf 936826793993306126) (lf 53332690034767) (lf 53332690034767)) (node (lf 2072827) (lf 8191327260602071187536) (lf 2072827) (lf 2072827))) (node (node (lf 123156108083344) (lf 112161729380396) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161600707) (lf 126459138850916) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 103364159832086) (lf 134705812644005) (lf 134705812644005)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 1080983764853276724) (lf 33538393350157) (lf 33538393350157)) (node (lf 936861435992506508) (lf 1022431476971077688) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194605) (lf 1310812) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046280383705464964) (lf 102263507337268) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 1080966172667134010) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 118756651761676) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007219) (lf 8191291218610912624696) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 1089656) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 14630469710) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 10738630676) (lf 6376054863) (lf 6376054863)) (lf 1139548161054703804)) (node (node (lf 95119098552483) (lf 8043744281021662281772) (lf 95119098552483) (lf 95119098552483)) (node (lf 47834057990211) (lf 9371927891819419615318) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777095) (lf 882793498230161434) (lf 131407277777095) (lf 131407277777095)) (lf 3424567))) (node (node (node (lf 1171591) (lf 3391859) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 139646433427508) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 1022439175163199568) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 108862657576996) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940559) (lf 100064618463286) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730988573316399126) (lf 8855401027962940342330) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159866687688) (lf 693632414114856974) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852564533) (lf 8191327249606954909756) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627467) (lf 1035947770123173978) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 1144034160575987790) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 9932865556) (lf 53332690018385) (lf 53332690018385)) (lf 3260675)) (node (node (lf 100616656707747) (lf 1008906378532012084) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436416071) (lf 1135032458745413732) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 108861986488346) (lf 66528037642341) (lf 66528037642341)) (lf 3359043))) (node (node (node (lf 1384581) (lf 3441021) (lf 1384581) (lf 1384581)) (node (lf 16040468623) (lf 1035927976699084854) (lf 16040468623) (lf 16040468623)) (node (lf 1080987069898621072) (lf 6789068428839538032652) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510992464) (lf 8560118009296671146032) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 963872583899070522) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 1008918473160114252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 96766553096206) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783927) (lf 114362363281476) (lf 17114783927) (lf 17114783927))) (node (node (lf 103364831690892) (lf 1144052852877934716) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228358201) (lf 14362280022) (lf 4228358201) (lf 4228358201)) (node (lf 827491) (lf 999887088273571862) (lf 827491) (lf 827491)) (lf 3162383)) (node (node (lf 3825606697) (lf 13690830900) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 1022418280415428628) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110232232) (lf 11812470832) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 15301640244) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 124809469231198) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 108862389321798) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 11543814188) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 1144014369366933558) (lf 16174686381) (lf 16174686381)) (node (lf 122610110882003) (lf 7674674273965792755724) (lf 122610110882003) (lf 122610110882003)) (node (lf 958547) (lf 7674701319752812838968) (lf 958547) (lf 958547))) (node (node (lf 963853893275631750) (lf 14362402902) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665754) (lf 9298167931624653324364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 8191327224318187470862) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 122059750096976) (lf 2072701) (lf 2072701))) (node (node (lf 87650737709102135901454371) (lf 1026915279751987244) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11953940559313576148996) (lf 139653278580836) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229092) (lf 108861718052886) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309863))) (node (node (node (lf 172037) (lf 3359083) (lf 172037) (lf 172037)) (node (lf 97318390292645) (lf 1080987063388209204) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027648652) (lf 1022425979681292348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8389501005) (lf 7010555471708161441828) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 425991) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286613) (lf 117660227125306) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 6789068429939049660430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056403) (lf 12348784696) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 16912539772) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 16107044942) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862875) (lf 6936804515414115024916) (lf 140202833862875) (lf 140202833862875)) (lf 14093884496544902398014)) (node (node (lf 8412490009117514285188) (lf 9298167914032467279916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 1135024762164019286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 10738679834) (lf 135805189808295) (lf 135805189808295)) (lf 3391803))) (node (node (node (lf 139271) (lf 3375481) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 102266795671606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901283135817486237712) (lf 15235481688) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211023) (lf 127554355527716) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 981884783385329718) (lf 11879587985) (lf 11879587985)) (node (lf 135802505339063) (lf 9298140900131284402234) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008925627905540248) (lf 855771899660582926) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523817079) (lf 122058407919676) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805797013) (lf 1144034161180262490) (lf 10805797013) (lf 10805797013)) (node (lf 516151) (lf 125352379449422) (lf 516151) (lf 516151)) (node (lf 1585320401457348688) (lf 6789095455934860443670) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3383707)) (node (node (lf 12282290339) (lf 918836583665713204) (lf 12282290339) (lf 12282290339)) (node (lf 5973286981) (lf 1135039055815180400) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 8191327230915257237530) (lf 66528037642313) (lf 66528037642313)) (lf 3260741))) (node (node (node (lf 1646737) (lf 3359103) (lf 1646737) (lf 1646737)) (node (lf 16040386703) (lf 119858981978166) (lf 16040386703) (lf 16040386703)) (node (lf 6107586579) (lf 6789077436038792790028) (lf 6107586579) (lf 6107586579)) (node (lf 13577312604388730732592) (lf 104465416306736) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161240211) (lf 112159246368844) (lf 14161240211) (lf 14161240211)) (node (lf 3825655861) (lf 1135019264605536332) (lf 3825655861) (lf 3825655861)) (node (lf 1126021967331803290) (lf 828740402936217614) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 66528305946681) (lf 127556503011396) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228079639) (lf 11543150636) (lf 4228079639) (lf 4228079639)) (node (lf 1441185969646010416) (lf 125358956118106) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1876195) (lf 91269531746326) (lf 1876195) (lf 1876195)) (lf 3195157)) (node (node (lf 11879653543) (lf 1035940071326974004) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 124804502618132) (lf 5302231115) (lf 5302231115)) (node (lf 1007725) (lf 972878685319921720) (lf 1007725) (lf 1007725)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 1400971) (lf 16912449588) (lf 1400971) (lf 1400971)) (node (lf 114912724082885) (lf 1022431475628900388) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056395) (lf 972891879459455056) (lf 2056395) (lf 2056395))) (node (node (lf 9887797105876965343236) (lf 1026915279751708677) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030833297) (lf 8265060181606887161914) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881943) (lf 7010609501709550452748) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 882806688208945208) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 15033491552) (lf 1253401) (lf 1253401)) (node (lf 105016045559987) (lf 1026932873280389196) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523620447) (lf 122055320911886) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675216444) (lf 122060286967896) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013854883) (lf 119858310889516) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 139653412798566) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 8191327228716233981974) (lf 1892455) (lf 1892455)) (lf 3457325))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 103915460059277) (lf 1080989262411497524) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784527) (lf 1022431477373730878) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980517101) (lf 7674674287159932289060) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 131950321729588) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 126456320278586) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 6789077437138304417806) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 8191210156016643063868) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 17046757502) (lf 14564139161) (lf 14564139161)) (node (lf 8389107765) (lf 981902372551442510) (lf 8389107765) (lf 8389107765)) (node (lf 123160269373654) (lf 7674692292762348781588) (lf 123160269373654) (lf 123160269373654)) (lf 140203773386943)) (node (node (lf 1368103) (lf 1135001672419835948) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 9298194960918998990938) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 828747000005984282) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875))) (node (node (node (lf 598057) (lf 3473785) (lf 598057) (lf 598057)) (node (lf 11879669927) (lf 9371783759039157452854) (lf 11879669927) (lf 11879669927)) (node (lf 132506252353741) (lf 15571116136) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 8560118003799113007142) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 1080963975053443126) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 9371954898024021098554) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 999887087736700942) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800679) (lf 7969930293024530235454) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684845205) (lf 125353386246244) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705591) (lf 1135033558256894030) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 84672461881366) (lf 123710025179297) (lf 123710025179297)) (lf 3260681)) (node (node (lf 1384489) (lf 981886979388424244) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 124805308334094) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 127553684439066) (lf 132506789404873) (lf 132506789404873)) (lf 3227975))) (node (node (node (lf 7379454317793767374980) (lf 3473791) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071953479747289230) (lf 131953610063926) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14698569923) (lf 936836692819181580) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856721) (lf 118759067680816) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182836929063844724740) (lf 1089614) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 123158993305676) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 7010609502809062080526) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466033208) (lf 972886377337913414) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375858203) (lf 1135001672419278892) (lf 6375858203) (lf 6375858203)) (node (lf 175925887434800) (lf 138553095848026) (lf 175925887434800) (lf 175925887434800)) (node (lf 1876069) (lf 828744800982728726) (lf 1876069) (lf 1876069)) (lf 3162391)) (node (node (lf 12416524453) (lf 1144026463994478644) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 1022431474689376278) (lf 14698520779) (lf 14698520779)) (node (lf 909387) (lf 12349341752) (lf 909387) (lf 909387)) (lf 3227993)))) (node (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 1135024762163740724) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 1022431476434206768) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 118757993971800) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 1135001673158066220) (lf 13758472331) (lf 13758472331)) (node (lf 3959873587) (lf 12482887738) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 107761535320076) (lf 122609976631447) (lf 122609976631447)) (node (lf 111830139851395718072385586) (lf 8191246182614638837816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 15436128358) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 9372026965513663807564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451407) (lf 6936651393026784149524) (lf 69825364451407) (lf 69825364451407)) (node (lf 139105000128748) (lf 127558247841886) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 55528894341157) (lf 131952938975276) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 16912449656) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 122055857782806) (lf 57731273252903) (lf 57731273252903)) (lf 3473717))) (node (node (node (lf 122887) (lf 3457393) (lf 122887) (lf 122887)) (node (lf 103915728511117) (lf 126451891093556) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 1022439174492110918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676941) (lf 7010609514903689986084) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 139646432870405) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930791) (lf 139650460008506) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297584074776) (lf 82472901722126) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131109) (lf 8191246184813662093372) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738707987) (lf 1080981567373705302) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100906021037) (lf 1144031961552699470) (lf 139100906021037) (lf 139100906021037)) (node (lf 139652943790294) (lf 104463537258516) (lf 139652943790294) (lf 139652943790294)) (lf 1148555359906676926)) (node (node (lf 10847144904496058220550) (lf 100060793061428) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035945575462789254) (lf 9298240000213807661152) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 57731273498665) (lf 7010609509406131847194) (lf 57731273498665) (lf 57731273498665)) (lf 3440961))) (node (node (node (lf 1384583) (lf 3219847) (lf 1384583) (lf 1384583)) (node (lf 11879637135) (lf 9298077847537477845046) (lf 11879637135) (lf 11879637135)) (node (lf 1080987069898653896) (lf 6789041407241773760524) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1958119) (lf 108862791794726) (lf 1958119) (lf 1958119))) (node (node (lf 10134659219) (lf 1135007170716205110) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1135009369001230394) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357895706) (lf 6789149494732342476814) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986798647) (lf 122058542137406) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684894349) (lf 1135033558995271782) (lf 12684894349) (lf 12684894349)) (node (lf 140200551866551) (lf 119861129461846) (lf 140200551866551) (lf 140200551866551)) (node (lf 1013431976446263456) (lf 882793497961725974) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195149)) (node (node (lf 7046766631) (lf 102262634922036) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 15234875406) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461640) (lf 828753601639153702) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457359))) (node (node (node (lf 1812062219) (lf 1089543) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 8486466144289054965814) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 7010501415318493364236) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919587536) (lf 7010609525898806263864) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691192343) (lf 123154362794062) (lf 3691192343) (lf 3691192343)) (node (lf 12416630952) (lf 13691191372) (lf 12416630952) (lf 12416630952)) (node (lf 1567320846489067610) (lf 7674728318260832927758) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1024123) (lf 999907975236386886) (lf 1024123) (lf 1024123))) (node (node (lf 6375858191) (lf 102266124582956) (lf 6375858191) (lf 6375858191)) (node (lf 13356277955) (lf 131956428636256) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 7305757412386998288406) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490079)) (node (node (lf 15637881001) (lf 125351037091892) (lf 15637881001) (lf 15637881001)) (node (lf 981896882577490058) (lf 1022425977399590938) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 614443) (lf 12617777212) (lf 614443) (lf 614443)) (lf 3359067))))) (node (node (node (node (node (lf 548875) (lf 3539291) (lf 548875) (lf 548875)) (node (lf 3959775243) (lf 14362001460) (lf 3959775243) (lf 3959775243)) (node (lf 44535388872717) (lf 124808529707088) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 999906880153960516) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 837764092583575557) (lf 10403045515) (lf 10403045515)) (node (lf 7583703057) (lf 9298140897932261146678) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151174) (lf 6936804511016068513804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085497268139327664) (lf 8191201146618365050936) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118209782161559) (lf 138547525812302) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 9298140910026889052236) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 8191291195521168441358) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089211) (lf 8560262142076933308496) (lf 2089211) (lf 2089211))) (node (node (lf 2617548835) (lf 918828890037256236) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 131956697071716) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 104463671476246) (lf 128108474179749) (lf 128108474179749)) (lf 3260709))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 119854821228596) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707800064226900869260) (lf 12348842040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501029) (lf 14899478622) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 112159112134708) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 102262635085882) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 9395994636) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023651) (lf 114361557975096) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 983047) (lf 12416393367) (lf 12416393367)) (node (lf 4094124085) (lf 15033172046) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 7674584206371291693076) (lf 8523604055) (lf 8523604055)) (lf 2089087)) (node (node (lf 125905424130211) (lf 8486466138791496826924) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630151012419) (lf 9371954913417183887446) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805324288167) (lf 936836693758705690) (lf 135805324288167) (lf 135805324288167)) (lf 3473719))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 130304812884109) (lf 1144052852273938484) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192781) (lf 1044959922079203408) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 114360215797796) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 12214902838) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091763) (lf 963872582892437562) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008925627905540248) (lf 84671925010446) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980549861) (lf 118759872987196) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 1080983766396960858) (lf 14698111115) (lf 14698111115)) (node (lf 4228341815) (lf 1080987063388209230) (lf 4228341815) (lf 4228341815)) (node (lf 53332555800657) (lf 122055723565076) (lf 53332555800657) (lf 53332555800657)) (lf 3416479)) (node (node (lf 12282306727) (lf 1080963973643681844) (lf 12282306727) (lf 12282306727)) (node (lf 5973286983) (lf 9372081021903331885156) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 7969930273233320935450) (lf 62129454227529) (lf 62129454227529)) (lf 3178821))) (node (node (node (lf 1646725) (lf 3473789) (lf 1646725) (lf 1646725)) (node (lf 12819194023) (lf 100063611830326) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609772716176) (lf 7231790286609372577804) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 101166881374256) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 1080966174210916410) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1026932871938031692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 6936804512115580141582) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577781975) (lf 118760409858116) (lf 16577781975) (lf 16577781975))) (node (node (lf 103364428988556) (lf 837764092583641132) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228358193) (lf 138552827412566) (lf 4228358193) (lf 4228358193)) (node (lf 843875) (lf 10738647062) (lf 843875) (lf 843875)) (lf 3211535)) (node (node (lf 7046832169) (lf 981896874993221684) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 1022420479438716948) (lf 15638077641) (lf 15638077641)) (node (lf 1080992018976014504) (lf 846777895753318456) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3260753)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 15435874356) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 1859744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958059) (lf 999907979665588294) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 11543085063) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 9372080996614564446262) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 828739303424589836) (lf 119311441748119) (lf 119311441748119)) (node (lf 958515) (lf 855785090444673080) (lf 958515) (lf 958515))) (node (node (lf 7896026202252887867526) (lf 14630821978) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 9371954907919625748556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510338135) (lf 118756785979406) (lf 6510338135) (lf 6510338135)) (node (lf 68727329366109) (lf 127557308317776) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11208532131) (lf 1035922479140945964) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 131956831289446) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8707908163813707907236) (lf 8560226081394077073430) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326247))) (node (node (node (lf 303109) (lf 3391851) (lf 303109) (lf 303109)) (node (lf 103915728511147) (lf 1135030259721961524) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523139599) (lf 124807186972732) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389500973) (lf 96768029491236) (lf 8389500973) (lf 8389500973))) (node (node (lf 79174434898054) (lf 1105972) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638464533) (lf 119859250413626) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 81373390077966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056371) (lf 8560289150480558047288) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 17046683653) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860085) (lf 983118) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862871) (lf 7674674278363839266836) (lf 140202833862871) (lf 140202833862871)) (lf 14093884496544365527102)) (node (node (lf 1026913085091496068) (lf 8855464070661142249516) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217821732469624815622) (lf 9372081014206750490710) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 96767358402586) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440955))) (node (node (node (lf 204807) (lf 3408249) (lf 204807) (lf 204807)) (node (lf 8707709976289488486540) (lf 7896044233139708969014) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901350691461298454544) (lf 1859676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735143) (lf 6789194543922755797030) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 1008906381149601846) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 8412724206189379584058) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866572952) (lf 882793497424855054) (lf 123159866572952) (lf 123159866572952)) (node (lf 8121147495) (lf 127555966140476) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805797005) (lf 1035951068658057312) (lf 10805797005) (lf 10805797005)) (node (lf 8523341879) (lf 1135032458745249870) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 6936669408524805292054) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178761)) (node (node (lf 127005875298467) (lf 102259816349748) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028805) (lf 1144052852273938552) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 999883785980575770) (lf 66528037642281) (lf 66528037642281)) (lf 3342661))) (node (node (node (lf 1384601) (lf 3383707) (lf 1384601) (lf 1384601)) (node (lf 16040583311) (lf 123157516910646) (lf 16040583311) (lf 16040583311)) (node (lf 14698602707) (lf 82472767504396) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074449) (lf 107763951239216) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 13691314252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 1144026463994495052) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 8191183109130111352846) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 66527500640313) (lf 7969930297422576746566) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375563287) (lf 981879282806980652) (lf 6375563287) (lf 6375563287)) (node (lf 175926021685304) (lf 126458467762266) (lf 175926021685304) (lf 175926021685304)) (node (lf 1892579) (lf 96767089967126) (lf 1892579) (lf 1892579)) (lf 3227925)) (node (node (lf 12416524455) (lf 1080976068271767604) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1044959918052671508) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 101165807927352) (lf 893003) (lf 893003)) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 17046683700) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 124805576359972) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 114359947460688) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017446539126980612) (lf 1035922481355735084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961228892078224) (lf 8855355991966666555450) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441649815) (lf 103363488743436) (lf 119311441649815) (lf 119311441649815)) (node (lf 974899) (lf 107764488110136) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 15301910628) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559979) (lf 8855473095452583051340) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909938767) (lf 127552879132686) (lf 52232909938767) (lf 52232909938767)) (node (lf 14020088513050138345532) (lf 127557845188696) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8338730055520019054755) (lf 123156845821996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 16107110512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65428391796839) (lf 118757322850326) (lf 65428391796839) (lf 65428391796839)) (lf 3375413))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 125352379449396) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104501263) (lf 15235317828) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177933) (lf 828752497564123172) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957263) (lf 8926462004) (lf 5435957263) (lf 5435957263)) (node (lf 93091568007182266614972436) (lf 131953878499386) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769431) (lf 7305586271203111387150) (lf 66526963769431) (lf 66526963769431)) (node (lf 9224480056518695862450) (lf 104466221613116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 981902375571374166) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 1008923970718318670) (lf 8389107757) (lf 8389107757)) (node (lf 1144037465621479638) (lf 7969840197942238478356) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1148555360443678942)) (node (node (lf 56628540153895) (lf 9372080991117006307372) (lf 56628540153895) (lf 56628540153895)) (node (lf 963880284776317062) (lf 1135026961187274842) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 8191183115727181119514) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 79791760605869320014184452) (lf 3506553) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819243179) (lf 918834384776822838) (lf 12819243179) (lf 12819243179)) (node (lf 123709085556881) (lf 16846225512) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114734831) (lf 101166210285606) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812111379) (lf 1080963975187660854) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 1026922977675739194) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905947) (lf 10738581518) (lf 52232909905947) (lf 52232909905947)) (node (lf 8523800663) (lf 114361960628286) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684845197) (lf 1135032459483644004) (lf 12684845197) (lf 12684845197)) (node (lf 8523341883) (lf 1144040757645852750) (lf 8523341883) (lf 8523341883)) (node (lf 123710025113761) (lf 828750302433181718) (lf 123710025113761) (lf 123710025113761)) (lf 3293449)) (node (node (lf 2751782949) (lf 1008908577555300404) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 936826794463068174) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 747687708834709540) (lf 132506789404841) (lf 132506789404841)) (lf 3342663))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 1071961176731369614) (lf 12214796342) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14698569875) (lf 999887087602483212) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856689) (lf 11811913776) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243022086067363844) (lf 1105998) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3825639449) (lf 125358016593996) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605901) (lf 8560136005003482988558) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643491687329514818043960) (lf 8191327255104513048646) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228046863) (lf 100067101294636) (lf 4228046863) (lf 4228046863)) (node (lf 1597507) (lf 139652607492186) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 8191183113528157863958) (lf 59930430971941) (lf 59930430971941)) (lf 3211543)) (node (node (lf 15637749925) (lf 639028) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 1044959918186889238) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 855787294031331388) (lf 909355) (lf 909355)) (lf 3277145)))) (node (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 33538124898341) (lf 1008926169741606964) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323533) (lf 15235153968) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 999917875270238296) (lf 7584194661) (lf 7584194661))) (node (node (lf 11611021453) (lf 1144008872412823596) (lf 11611021453) (lf 11611021453)) (node (lf 12550856883) (lf 981886979388588090) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 108861046964236) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 108863999754296) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 15436144742) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 1135019264605880396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087631) (lf 82473304375316) (lf 6376087631) (lf 6376087631)) (lf 1139548161054703804)) (node (node (lf 88253503491431971867082756) (lf 11543707692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 17046683768) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 127553416003606) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522869))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 130304812916909) (lf 1135033558256894004) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 1044959921408114758) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 7674692301558441803812) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956877) (lf 139646432870407) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 8043744288718243676218) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900407449987383320) (lf 720660612304289806) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121131061) (lf 108864268189756) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738707979) (lf 117656804851798) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 1008926169741606990) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 108861583835156) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 10847144912192706764806) (lf 12214255668) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1035945575395639430) (lf 9372081019704308629600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642343) (lf 846761398515499034) (lf 66528037642343) (lf 66528037642343)) (lf 3473729))) (node (node (node (lf 1646727) (lf 3375485) (lf 1646727) (lf 1646727)) (node (lf 16040468647) (lf 12214452278) (lf 16040468647) (lf 16040468647)) (node (lf 1008921229187940496) (lf 78074720927756) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089199) (lf 114360350015526) (lf 2089199) (lf 2089199))) (node (node (lf 10403094675) (lf 102263641718842) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1144016568390189114) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584816600607743361050) (lf 7305658328797149446158) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7986667575) (lf 8560181070686570725444) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684796045) (lf 1135039056553410672) (lf 12684796045) (lf 12684796045)) (node (lf 17114325179) (lf 123159664394326) (lf 17114325179) (lf 17114325179)) (node (lf 123709958062240) (lf 936836693490270230) (lf 123709958062240) (lf 123709958062240)) (lf 3244301)) (node (node (lf 3288670245) (lf 1135009369000722484) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 16845488142) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110461608) (lf 1044926383753330726) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490127))) (node (node (node (lf 9597722763) (lf 138547525812229) (lf 9597722763) (lf 9597722763)) (node (lf 3288703017) (lf 963870383869182006) (lf 3288703017) (lf 3288703017)) (node (lf 52232775720983) (lf 90169349013516) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367919587504) (lf 7305757431078695960632) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5838675991) (lf 126452897726542) (lf 5838675991) (lf 5838675991)) (node (lf 12416630936) (lf 138552156323916) (lf 12416630936) (lf 12416630936)) (node (lf 1567320846489067596) (lf 107761669537806) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 1040507) (lf 13288308806) (lf 1040507) (lf 1040507))) (node (node (lf 1288081174635429910) (lf 7896044227642150830124) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 13624713411) (lf 15033368672) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 7969840199041750106134) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359011)) (node (node (lf 8560118009301034123428) (lf 126450682937396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 1022435873004388378) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 999903581619077182) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p28610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1964109835b04f5419e32b8738a0cb19542d850639eb61ee2830c33b04a1417e41f88228b3f193c2cf475390961d4c02b505d889e40e681c8056a0b7208442988648eeb216c3ba4c4182623102422c863108a1a723aac75500ad41663f9876d90ba1db282bc4f7161d41561e684bea0a71d743a8504f89ea413a828c485086e23e2827c4f715e9413682685030a0a141c59e504da09a2d2c28b8ba6a09b146428e8b3697472cfc2918ba2a0972e942858b44a09314342888b34a08f2dd45c084f315fd411622d80748f4b214c3d250438d8a211e42988470d391e6643187988feb212c3fa476590b61d92820c7e30ebb21743ae4c578266310606680749837315c60d859d188140fe0678074813f027c127503d89ea2db23c2c05703421e143a847558eaa03cc41a87709f2f015c7cb87f6a07340e43a9503b8fea40e642587e4a06f3cb41b65035826a01d2819c20306620c3a818c28d205f196413b47b5861e1ed4270438588de0e141db501b8e1213b4275860d203540b680884ef0c3611dc23a820f2057082c0145029819e06140388464905f0cec4175027854e0a947e24fcf8e0e197c7e747b58f6a1f0c4034f598e0e1b8432d87388ffb3d643fe42c58dbe0b12812c203040a067a811c0cd03093ff67fe87388fdb214c3f647df90321f7a810c7c30f6920a641f88289f471c0c1aa8fa290db21b43d5872b8dfe1cac34b830aa03f3d6c42f501d8cce09f4139501b8d521cfa7b3c703068e3e8a407c703069204ec407830d0bfa3d9a80cc7030276142426e501780e60a5a407c3491e5d1d363fe874d101e153280ac8631021168e2b385a2a0271b543278728a023184435884ee858b040c162500f8752167a806c0c3015d402e2ef900983f20c12803c3e300e93f263858f2706423ca415282a71f9140167cb80569e4f1c2c30c821704323c9a801c70b06be1cf2800c74d0f213ffe31b867c9ffb1aac18e4ffb8c961ca27fcc6590d0520c641885fe9fef195c39b4ff58e421a8c2744ff38dc61cda7f8c6fd0dae1cb27e3c70b0d6a0a941538fc709e13fb63858fed09d53fbe385814909da13ac30c8fed8d6a0c8a3a3c74710c13fae22186689fd31d3442f87129fcf084c30d4fe59f8a186a7f1c70b04260d7c32f831d0d561cfa7f0c21306763f7e32280a3049d3f7643787fc8e5f1bfc3974fdb8ca61cba7ecc3711faf218443187ba902f1b6439647498e92205a264c0e5022513162628071099112c6385835f0e7d12ae25886a909553f567d38fd38dfe1b54327872a9fa307ec2f14fcf86be1ce27e6c3610e7120b63a6882d0bfd20163a4880488c714741f886530dfe1a24346872908c613627e5c8630ffd3f261fd8fc787f200a27e2c3f707e600a2231c4630ffd3f0e19e864304953f061418666904f209c4394fbf8ae215cc0144fbd8dae148c39447d9907e1f627ddc6410e453ee6430886310713ede79588369f6b192c7d9c6ff0e553ec614186689f5f15b4363863b0b193eb610982769f5715b431f8dda9f53028c1264fa79f3621b2413c853104d0bfe17f85fe8b470ea42d14fa5814609427d1c29d06153e86094810a8e531bfc3944f9f88de12ca7cec7fd1f3721bc42f4f9981ba03e27cbc8350ea93e5615186b701d20b8a7c9c37d07713e4601b81eb031e06ba7c7c2cb05f53e3623784ea81c3038c07086b69f17042c375810c9e471ba47914f8987b211827c3c6ab0d6a12a2250c5a907ba12822d5c56f0b56186a7c2c18f035938460258f849c13376c30d87090295380e7018e1107863822701c3c9079e380a7c2c383076d3c8679083bd1f070f5c1ec84229bb71c2c106861a8003001c000838a9baf375c6ef81d71bb5375e0ee81e31bad128602484a09f0301240f780749eff197c1b14f7d841219147bdc3f50c3512860e980270775126e250849b0d6d3de602583dd00e93dde71486631c351e1642e8784802701240094f7383d63dca7bac13103093dce024818f03a53dc67b88db1029e321a7b8c15d02a231c2009c1d3002601d27b7c05707561d3c3e8c85b0fa13db622980749ed71bf47b484dd061a1ff4347874d10be1c627b4c6fd0f561ecc3a6874910be201426d84dd0d1a17bc38c4f678d36137a7b2c7050c761b1c38f4f638dfe1b641ac87309ec30f9c03a4f5f90be1d343d58843061617ec34e45eb8bd617c434e830b1ebb211c42987ae9eb721bc3d54f5990de203a231c74710e1117622e806d08c53c9679284f09eaf11042a64f3d8aca1b143158f3c9eab0bb41b7458b8ada162a7a9c6eb0d6d3d4613e82289e9f1c241fa84ee9e9b1bfc32983f10e521a5426c47258e0a19041fa87250d4613ba7a5c8790f830dc43a5c74b0f813d2609d83129e8f3cac407417f820605fa7a2c6c30c5e0ce43894f3f8dfe3d123d6c6ff1e7e1d3442f8f390f5a1d1c4388f458e5a1cbc34485e90e253ce6186868f1e713d0e4388f4190c61eb279fc6ff0f5621b418686970e593cf60ce857e9e770be41b74f39861e17c43894f3787c61792417c20d063d0bfe431882e85fb0bfc03782fc9e6b1aec31687129e6712dc3688f318d7e0be437a4f2f8e0204ec1874f2d8f723cae437886c9e5313bc35a83209e4f13bc792c47508ee00a2791c56f0cba07442da4f2187060efa78fc6e50e7d177e034806f052d17762ee80730bbd) (ReplayFast.packedGroup 6 0x43b61cf90eb8cba16ba874c29b065e4392873c37d076d152627c90ab0882152443450e58e26407c18650e38cb61b841ed83e90b5d438632d86e10b6a16bc0f885e6a1bf060c2b150dd9c36384c2198cd6a1b703947c550d99f96136286bc38b0f9e015a86ac63b0d8e1c72869ce211c2612046b350d18c7a0e4c2c550cf908a21c285cc63b217143363a3884ea197049c08550c9826a133a863c6bd0b761bca415c20d06411fbe0fe85e48fbf07e417d448b87e211a4412882b1f961f7c3f784e1087a05ac24550c584ee09e410881d2a18707743a950c184260c7285ed0bd09b942fe79c8f1c9db3361c2408ed8a17b3e7438c50bb83d2076c41a50b98d8e162a85bc087201942d604380aea167181c38e50b18cbe3fca857c4f320b942b632f873ca15713e4854c62d0e21429e35d909d8c5a13dc8358f9d0e2115263a48548a133190438e506b88d213dc82ec3ef09b140ce3068736a05b07cc0d9502583f61782807c3f109b13ff6072810a9feb0fbc26e4fcd8a563e9623784e89f1f189c38c4f4d896e1bc27a4ce610b3a3bea79cceb10dde3c52794c5bb0de13c963a087449e43010c82e4c41805641aa437c70920591ed638187b490c707d4180485d851642622f6c7091e4917ae2f685ea90b71bf479c48538db6403a428c7091fe9212e3838ffc9093012c79048438e163ca241fc51d1e9920f63818f48906b159c84e48338e0e3f322cfc5670b3d20c60fc8c40904300bc812481f8e0640ca40cc1271f1d205e3228fa4901b1bfc40b430f8e060c3a2bdc5650af5068601781a0834700bc0d1419f805e067a1c5c03107150e36018838c812f00ac04b40938056024a04ac02b012902660158098820b00fc08240f5805a03d2056c03d015906f602081bc837701040dd41c18082070207bc02d01ed0e3e018838e837f01040df40f3805a03ca1d6c04307590ebe02183ae8757010c1d543b180860ec2396c6ff0e5916862b385a08fcf218c40f475990de1d621bdc86f06f51d5e43787568f4321bc3d0400d906a00323e6c8350f991e1e41a87868ec320d43b047d5906a1f9a3a1c84b0e851f2e42587ca8edf212c3b747c390961f523d4c7c30f511e7e3e1879e8fdf20643f7477d90321df2405c83f1061063641f818c8ff720fc41e47e990a621423cdc8530f351f5e42988208f6f1edc40547cf8f6e1f3a3e4c7b70ff51f163db87e88f1b1edc3eb478b901a1e323c4c80d0f111e0642e87c88e83216c3a0477f90b61e2a34ec8490d391d66421869c8bff20cc2ff437b8f8a0dea0c6c78103191d5e3bf818c80af1d6402b47518eae015a3a7c75100ad1d163a78056801b1d1400647438e8600323ffc52106ae04ec186869b0dfe0c3c2fe86970bee1cc443888630ffe13827edc6ff1fb50c2e381830a86271c0c189430d8e060c32188c70306211c4637e87108e331bf438c47178dfa1c5a79ac6fd1e691cc637f873089bb1c0426e44e18e02138226cc70109b1136e38084da89bf1c0426f457d8aca15f22bfc5650afd425e0259096a12b011484a4fa1808e3e82833c70720cd4036022900ca0cb15bc83250818c6e42021c2c04b070920be385882ea06308248184ff78e0e3fda801c65f20053fce3838ff29f17011c7c54f99806a3e627c9c04b1f253f0e1068fc28993011c2644fbb8e0a3eea7dec6531f793e363848f8c9f0b07ac7c244a183e212820e9c04903a50eee02583ba877f012c1df43b980960ee21dbc04b076d0ef602583bc8e771c1c39d47398e0e1ce239ec7070e791cde38387368e7f1c1c39f4f1f8e0e3c7a0d6c037035913b638484ec89d71c2427543238e160c8a278c70909e113a638484e889df1c2427747218e0a1c820cbc573032d16d62b785b4821b011c086410f808e043a089c047022504460238110815f011405740a58066029207cc03501f1042e023810a8b1b15b42c645918ada16422d9c56f0b6516c62b785b08b5f15bc2d741ab806e06aa0d9c037036506be01b81ae836300dc0d8439780720e5a1cac03907290e6e01c839a873300e41cc439d80720e7218ec70b06390c7e385831e86431c2c1904f458dfa3d122c7c56d0b1d164e2b685928e471c14391471f8e0a1c7a38ec7050e39426e022909aa11f1bf48475015806e4052839c63920e54046384901098ff08941108c7e8e831d0400650a58aaa131a82ec3c520b9428e045861a88e311c42398028a143009400e83fca13f05a40b180810149427632785a0a137031484a50998412031406582751ee6093284bc3830771425604580aea127084c1ad8276a12301140248274a11f1c043818acca11b14a42938b3aa11718ac0ce8228a113012c255508787da110421d501580ba00640d74da5999e35740b58da49b5336a46b1816b19a53fa637e8fe8a0033cac40e4861a02a2182436c6fd10d91eae80087aaa10b1b0431387138dfa1c4a3cac83f0f29420e7208d3b055e3a2a840c03300721154216507f8f4a219283ecf2d06dd1c5637e87149f3708bc30d486d8e263e6c43647dd907e1f7283dc3511fa941e628c87289fd33fa43d54fd58dfa3f54389507785360aca411c2b30f3b208c41f879ca0eb080c1948f66a0e700cc01b828d20e3082412647939042214c3c9506f85320bb4160506d8c1e1a0a7aecf5d0d39414e8298056a0d7015c8298098a0d3)) (q (ReplayFast.packedGroup 6 0x21e47d952778a563e3293ac34f1f6549ce2dc86491f8149c62959102a4df14242a5526d9f6649ae2fb830aa4d31bcc41dc7e9107508a61418228a0ef0be483b5267853e0c727e0c6251f81499632991c8a4c7174432a867ca4c3195c7f9525fa3363eca3cfd1bf05321e7a92ed101072a0df4254525b8a5a1cda92cc1f70365495e1f1839ca4ab192c1a591c8a4a70ea47de852310ea49463ee8438a49f0bc41a39075249b418c1b6524b85060db2924c64b0c46111c332524784060c2a916c64b0d9a17149168fb2a48b0d640bf523384fa48ca91cd23910e91f9e3f38838a48746d443952418b8a15f491f86f28af717142bd523f8fce213a91ec1332477033c0c252398ff6199a91bcf2b0e5148d6361832f0e253ede7db8728a46706641255231829248be2378f4ea45b3edc332522b932e265427a89a0a4530abc0cf522781d2039c35b522581aa03d2216c42d0c0e1092911c2a5042e0c82910c3c306f203cc8fe838aa43f16740de521d8c7e163290dc0030129486609381ef059e0c023c7c78d0f1d160601580bb0e89106e2c0841b072d485e2d283b8a42b182430c8428a42719d4337861aa3770f8c31b91baa3f318cc2f14f6f87ba16a41dc47838cb61cfa2e3d1f91ede389a2e0c041005e061c2e081bd0efe1e0c3a285c7034148361c587cf0ec53dbe8fc90b121fe198429f920d1ede484c70d8f770a8a388490a85e4a42742c441991f91ede198490b8069018a044490952178a7e11927b7d20d23f23dbc70d8f770a8a0fa47104f6f878201cc038920d050e0a148fc83e507b20f7c2898833060637d47108e131c16485c090804306f200c47b752179c4211f4709519d80e64672909d21319ad3d267a48f16a42b01bc263521382f2359a906d1f9216248349088cd702e605e46d68d6710661322004c0090375484632f82610e7948368fc8de4a41747f40795207826606128fcd1f924164834903520f8a7e47fa906d0b10a7e1312905d0b10a7e482c892c133224a47ea905d1f91e1a3c542a38f18a40f481c2a285431e2548261ee83bca40f3c242a08f0aa40b18043068428a407267c25b8992a40319148a851ff80e206128fec7cf0ee547ee09984cca3f314fc8fbc661205147d67ad91f38f720dba3c2c6631e39170601785c10b721e128f8c07300d611928f7c3c90ea547b67aa8fd723d7188436183350e25365e15d8103231e365a8f4c6e90cba07442d8441f8c0e186412542e7882e107c30d42df85ce1aac16f51bb8b020e5a05fc0bf2375479e07586b6a3cb035407942d38b0a06ba164c2d305921ada8f1c5a90bc947861e084cea3bf460407951dd8b0e0e628edc0d701e5476625183b6a3af1db407951d58efe1e0a8e9c75d0ecd474603c80aca39f160c1cc51cd80fe02fc057472b9e563d6c39551cb8f761ee47a08f2b0e55472638191c710161ec443a872aa38f1a4c34c91c59f66470e7a1830aa38307cc0d751bf85320bb415951bd819a3dd2803c039200d25d638591930e161c148de89df065225d28dec70b0e0a0ccc1938982a37701fc05251b996f613d45b751b788de12b28dac7e90de546ce36286bd142546c62f48fb2a35f1d6442651ada0b615ea8d5c697061546a60968304a34f0b2c08851a580d601a418249b5a34a26d41958980a34b0cdc1948adca3472e7c35f8a16a34311c4256519f8daa3f4c413859ea33b01c4181519b8fd221ca8ccc187033d465e11c81aca32b0e642115193866e0cac19a89669e8f3d1c2a65191841a0c7a8bec29f22f9463e09281108eef03d43b68776a31b05ac666518b8f360ad28c4c6090641461e19f9128a2f30d348bc518586be084c7e786ab0645460e35d8714a3031d843b8517f85360c9c186517d86b645b28bbd00522ed45ee366872ca2f3040c36f9168a2530d7c89451778fee12ea8bac213063d45ce0e882e8a2c70d448b151718c5a1c5a8b7c0e5021945b61098322a2d71a542fa84d8a2d30bb48b3c29905854596106833b0639458e43b88690e5e1cb42f486890e21458609d834910b5457e08182c2952f2a942208a9690b70cac42d515d8d9a45228adc3e90bcd45660ce86c50af9455e1ac880ca25717f4189484ba256212c38f48338dca197c41951558412093a8a9c20904ed4546104861aa29f04ec188514d833a0aca258c65f096128064f7844114013d5619a8f54a2970bc437a47a98f521a728a4c7111f4e1cb28a1c6c30c5e450a7b1c6531ec5451e091810aa28b1b9c2d8514386721c628a0c6c30e2944fe10183311ecd44f63f486f4a2771aec5cb513984fa3f82162c29d058944de35d90aaa26b1864127513388d22d8a898c29d061944be09481108f3f1e7c34e512d8b6e1632425c6010c12212a895c69f0d4a1ce4307831ca253197c109884aa24f04cc267912580da0612891c5fd09c1448609883029dfb120477e48578e92215a88fc06908cd447629483511fb520ae19d882aa2370494085511982923f2288bc3f521f944560a48f4ea227190c888c3410e3d443e1948203061d44363f487aea2170c641b1510986924392883c213064140e681c844ca20b189c3608710a2070fd4274510187020e5287fc6e10cb61cda87ec645014610a287dc62f066e1c4a87cc3510e5943de3e187e4a1eb17a439450f3873e16ba878ce9f090235e2877cfa70e25) (ReplayFast.packedGroup 6 0x31485a53678b0e06ba9b2c0d7023e03ca9b1c1210ea54d8631c8680a6bf048437784be800b00c43e58753000a0e2a404c76110114d761ff845ea6b743842ee53598c02183c1254f6183f63d829abc08f011a186a233c0cf08cd4d5631b861aa07f049481f5333a6660e2a9a9c6e320cd493e19a82f9210a43348634fbf8652493a5d2c14502823efa349cfb90cd11a461ec83b884f309e459e851f174909e6292851b168909c613c860f04e117fe34986910bfd4d4643c872ea69f13b4277846f0a751df6293877c884b1094214863d07654d3614f90c0a697030485a524588de14c4274477da2ae49143be88769e0b1aec9494ef79a1a3c142198ef6a69319542d751e5822e479297ec4a302194bde97b843125f94d1e09382cb021512f680287f70979479e01283b681db03b48f3534588124d0603c9340a68701bc0358184a68302cc04a533f8c7a1632119c2330c3506ee0c381baa67b155c0c2533b8cc21172852c3db0266124485253398ebe02541ff8394a0a701ec05d9053262d4cde1f3863f0cea179a129c0c5015d0926124860904a5475e25d91d70fe54cd62c385e2a6672f7c25c53318b52074a997c3d9076d4cb609a8302a65704d4980532987c60e62993c0c1015d4c960d58051035d4c8e09a932187d2132a98fc3dd076d4c760ea8304a63700941bb810d08f20eaa98cc37d07ae0e52263c3e1098d4c5e05d840701294c5605d931388120252988c0bb08124c3e03d8094a5fb1f943f187c30eba4bf41e283aaa61b07f403a530b82664c260608184a60f489c08642db85aa0b6c35b530587b60eda981c0dd02190b3616682c70d6d4c060fe8304a5ff0f942ac84cca5fb001c04a51ef808647ba97dc011002e01d297cc00f002a01d297bc3c50862112a97ac40d01294bce034806d099d4abe1f292ae810b0dfc1cb40838106021430d52f1892a4bba955c3e50252125426351dd87c647720f5c1eb25551d560168754a5df04a48b752ed8066031c03a47d387161e043e9504f8d761c4a395c34b04061caa81bc6d9069e0bb481b8fb2a08f0e041cd426584ca411c5b584f915e50996827904684b30964132861aa5d7035c91044178196105c04280a481eb035c15780f4a3c701bc03891e2a5d316147c852e78252125408652e5804e008c1cc807101f14b8e01381aea5c3035c82cc11f01e6416425c52df893a03a408652dd81ca3e820d1c1d7030e068a96dc1fd03ea163296cc6370855439e1eb90e69ec303447b04c2380620f348024c1189022fda5f2c04504f52f8e5f18c1118460ac45f251118c861a8488852d78b7e2e1296ac05f00b6133a969c56d0ade24a448c85bb123d4b36156811d01e92e462b6856f259a2e445c2856d259a16fc5c352d187ca133a966c56f259a2e42967c5b916314b362e285bb171d4b2e1589198a5931dc40794251806e00cc1284c1380f6024a5f3c56d0ae647025ecc0bd016a2f625f1cc1317ce0aac5f14c13855a0abc60952c7a3363f4a962c07100e60c12916c61f24592e462b6856f172e29065c485b9172128f657e8af90b762bda51bca3d146e16e45204a3b946a16ec51d49c585e22712626cf5b0f2d30a662a8c4d0dde30a2961c3e90bc54b062b6857107314afe7a0830aa57b0f7c1cb52bb87be0e622f0c56d0ade017c02e85e0a56f04d403a81f9256d4ae67c88272a56f07d412652b58efe1d1259bc529166d4ace362857905652e8e393904d17454ac6146867ea55b197c78f521987ce19ec7cbc0d108c9249e1a086c70e3d22b60a38143005121f61a3907520c60dc22d6c64b0d9a3eca027c03f009e32f2250cf9709710b5e300860904ed014631f858a809f010c681804f0b5a343a027cf99195e0104671804f059e33cc16b804119c622b41578cdb1f2216144938d16809f0b5c0218d030942125c6878051009e33fc1d985832559013e7cc8caf00a2010c68184a1092e343c2518d1508f20104671887d115a4ac402785751f22336c157921919e54ac6023854519ae342c09280cf00ea3e040f58cf3055e336a957c0cf08bd0ece1be839880a3010c68184a1092e343c2518d1508f2010467183b307ba0f641eb8f731a2e342c67f8cdb0a8a15e4027c005009e014425c838d17bf1f343fb44a197be343c0218d030082338c25092ad9a2e0104671921919e6249e377892697bf010c6818129094d16b60948497094f0f6c26542d799ae04940208ce30086340c5ef8bdd05ae129c2d692270215129e0208ce30086340c5ef8bdd2236009401180e703a6129c03983ba85af335c092804119c6010c6818bdf17ba0b6416e82d7059e3e5408684a7893e129c35b4f9982463e62955c18f03554aa60d78f9103ee16c2953c2a5042e0c72952c59303ee162a951c64504a115ee35e857a8ce719e4339861aa5430fd42764fc78d6a3f1a94fc619042e08642f6529d826e4a6e23484e0a27b0d3c40682f1227a21ca94cc35d1e3d4a5e36c8fb2a46f48dc426529589c2201443b8fbca52743bc3944687833a1e7a342c6870c021a12948c63708aa19f2429c56710a54a3e092810ca51b1ad42728f2706454a2e86686f08b83078c2e052898a621cfa943c8670ff619927e3c4f107f63f1a942c46f095141e636b9078a5071d1c38952818c7e093a93fc3ed087149f62e286f0a4f704ec6aa5279a042))) (q (q (ReplayFast.packedGroup 6 0x8247ef524d86524934923540f817e0582a06c6490b7e4f5aa05c65b0dc216c2400c0df01f10c4e3818801100e211c81085fb062550261f0839489170ea4245885290fb0a0c43e540785063efaa02c28306e144c68fa9130884b10b41eb8424a8074ccc076861b042a052aa00c14b01be05a29ffc65f06c23c7a9fec1b50b61100e2018668a7f71fa483b53f988a60e629fbc3e307294fd6012814a991f3a8c2038c8e9ef718dc7bd4d5da632163a6acc0c90149333e66781791ab9332e6658d5902f237ea6b1c0e5268d334e6698d6302f2388a9eacdf11aae05e4664529f814605a263bcda11be205bc6ab4c6b98ee31640bc8c6a9fd719347f54fc780d601a41814bcd8b7e199a521cbcd14860bb45454bcd85e24f525e4d29f1f8e0c825e1cbcd178616ec5e444218b8a2f2a20cc4190842186a8b6c35f22d9490630f9240a3a7474c8e853f38c024fc6306842286ff0dfc1cd53ef87c20e629f6c3e30bcd4fae0b480c9213d4d361ad934ca7d30dfc1ca53e180ae1f142254a8d8b6e06642c64a45a7c229141768a8ca7cf04bc07c53e580960ed401452738c3e16e493987e722b14f8e094810ca2e71ba48b953e185f20bc44e552a5a632162c1ee92a4a7bf034414b4fed9fda186427653dd84e6403413d4f879f0e3e8425953db804202ba5f2c04917c94f660f58f36a54b4a942f2858a8457189411552538812494a9ebcfc1107641da9eac2f913913cde2c68f370b254f4e0618296a7a3164c95281aaa79f1b3436b8b64a79b0d442938ff0a52f0d3c94b53cb86a2148439653c986a2148439750d9a0f211a428c90d910e14f1e31c8682a78b4f141a5834714f54f1655e834f14994f0e29790b0a783196414686390cfe092c2db8199276d4efe36c8f2b1eb63ecc2fb8f66a77b08440e68196a77747a479183dd070b0e1470884eea7731b3436c8a76a76f189c360857ca76b171483b51b18d9a1aec3dd87b90e8e3cac8d88712a7674eb445684eb09da11dc9d8c3fb00514ebe0e78196a75b11d41fc84e8a7570fd40518645085541de36990769edb115c7b653a98c3e171482f87fb0af6101433253a7a4721b341b593a2a74b18e4106824aa74717149d0d2430b594e7e31a90670d3e1c7a91cc64b0c3e16b42e29238989b0c9c0ce9247189a40aa9cec64b06660a0c81b539b85da0d1c73e501d8cba47a40e885b720394e66195871310be3d6c1a586d91ece17dc8775397a1de4e3642f85f727194e5610486390c354a8e290813b0e5e1cb42fb85f50d2a1ed2938c46f24e1470632292a32382093a85ec3ef09ee42f29c9c7230e42180434f873890a31c8c3038850a4d349a43335391a33616b2877d0ef1f65411622c9044a71714845b8524785360cb492352d78b8a4b5a9c0c2ef0da61bca999c61527014bde1e69332a4a702ec97b51d7823e475a89ec6cd2279122e28f848a9f471b647d14bdf878e2f7a395c3290e553c163668f04a38f194c92945f38be6471a94bc64b252d4d7e31a938ea5970f549af503f808e40fa07ac11d01e948a60eb92caa43f077490f50c783c248a22b5c51522ad15a636790c686f715a41bd418d8ad606323abc56b0ead4de61f084ca924f18f4493536781924de299ac1f726694c0e0fb936688370f9c20d521787ba485a169c1f705a54bfe09992fe8247048c98152ab8aa64aaa998c1f126614abe2ac92aea333075c8cc457b8c3e15ea9c3c12d01f1214e3288852a4c718cc93151d987b247628e7c3e3239d474605991d0a32f07cc8cb51a7824e469a85dc6d521753d8e2948f62906b1b5441a459f8daa167a027c03d009d0ece1eb83b2a7070f8496047838dc21e0a93cc3d9212d3e4e1eb8f929f0b00dc7c24fa386aa49e47d1538181da023c0a552ad86ba499a89ccfc5204e050419042b58c3a0ad45be861f0c4a18845bc8997124e2e0283bc2f10de540ae35f9076856b0ad48158a0a856b4e0415a8ab116f218a457a828d1fc140ae9c082b515620cec106870b0c3a2454489856d20562e0c32b861b1eca2e043168af5102e409c0d4882b02823f12815d381056a2ac419d902b1eca2e02838c137105540ae2f49381056a2ac4106833b27062dfc3668fb310f21d2c17c862d066a2bd489c836c856b4e049568341170218b457a862716f2282c361829b064e41c4280861d122a244c5bf82f9270e2e0c383865710de2dac09d829b0bde17c418887af0f661e6c3f48805056a138434a846908da1bcc37a83d520b121be051856d07ea21bc215861b0286051c1c8902aa55b4e0430e938f170218b457a80a322ab0a348aa507194164ab49c5917f1eb61ee43d7879b05360c9c9c0861d16fe0be435f82b303324e3c5c0862d15ea0db4051827d20e14e3e1a08722a55b0d141a3834b14de4ab45c1538d9eb60c2a9c5c137271604ec5b5538ba7024a8457a862d0c522e045bc938986823d929c3c34b238a1b345bf5385a63216ba9c1c345069e0c7414f8a6ea703265c3158b790c5e43545c051c58bd217c48e2537f8dd216d29bec3e9099d40d60fc9034a6f70e5c01080a4a6f307cc11c8296a6ef0f9c33d81fb0bcd2f7e08d837909020e345ef84baa67f0e5499f8398a6eb0f9426553738c821c7a99ac3e326694dc601f811b0ea54dbe039806d0cb20a5a9b6c18703414dae00380ac84db085413690a2a6d3) (ReplayFast.packedGroup 6 0x53ec20f43558a5e49820dec6231fd506861aa81a10b5a1b4c7d98653037a5414a8a8b2c837b06f40d083550da63ecc3298b30a7030a349b041a186aa0bc44388f4120ea068443c874b270225b2a8ac6350e454e06193836e8343068432195050e4506860d081bd865606f20d0c8730f4a0d54369829d03425452895c37d072d3f1e7a08fcb225506867e38479142a21c47a088730fd21e943cd83550da60a7417786bf248e4e0416182c10dea0f540ee811b09721fe43f9876d23ca068415b551585e20b0c0818b66a56318e432c92b09f8f1c9c1aa830705760d8c29f82bb05e23a447008fc71ee9544e2228668aa23111c31186689313188c4c4527f888249fa895d12b09c151063169440a99b5334506550f8c1a10aaa86c6bf270149f635e927c95cf11142238ae6a7e3111c4f152a389963c9631b845507d20f849f892908343061c0d047ff8ffe3d0c95143a187423c92a85c2f1058554261048659051a09caa83c65904e906f636986bb273106863c58789037a15a40d05505864a0d549df82f123e5540e329851d0e6142ce27584ed0d4642caa80c6530a461cc29ccc29d06aa4e62a7fc20904e953f6303860d0cfd08ee2af93750ac108b6116823b0c3553ee0fb9044a9f3037c9f345b38caa16caa7bc4550ac153d604e83f708514a061069280a9e71b9c256516785de459a42ec68310ba19faa78d1c521dd16360cc858ca9b3536438e54ef8caa1b9c2e885aea9bf005ca6f54ed8c7219faa75d4eb061544fe198913f29d7407c38c54e981f201bc0d754e78c1a09d2a72c6a30c0e13ba9fec65b0dc24ff2a2ac11309925152a71c79b056553863108710a9bf016c07c518ba3162192a6ec4cf095d5336a6685aca9b70fd49b994d98d4613a2a6bc69f20cd3e8e1018fa2a70b18d4363938490bb2174a6954d5a44e044aa69c3e708bd3d7609b8f4e8bf317f42fc8f5d10790c4e1a9829d02760c4a7fdc6cd1ff5422e2b785dd18a91e4e3c9908a8f3b1e7415c54d186ae491aa67c0a704f520767ad881ca99b21c47a09246a9971964384863728415326307824e8b1718cc2c545f3853617caa63c639049953160e682e0a7634eb49d884e8a4db3cac7ad926ca987051c1fd84f0a98307349ee54bf8ca614a439453978c72093a5dec29b238a4e5c91a4bbb8b8a2eea5a4c16302d202040a54b0d961a2d242218bbca96f52dc4f454bd829220aaa0dc2a1283552ee1a587aca78308249e05245a48a1834a3f54b99d8e3b3c3778e8a8b1b1b1c2c654b7945a110c4fd54b58dc614c47fb54b3a91a3dfca3f47918e561e42a58c6350e3952be31894a68d333d0434c82fea95b14c49ff54ab88de14c427854a982920c8430c84eea94f194c1f691c8a5131b8c94453858caa17449c2858aa94b495c1ce83df0cf928be51789d7066a2b4aa51c5391d0d17ce37f85f2a73347149cc4fb18c4a3ec223ad01108ea13ba832c6e920c952860a88e20a93f05248be4b378a4e2cda423c3f5269d1a76325862121dd17ee3d785fa8be717cc34e8847204217ee439926c8be717ec2f94b3fa93e14a42908b3ea93f2ec428f8b4a945f0cac1938a2e935b527c51783331359527e19a833712e1527632c8fe6a93718bc19b90eea9330f8c960409780f202cc04b53958cb24e52a4bc3e1099d525635184b2a92705cc67c54918e0e197c7f3548f87ea4912a46c6e30a621ceaa45c7070cbe3df239fc4e90d521cfaa44c6412909521e29a8f14a90b0cfc3915479840651e2a41d0d5073152067eb836ea8ff14c47f9547d8dca1ce2a3dcecd19f205e46c24dbf827636faa10c3f51e9e404423ac47508ee508430d4fdf851a3f7aa3cc3f102760d2428f87b4a8ef0f7c1ce512d83321b1c89654758e960dba3d0c7a10f7151ce00e8069014926be4d785bb1361518e17c9462a55b08349565471867e4d32a0ad37d07d25052a37c35f218151b632d85aea2a3190c8889150a8d70f841ce54698f7a517aa33c74b1035519601c80370b25518e1999412a8c30d7c73e545f869a0dba4e2c2f91389452e369914aa8bb05e46a650c9a58a4322a2dc08f2142052aa2cd2dd27a9515e0cc82b8a8ab11dc7a7545388aa445a9dec1a92779454e104915327ba47340c7824ca8a3115431b944f87ea10a2a26c5d123d1512e43290fa874f0e9c792544986764d329fcc2f120ee0db42db827d0d013d7e21493f9085517ae19586fd068e0a7436f85eb1ebe1c4a34cc5fb0d320c2aa23c645014646fc1b6819904fa0932a22c6a309dd457e36f915ea8870bb4925544187da202a688c16b1a2150fe2db91e8a87b012402585b4a87718641264bcd8c922f32a1cc2f1068e0dbaa1bc6e30a5e12c2a1ac3ef082150ce820844aa8630cec88c45a18d9e1682a17c52d06be3fba925d0fb1fae492aa16c63f0b1d50ae0a49276a85316fc36786f2a4970cdc925542782760d248bf542586920c2aa11c2a12779508610a82110051443683a910d20ed4e6e1a083632735507e2b3865110154afe23786b6901f3f747ad880ea4d70db493587bb0be24afaa0ec02707224f42a0dc2a3005149ae1b687bf0f761fec7a0926b0ccd50662fe830ea8231934a08502b864e40aa646c3990859322e64684051915505e038941580de179aa09c625033a1714920857d0d2e208aa08c4430cc91f9e3f386649fbf)) (q (ReplayFast.packedGroup 6 0x491aaf1c1fd2b8d57860fd9434ab9b573496055df96122efa927c6cf249d57760a8917cabb7182c301867ea47b156491e55d989f22c02aebc3df258157565ca85bb173d415e3a58374974b2e941904bb989e62ee2584cb0909ea415a584cbb109f22c22808c5730ae24042ae9c6490c9a2d5aae8c29b065e0acaae7c6030d42057438f5011915a404260fc663183d5736308856d0c0615c41ef95cb88520e6aae4d2f307ca1192ae3c3e728695716304860f0cfd570e297873aa127196484955c187ca411426751b5a36a2192adfc62f209d073e01381cf077156f628484dc9ea7506c7a955bb8d3e1a8c7c355b9a9621182adbcd0b086e3bcaadacf0d1e0210cc68a558d8dc611bc7c3555d9f961d1c857868d2b613ca63678f28aa7f194ca9f4fef8cb61b84a1e4e0d80b6017c2654b479c1a10cc70b43678d76188432586cd168e3fbc1b2836724d13fbe5a386bb0c42192c36685ad2742557443a4b478c421aecac6904e9013025440484fa96731b641a7906e954b2a947f78b3928562d1a7c3c047009612ca480c903120200a25a3cb9b0a2a14a45a34b399fde2e6c293852916712b6e3558f86954b3fbc56d852915493fbe55b835f156e14047f755b388fa12046ce514781ba451aa67c6430e3d50660da94cea6d73da4a0c8f6a8ed3015c3a9878d0ed24dac1d655b189ee42a2919d2330b0a16c2162c353058920d67e9882710690eee1ec83baa9d70a6c36194eaab5f1a3c38945a38db6168aa81c6d50e613fa67f483108bff17fca8154358ade15b42f151c38c5a13dca1a486d84060cc41a5886d2b5e1a3c8e155af9f661a2443655ad8c421c4aad5c6290d8213dc38c55a98b6a16c41c1931eab4f07dc0d64217854a085c19155a587e655622d1c6510b45568e1a68f54ab43020401452bf8e124afaacfc329061553c61ab85290e614e3634d86950d1a0cac8e2c34b238a53c49c68712a0974134825559d9f0a468e2da95610b613ffe32b8ffea29f0cac8d144db8276453c34d84da9f5319147d4481f8662207c80f9084ab370ca483a906328bd3d363688f4cab33130c29e51558c724552acbc63708aa56561fa8422a7f74fec43255938c32108aac8c51f1771563e2898b44a4fb1b3493e459f8b76167a9c8c32b069643ba93ed39124f94b1e1a792c720ed563632586cd10ce219442f87fb0fd23cac33386f306d216b2ac5c52716b955763fd955cab1307849db55879e1a1564713558183a254229d4c6cd2b0143669d490d8ab0b1b349e5558186565602879c65521e55606842885f1e565602ac1c6cd1ff6466c93e52b5a56a06fa87cc6cd21f156061a5872caaff14541a591aaaafb3e9c397430f826e080c1ab830ea3571cbc39685f7235555ee88e8b40aaf313d45bf557789ee2bf2abac4550ac547fe03691feaae7178c342477781aa045c3bb55718a3a3f6aab7c64b0e5d55b62dc885289171b6c245556b81a21182ab4c7491ead559e28d906aa7331b649cc55658cb23deaab1c5b503e216baab0c3dd03ee179a8b0c86922c1557e33b861aaabb0dac333555b8cae496aa97c6a30d3e14b4a97925aaab318dc9c45557a3620dbaaaac3e51f2d4b5e19487fea4871b349218ffa94834b5c520555388d204ec2704bc58b7e16e45e24f578a263d5a04fc639013d55461a8907d22f5553e0668296aa9b46048f2554b810e052aaa4c5291fb5551e2198d90aa8b1154216530d87ce4c32aa1c2f90d7e1bcaaa0c4451f6154fe3668728a4eb1b6493a553d87ea52aa546c6bf0f361fa48df8a8d2a1954ee1538322aa6b032414b552385e2517aa82c3331d1554061998686a9c7538c43254a98a364272882d3b720b64412a4ec6372a45507606a87548b1b16349d7c6bb068e0bc41958f670f760dba7b3c32b1ecd202e1f7880a9f5f3ebc0f585b0a3471aec8a5884f1ecf3d043a38f670be21c4a2c6c58d0342468a3ffc3570ffd422e2b6908aa7370cfca5453898e1652727bec7091ef949ae31e941c9ef71c247bd52418dae54028a8c70522a148ce15093aea2b318ac8ac47ef87d21fba421c33f02920c843529505108516360d0858d1741443603585e688230fbc27984108b1b068414e82f1068e48cc31a8a17064e49044d1910d20ea31342db87af171a1e6c2c652418342285c19382bb05fa0c1c9cd523383420d1c17886d3053a54d45cd83410c8608249c48a17171a0c9c2e29241246649aa411c62b22b2067441155398c6e19faa9bc6370cb2028c1468209049a10b499a9360a47f18ac2dd9159247e15a2a9ac1a11736501c4d1512d864e285a37bc79b0fd20acc89686f6aa6714b4a99871d29b21a7c306925aaa6714b430086072a63496c35484e89fe714bc7f95153851a454aa97c60d09d10e861f684430c9a10ec21c80a901560e82a96c69f1fed54ae1f2845ea71f190c9c7546d8dc251b2a94c455085210b490283f326524a42a93c659252154961fa864129b1548e22a8682aa4314bc3718f7ea5471154a7b855b03024a8aa8fc43f0851547622a94f70ab63c9462b513f8c5e44fa7bfc7371efe1ceaa7dc07129f516362c682b2aa37195c94855198b7e16ec51a54658c765192a8bc06908bd5416303871e9077171493e883b24c153ee0348460a4c319342228664a35f15948d7927c9fd718e49ca820920e60a34848867f0d06) (ReplayFast.packedGroup 6 0x9460078033124a00d435d90fb10d61d2c43287e9066e1b34128888905e20d3c1b74889806e00e446888d50c66163c2db88f50de5094603280630606249401a821b00c21984141829711ea399a01ac9250066003c01b8039111a41cc49083670b6e1714a168916806700cc4958899006624ac01a8251111900d64958bf3006600d45f48888806b003c0d08c17122d00ce495800f182a306449280331822305460c892500ca018c0198305033a00dc01a82f9066638c201ac33f11c100ce45b800f00c6018401a80330d9a1af460e88a7184a22949a688a111ea0d3c9d188b502d242040c24c25801e1b340318061006a00cc032806703420d2c45089430e5a21c47a0910f026e059a60ecc1d067e229260ec00f0342305e60b88c698332fcc48b4c15925630545f9800f00c600cc01b803900ca4ee44928917118e1af4455830105de0d3c9d1892120e622340ce8c7b1c66103471b4c15982a249248ec6bd001e1b3448e4c178d7a003c366806500c60184033894317ea0d2c39688730fd2247637985690b6e247260acbf3122e003c5f49471111a23844558c118696313244ccbe911313036171825b05c9302e7a2871306622292604c19d22093016288953e97fb159482149318c421c5a26dd0190bfa136a489c62d2179243e0b9816b1ac9242e66a816f196123d617882f9114121f66d1918d1ab5043e109884280270ca443e400f9262004c007810e80231b8c8db400f9066197c0318011001e01940338925118e042c0a5947f0996242c0818bfd11ea244a087c01311c2043c489806300ce133c32f806117fa242ca3f890f027606146d64bfd9066231c49284b717f9043e41988c700c600449e1810f1216040c602927b121d30169e1890b1066231c08180630022043c492806511eb14b447a83030a4a0bc46bb4bfd80c6019418182f11d5124768f4891c97eb0be445540139262019c031806500c22fd432f835f0426003c0094251867a0942009cf5900264f725fad17d06be018c0308065124a2fd48b79437291a0614a388913121e24ac18288ab09ea0be46f74bf586be1b9414f806300ca0c141714793a2b20cb43c94943928601d428093ff126214a447a4bf38d8e51925f4c34104a3082432182508be70c9c2f949438a024ffc5f489090a024ffc5f4894297db012402286190c1a09ea5f4cbe917d7149c29488f897d3012c02385010dd612cc237894d8a4214a447d49438096011c280851f0a4a25344a186eb1f3d2f9e9a0843328652f861eb912a97b30abc69c40b1826602c25aac6110c0610aa5a7c40d15e102c6058818483c70f9c0f143ab86f20eaa595d181261d2a8e1e49004946f198414b49fda0b24b8406995a11801263e1e8844b207612e24c6cb7b0b762de21cfcc4b182230fa03fc07f010e059a03ec07d073e30da3f0c60b0ada180c2b785dd2bc21a0a1cfcbdd239a573203ecc370c1618442b686030ade15cc2b8807d1f260e7c960839b26524e0c03983df0fc226347af929113fa43f40ae81ad258a30a45f18a36931b2f8461b47e1988e10cc61f439f8ade3e4c602843317d901f661b856d00fa0e7c1d98c04873f30dcaeb8c370ada15c499489fd073e184435886130d6615b42b79049187e2fa46048c0d07fe053c051815d2b9e13bc5fe8c2d064226343f08b55156a0cc44c7498d969e26341988aa28fc300b41e980b7007a16e42de9039022e047c5f98c3b02e630f42aa87e0873f15b41d98c3880fb30dc03e8bed2bae0e7c4fec15918110e7ea4c95d7188e0f241cf860b014e184c5958c3513fa2f6413d95e9059e05dc5fa4bd9814e182c309827693fb30d461289fd06d230724fecc2517d6311c2b6856f17ce305415789ff13fa16ec5014b2b97d62f6412d8c190ade2caa5eccc47007a029c30586030d0230745ec81e718164e0c621811f180e1d545fa80d3268d302e9c18c25188e15b42b78c430dde2d4caf58b4c980f045ca0e4bff824a06120f1c56d0ade078a5fcc3c726c52fb6aeb8c0683c719ec812407d80fa302c03e8c37087e078c6044be1a3fe4b020f1c6110c261acc0a795cf02ba05641908c2f17da303487e856d0ae606c45fc8c1680fb184421f83c5016e00f461b860300fa303c604814f02b22f8460694f521fa078c9604bf98562273c502833112d5078e01c856d0ae615c402f807307c60f8401481ad18022ffc0698bf9023e078c3aa4c098c2215b430185712b9501f630886b1026e13bc03e8c0909ea2c92604c07d0a8e150c29f8611087e180c606842916621ac4308813709de029cae78c08981b15b42b8839a98132f546048c0d0fc3125429a407d8ada15c4af383c5016e01f422587e10eca02b260fcc55183e3122824c56d0765311615f88ca974741245d14b07960e31142198c3cabf304948b74b07886a10dc61c4a9b960e04ec54d55f78d4e1ac4023804b095d57be30886030d4257baafad1b9172557be0ac815b085657baaf9cab5158e0ea455355f181ba4b9aaf7c71f04c90eee2b78571077556862b985710066568290fc1e723dd002e90f859d00160ebaaf6c04103ba1d3a7a5cf4b1fa557ae2dd85b9172d3ee63338fb92b5957a62b7857303da074a5f8c13320452f565f8816b17a9306661c8c470b3a3062af3c3ff0735579655e8a7b0b1a2e7a5d2c6130d662e9240ed159103a)))) (q (q (q (ReplayFast.packedGroup 6 0x221e3138c611b2d214e1a79240904f214c4138fbc910303849f3479d805e00b44408895110e1b1414d879d005e00c4362857e98c3416c01780310d8215fa5d2d22905621e1c3b88c60801f003c5d25011801e4042812c00f2b813d4e0078f52a033003ca8e4bc9801e2f22800c00f28353f9e00793b088eb003c23a4fe5801e532a7e4c00f28413f1600794309f83003c9f24f9f801e4faa7b6c00f1ed93e4e00793b29f1f003c8224f81801e40fa7bcc00f22713d8e007903490df003c4374f61801e4462456c00f11593d7e0078f609e8f003c95b4f27801e4a3277bc00f234111c600784709dbf003c84f4831801e20c274dc00f1e4d38de0078fc89c67003c7e245ed801e17b2718c00f1f0138660078f788053003c0144075801e01d2707c94b1282241c245895c9c0b325c1118e40811f023c1fe4d978d823e3a6c5c6b10d521ab435194d49a7355f4ad64d3199ae05dc6b34d2982361204219898e987718e461d4c15826230525fcc04317f1341e19794ea95b71ad456d4d058a7e412a680c6d32a151e5e221879699fb1b0cae84ce18c1a56a263dc65329e1122e328848a97af1af45eb4c61822e48921d5c3c30755315e19b95be8377075c0dd40118a62004262ac6e32b85310e2b895a4987b14c4ac643a18a4a0e8261dc65922a530e631b9528986f1afca094c3588f2365a617c6fd288130b6a5694b298531afca3142298c4a08a260ec6bd274d301636693a097af1b349d14b478d7a4ed24a6c34f277d246630893329143003c1f481fb18ad000e20380050ebe025400180071141244616790ca91733804713817d19ad22a63a38f41053648d42f8830a903f1b5c8e247db9b3605ac689478f8dce50f22bdcffb200215ea205c33f1ec90bfe48884f51259062e02d804b008e017c34f86a329b9018e49a8063031623ba031c063129a0fd49a78149222e04dc454892d1232224440f88e28383035408b92208317245447b85110ca6018c37f804b0092006c022805f07fe11041f6839711722d1c8438d071a0233845eb8cfd0fb61f7429d840b06f20f0c17f887508f2062c7b19013075e1e3c0e04b478882011c5a38c251abd2d1e22088b909f20ffc288865300b601640bb8fdb10ea21dc3ee874924fe153c25a8481125a2d1c602840d030a38125a3c059002a2d1c0524c0580b601640c28c74968f012c0239113121a1a7c35184ae9173011445c48a9929a006c02f83f50c82465240fc357103d018e48a894d00c62d1c45486c3180a21c43a390ab1e8a23b488b888a980b14540259157202623fc79188c4968f2454031894d0a222d1c4578c0500b6016460e4c0588de23bc7a78c05026e0d5c19787ac980b3d3c0a488e2968f2454031804509f2110445ccd0500b601640258185168d1bde1d48d8a80c7018c37b8f6512c11bde031890512c2245419f88e911721b1c28883571fb621c47a092472226226a31dc2972121018e48a894d0096011c031890711523d9496a863b096e23e423784af0d561bac462939b0342237a31dc3250a2a1b3431d88c5180a14540248017002a006400d80451e5600e47fd88df20d2240231dc6bf0c761b348ab82ef05321bdc4394c05909a3cc2031c915180a21cc3f487a50a221b344a6805b0096011c02e8c2911761afc616846f00c612bc37586e711ba0c044ae835905de543414c86f50582167474c85471d3530b602d804b008a017c29d8941099a12dc77b4c29922a14444a6805b00b230a460ec53b030a3072614cc0510e61fa402d804b008e017c23784cf095e1bac61685b7185222ba616cf650c761b1c00c801b00ba017c85c933f072a06ac121944e98535434464494d8a72253449a4c2580b601640c2494d80b601640c2894d11ee307602580451c3233542198e0e9833151c70c42d585aa1ada60bc495225d30568d2818498170b2c17e4c0781823dd2164c12725be0b240858111094a489a5fac00f1f2a3f925f9c3cd00092fa684d80af08ca117c044865926a92f66007930c8ddf324c65586ef19490e361bc83c307192a8601580b30e892566097949692a304cc2aa84ce92871bac29c84a8925701b403585e4924b14547a3956e92434854902842d049a161c9b0491d8d762dca48bc6bb0d86284a47ac3cb07a63b7a470c02d0056318241dc61f0da212dc41d48d58fd21e9436982ef2a1a0b042db93fc90470d84ac0479787da193421c4369971a0a6c1968307171a06742db83690f2e3d6c92393c50f2747a4aea4369a0562e7a196c6c5065a080c3c9882306d22072357c00f0d5e409c7f348d184060ca4a1248c78652491c17c91f4916f0a641778888916b38041b48df49157111c2218aa0914f003c7b690fc914b00841fb94f5257610aa450c031080e0f2c86b4899868a3d62446ce6b190a089c71748898d8a4532032c0651d120ac469842518c6a195c33f4067855a34a2032c2ab17b1018e25a8f3080c30a645fe40399eb63cacabf40378c96199a01ac64b1f8100ce01f8c06801f00cc49286bb006a003c01b88c711563d1419c819d05de0a64a714037801e249401b88650fd22fd448e4037806600d431789250d761c4c192934d1815003e01a800f0066249435d86cd00c60184032806721f6219442f87e91e5609444a18ffb202600dc2db8bf50de500de01b803923d225644a886330b1d) (ReplayFast.packedGroup 6 0xfc65b52c187c24fa2946c07325194aee036806909954ade1f485e5251b01bc2654f9b847e3e6a682c1fb1a0906560f68194a50f08c4120861aa26b181c89a527f8c025322588c5c50b7e2c422d5d0e30b550f6e1ed83bca4f70f841cb525185da299a2d5c707281651b470885aa8df7191421446f98df21a2437d49f1946627c2920c64b2ba544ae97d92f90295435e32f8274a18b197c8624e3f93e6279c27a89e89c732a242228a68846709141194d358c0e50ea519c6612a3217145194d2fa2562dfa033c0671a5e34d41578e3e9a4f058411e816280cf34bc15682ab1a4d019686b806500ce38e286bc33508412626310862513112f1631092871c6910865e28421178138d636195ac9a5f38d469782b11d01337e0218041007a337a633c01f21ad00c601680310056319a65bc043196d48a633094b7088a4fc2912c53102950016206800498c700b4017802b18c5486e01093f4938b27145bf48f5878a23d286bc02302953a663049592996700fc6594d6b807e35aa43ec4371d311e0e3c1865f27fe4312247c87d091e32fc0bb8d4a858f0b1c17e4005800a486c003c0310ea61d7c20692f5000e435a90dc75f243548569ab8028a41b051401451fd95421d948e84d6b808601046b54cb3808200f465951f581822ffa698d16f1b5d17266988e008007101c98b80030ebe17243e5838ea04f047408f8ea8977702ec0598d0a95cf19845738bbb16fd377e1e590269bbb37746ef512399ae31e403c91229a0b011468251ef8cbe500a63ac76b0ee21d943b08c7523a147268e48f0f07923bca8e4c3d3078a3c0a63ac4432681316663a80bb016e316263acc750166334227dc4d509f5002e1e4800aa36f36b466b816b1acd2eee2df8bba95cf44ac2e28ae68cdb06040c180748cd719b42f4866a9f73188435d8fb8a36736bc6b791ad82de39e2891cc791a4a448c6b351a189ea2182302c6050c2a10a28cad0850d8246b28c6cd79231336ec0b58cf2a30337f41b58df4a14708548518274a2d717947f780749df30f1477c43d780960f5c03a49b38b8a16e44d95169906644ba65bc03d196d455e00e80a4a2a70354082514d80f2448a6b0c11f022e3582551c0431545131e09984c6a0a71424ac74e65880a4baa72ac3cb20a539461e58379204d0b5616a810a9c9f394472781e703b23952727ce511c9e07747324e5183b607a40f28e509be7395c0ec8e669bbb07740f48ddc9bbf377c0ed8df285cf0b9c0525139a3fa0e3224ec49d1b151da601e8433078a1da2895cb97121f111c2228aea85eb0bd4161811b0de9123e43e817102da32c216ac48f05a9242e895890f121544ae65f8d4b02f236aa891d54d0125447e08e8754969f10345a751138cee190c14b4b4f969e040c52c4ee9a2263ba4653840519393ba620384091dd144666728daf02d635ba889cee519461034785510599ca10cc7385075ab6a10d42188d02a09b317c2198c9e9c0b32bc2198d3e98ff07840f28e2e911b223463f8e048f570bc4acd422984060ca483a87ab04513e1619882030c5e56bc1854f2f82763f747ad91231e5d3c862af855b17b304c40678bd88d6715b431f861a8d5f1acc357467b8c32183c2969530800310141e580bb08961f943f187cb0eba000497a458783d200b408e91ee897b120408d8043005602ec2c084bd1e421f442df83b084bf03049ed83b680171dfc3e8800a845b034433d83e708c102160c7825f00920f8c2c38f85045a38cc0424087a2fa084c1b0865f010d207e14d83270d86207a0cac19503a53756301871c9a0b030c03a4be59d5610247524ad1808e012416f41f1809207c403a4a97832206c254ac469132522ae4558a9715a122ae4558a95088a2a425d8cdaf1b96198c6ea4369942e268c1b48abc974705ec6aa4b3d8c1218045f242c18db20b0259bc5130a1e2cf253ec515166d1e468268ba28e63194c39892410f221b6453e4ba3974634145d850fb84d2426c30d470f8bde1a3438784d8a1bf1b34aa150d98a2a55ba868c4c91b0d42f64088f56a15747d48bf509f9b22463c70d508785360c9c185508186a220f2430c54d10c21c5a83ec1e7094141e69288802908b0d3414c870108d2040c42287a322d10cb614d832ca0e71c8439186a52311197624884c48807192c101828306960ca4395822b239220dc20141d18cba084c1ad81d122fa021e9ee808704f541a6038911ea0cb0d2c7d98f4322fd416e8d98b8887030e041cc40e389de038c07c504b83f207d412450498c6a195c33e504581aa4b32821c02b0172401281fc0bb261d1ca61a7907d22ad141e36685070e5122a619788a8a0770fbc325907921b221d2813d317080e483243bc049031e3e4a41ec5070d2e1cb4397880522d520360f495888e2304bc26346978d2e141c43b917b0e221cbc3298b588e23141c43b917b10d213d438846978a0e21dc8bd87b3207620347ed90270e5e17dc3968697107940ee43b85071fb645ec3d9832523560cfc55350358d360c32388cfdb0e5a1cbc34485e90e222d624eecad713ba45644c05027954e4d3453347918c9e540a115c2030c960a0c3c8822a9ee7180439b4e4d810602920e5c1cb0bae41922d3c5a71ee5202e380880a9c57034490c90d108c9365e7268e450b3a38aa637cc6f194a120464f4c61a9f6157244ac45b21bd)) (q (ReplayFast.packedGroup 6 0x1c84391869f1ee507065d8853f21fe1c1c0e08833212a400c856865f04d23dfc34f822914823c740b78d9e84531acc2c881991dd208a48a841c19e364e6c5d8807b038108be2158619032e38ca000d169000101961178dca800300c40008065239a26ca032c0010cc201940518457251a553a22bc001018e04cc03292070ab200c422b928d09964cb41f086e527e61cda032c0650d2607e441991208d270004063803121fe198403287ef240e15640a791cd0d2646cc3318d171b3e05e478e40658cc200c40998001018e0574903814f08ae4d9c2ac90ff07b6484494692b7099654d41f0900310664e3c8ab8f7f196e1aa427587db00ca28144f184f713f132de83a95b72b69316e1b58eb288af0004063814f240e14fc2ac803121fe198495b8001239a00c487f83db267e1a4c5d880d72366115c33181e51d65115e0168cb723924ec4349845708921d5222bd07527c2090605b80bd19c9000622b81290482000222bcc5b0062000426281610ac2115c85a89b298b70004574c13325fe4de252bc6c3089526ce6b38e2702f2335a0e9cce51cf205f4736400183a600040188661098a15841f2956a923326cc4cc4229a5ea29dc55c8229133d074e33081d307ca4aec23047698412435a0e9c03121fe198495b8f77000300c425a866102664bfc94684cb094e0f84000954f200620cc8568261271e44bc3498ee920ea2bb45758a91229e295a000d2ff0cc200c487f92b7267e04cc95d84a7251a00049a580af10662ec400f912f265a035c0e98d6b1c9e1da2000d2ff0cc200c487f92b7224a04cc26583e1094e14fc00088f59066463a000cf1b27361a4c774907500022bac57485bf1dd91da69cd933f23921da4424c0b9017639ca3b4c033223e35e239acd091b1e05ac6e4406580ca420a349cd911e1a05e468545aba5f63972225c6210d2656b2117cd0b02e63c320e0cb032736316c20480950ec61f1447a9075089500c6117803102a60704018831b825e090626593750ed108c61f2842c838308bc0188153045e00c409784a7098a4aec85a866126aa053426583e107d214fc0e08e1a81031c1c39a8080838323d47748c5918f2335c5f38e1281031adc18d9402806300c48e68661045e02041f491fb00624bc438384c5251a4adc2a9915b1eb2196c370823107fe18f412084231c2234946b38e130382382a120d38321ce099c2da42318cc2020495b86e10cb63d64946915b257608bc01887072666090411892cd0d6509060409323045e00c40ab83e923f627c2040c0310cc202049469535098a154c2aa8f76810302040518030810308bc018808104820c6695d80a4848300c411784c50a5a15542a9938f1eee1c1c18c87350b561b2412081570e6608bc383912923dd16ae11886b32582455a18cd3bf098900c611793db006208bc33085ab07d24adc8fd8f5902d20c6442492b70dc2196c2b78707085a160c873916a8b0710b431e8583289e500a2d5c5ab1093154c26245ab845e00c442485ab02d210b4262852d12320c6490d93ee923308bc97880310b9221268fd876987c210b22d5c03107fe08bc978863d098a4a3495d852d0aaa154c2d58169085a10a442483e10996172439983191232319c2c481d3022a32dc62c866123923ddc14b821b18f2375c62041d39066074a018c22f0cc24fac262852d24364c1401890d50ed245ae1f4935a8ed319849aa84c50aaa00c40b48341251a4aec9fa4031898a155411793eb0a5a486c982866126aa4f943998735251a4aeca0490b500624fc41f485e522d64c8c2ca85b5022a096c62c8e1b0ed237929fac2971eed4fc6262822f27d614b490d866126aa4f942aa873502d2023c38383431eee303c7cd53e5898a4f9411753eb898a1554117816906324f969df93dba57642d29dfc555045e4bc42e451ef981e47ba9dac3190b914bee15f8d8c98b702ec05e80b718b508be11784c50aaa154c97d8123025e132c1f08da708594de69bc842ca5f708bc26285550aa64ed49468661014654d40508da725ce04a497d83e91eed43167ac883321894e0e9c18418a77310b432090d508520fcc1cc53b5898a15540b053b387ea14d29d8c117023a35e29b1d36302c54e9e322824ea743367c6b786631b214d8e0b080a3068546a6300950e845f08bc262855502c605940918da6a2af08e4a1650e3a71e455c07c4bd586622ad258ccae71c512c0e6858dcb02d636423edc7db1ba127c68c08de4845f19849d0928d26c604bc26592bb26aa1314296855521c60fa41f0865f02be048c192870723520a5c11b823f045e50b49c793e7003a42844f8900d0c362f5460049f188423ba44f88e351bea219c17c882915d62c0c58a956d16314e8e6d68d6702da38029d0d363025e4c8426285550cc24d547bb539b990a32ac3318ca2a67f4cfc69553638cc24d8c262928d0aaa05846939534a6c719849aa84c50aaa4aec946866102c247347bb83e922d604a48db5361a39a05828fdc55523f54d561f2855320d2133299fcd490cc635028a8caf315c22bc42458af89e373c2c73b86631e35369e8e691b69abf197c8a84cd19abe33440b58da68ed3335c6fa8e1303ca1da27bbcf771bc94cce04080a4a61b425427852f98c06184421145aba8da16ac8738e98a5eb16fc55a8b93229e29ca96ac32b13a14b3612d8ce0996f) (ReplayFast.packedGroup 6 0x367e1e48eee982357645d04c0381964cca5afc6c10d862832144c62f051128be31789848f5b1aec8ae41c38422070a2f9c6cd246e1bca29bc6bd0de514ce299800f0a6e17cc29986a10c061c7c51746879b3e09922f9c533001e14cc35086030e3e14dc2f98c030f5a388a2f9c5331b3e14cc35086030e3e14dc1328e248a6f4044299c5330a6e385c2f98c191eca1c845c193cf0d721bfc5b58b5f14162de44cb846906661594343934d14dd17ce60894cf0d722e0c9e78b6b15622d7c5058469069617ca70bcf610a6614dc60c8c119eca2dfc5c18ab114162de460889969833190c39145438a86306229bce170a6e37ea70bc533206e1c8c32086430c12180438287210d46385470b9069028e050c07c82e702d140dea8a85329f0b2da425b8b9e9c2f14ec27545338a663d8470b8b81206e37f2711c9a106522aea70ace151c4937ee6fd8e2490db18bc4364e1f8422559270ecf410e8e3e1270bce1f1c49306670e8e230a8a385a2a1c5431831414e03895169c3f14ec6fd4e159c42151c70d4c199832387a6fdd0cf1c4d150e2a085431c2914ce6fd87910a663c627f8c0cb1c9937ee3c890531bf63fc419a8a0a9fe32e046fdcff10f2214cc6fd4ff19fe20cd486bc4f51411138640284e09fe32d9c7f890cf8a8238827f8cb9d096e14dc78a47ad9c4a13d455784f516ee13d45ae832b0a1a0d2c7f887ad10e204dc7a0874702ca3e1413280a3245528be517879120a714dc766503786562ac280bccd502ee35927f5c1a117353fa6303860d0d051ca617887289cc719547314f1d8c7a4f42731cae72ae5373e5b984f315f91f8630586030fc219f26cfc07d070e028c5aa48c78692231a5f4c0c517d1344632b93c6991b04d48044c679b3234446e742e781960b9a631cd8d1b3e16746b64c599e023c742ce8e629633319c90d80e524292bbe31782031fd12b9e1f483e50d09070e0e1827484630f841184ae585e20be44de4a658d7e28524c4c64f272120fe81093508e1f44ac8db45c1851e0a4403a429385260a5403a45898c5a13e422088608b0729b40e88b6e89331c5c387871488cf1b0c50544638dfe1b54867901285ab118c38a885f1fba3cac41f42898c4e266212cc4f516e1019603286110c063fac03e8387084615b42b7866118922b9c845406580ca119c33083411aa9030e061909504b10206646842880cb160c384808108ce2fc47f58065092a14c414490b70292139c2e482631f360d0a144ce1b236e2bbc13083511c0101967f580810b0611bc384846717e2530c7d2900d0c0e1834960947f136622e424c8129092e0b5465b86b900ca055c774907515c901962338bf11366125c24c88b92106490465b8129008e09f4192806515de48a481b828906760d6c4c48e3920f62992144c46717e20a241a183e9046e163c58c45838102119c1328bf11c4902067f580812462445c1a1408188ce2fc47f58479202e123424a8493092214e47e787070cbe1ce4130825b009e46dc6f0815702aa414c90d8c5907c24fbc31e858301024724714858903ba0d0c2678c63043604543a285c10016391280bcbf1216241d459f8e269aab177c9799017099d2c3e24a91b695df3554587844515dd32361f98c8ca107098c12d85b4a0eb389470d85431c4d414e0ab842ca0671b8c39d4feb8cc255542334f7f84ae098c30d428985120d0a6d3c173199935562238b0e9a7305ec0be8cbc983f307c69c816d02e232f269cccc702ee355260fccfb1b0e05ac6e145e186f20f0c1d744678cc2369c2338c1f0bc201f41c392f91ad634e462744679b4e01f41c3866107ca303c0ae8b5508cd369e6d381291efe449c9be8f769eff369c09492d09b4f449c7f58da71efe4df409a8e1b0cc234bc6fa82f92451369e89386611fd60fa47bf92f326fa5054037812f0bca1b9c81981571b4d40ce902860502c2160c85a93b49fd73dfc7bb4ae995d210b27e4c1e71e1d3ede80082e29eff1984ae442d5a44e0b5269cd01104c924961a88924914b192c69c409d813a22925f3c3c517cd30ee00f8c3a9ef3189c8ca4f7383f6444a59bc515166d100e3118402954300f45504ee3822e454a749c1d726d939b6092902297eb2b445fa4e4fa13256e2725c6bd235d382e32c8fea90df18fc43749218c7e248226dc50909b52f9e05d8be688eb1c2423a4dd78e123f226eac6191ef12c3e5a58443161d37267368daf02ea39e2247c363091d363e59f851520a535ae3508dd49a130bfc48a4ca1819e119264dc69f29292cae6a38b2b1d6122d645a8de4991735d467681791d552cae1578e4a962302ec59547859e1a1e1473c4ae9a1aa0f849dc946a8fdf36746e9816b1a291f9e3f3857c80632c440184269870e01f4137826908311ace6458409081a3a4a145c28b19361014650428b88121034771428985160a2403a4693816e02cc65045919f6e19a222bc61f0c4a266218dcdad1ace05bc71341c19c4a31e42068e0a80634b3c58a400180620004262812f047600040ac8ae9006207049088001025e132c1f0937521fe0f6c7748cb715c107060188001025e131411d800102b2070418d800083831314000812f006207040ac823a838313140188001025e08ec000812f09960f84330803121fe4adc9ba92bb098a0f6c25a814d02b6048c11481c109d613b435490328453))) (q (q (ReplayFast.packedGroup 6 0x30a0bfc34d02fd21be8f48ab4908b0bc45cb47e185b253fa358d1b704c24e8a353cd4b1ac91a8636686f28d0f1b348da46138c261a1c0ba817d197d1a1e3098dab02e23352309cdff1b4e368a308ca7f1381182e19391f28c070c9c89845739e4e3fb22b8c70910dd15be3528a968adb0caca5d422b865208aa274c6bb14c9105620a915c80070f2c00142f58da60bd225ec3c5097912a60168e5487771b7c422439f816e34a203ec3e51c9d003e007805f00b60e7c267807c873f003c967804b008a303c30586110d6215b4301856f1f0e01f42aa8559189e13a43538d6b0cfa2f742108b13160e13dc47d407d873e003e0078d6b00f9003e60783bb0266003c968407da022313c007807d070e4be413243bb9ad612a41dd8c4f2022003c607807d070e18442b686030ade15c413295f507fe2d540a78f830ae626345fb8bda8ae701f46258bef180230fc08f92ea89534044627800f181e01f41c395ee877735ac6279011001e303c03e83870ada15cc132868725f22d54ad395e302ba2f8c50590d71429078e092923a801f303c03e860b0c063e1c62787e1189e003c0f18f8700fa184c51e41e38b6e303c0c0856d0ade15cc0ac815d1722576c8cb900917c6283c50685bb1425003e627807d001e0eec5e8840d03c63e1c57e856d15ee1a8488894b1130a2bec61489e48777313c03e800f18960f347c3853f181e573c0ac8bef03c627f42028479188e0eec2ab84a8801f313c350856f0ada1774a58800f03c601f4309c40d17a5078e7c3856d0ade2be457b8afd15fe493c4f2400f989e3e1c60790110d4215bc2b685dd296201f43098603029e05740078bfb080a31240f195c7186207dc8c94bfb95262bfc579832b02762fea81ed04108a13e1e03e838725f2115497d47e18ab21f8433e92f521151f862b7856d0bba303c2ac83e90fc131462bc895297ef16ec81e8b8a97b72e74abc901116e51a9e02580450d621a9c7c392cf008e2fdc5ed8c3f20a231421cfd2cf0096011cafb890d25a60e7a845d08b162715bc2b68031162657ac58b4a3d8ada15bc51e5305880a114297fc0d520b112a662886110d6213a462586a7095230fc23e8af116ba13dc5b352fb9722422a97ac40518914bce19489d4a5c7017c02c845ea327092c711d1931c454b665ba8b311726122c5b3498d931a2dfa38fc6350e3d4b3e02f805d28694af68d98441221947e632b91f89d8b0fd47625039886640e2338c6712abd47ee319863723764af43424df3a3f637ca966c539245e14ea6abcd5702da36826d4cda1199205ac6ab4da5a9ae52c21d6c3c5075a43dc2274cd19b5236942028cd0a5833b2476385471d8549b6a22871ca3f31a148fc86829b7b33d46bd816b1b793be61e983d11df1497e0328000a4a31bac1724f839f060ee28f1c6cd24be1bd27f5cfeb1e1141b68f78c789fd7198c78b4f1da5e6150a77bc60920d93b167f494d329f91f4e1e383cd1dc10ebe1bc83c30fa60eba632c02d00563192257c6b5095d3586090811d1a6d2a967f58aa4848f08d4123861a9a4712ac0258ef695cb49b47628a129407289c501851d1489280e5018ae524a134666b08d2302363462495d1e30b5224aa54bca9703223c726c0d1111b0111c6105847094032804a5b4ec585e226fa750c4c51c413606106864324fe44d430d4a1b9d8a12046c049c193820bc450d4a018a7e48a45004a3b94762e5a501cae5140532861ef8ca09a3b047c68e4a5b94b6110453345419d4a1504750526d85da0be453b4a7f85da0be453f51f38d9a0be414d834b24da47ca898c34705da44c281cc3c520714ade23e84851afd1f9e30f87e6a52b1b1417c85f2986f0be461b4f678f8a1142171c2e905c64b147184a279ece270c1788a268b47115431b8428887b0ea43ee8829087a50642d14f6785f23d9a945c28d0cb2527292ac28d1309453e5b981a114d93d9e51382ed15093af61f883ef1521118e2b384628cd34954334809107d6547a75dc1a928452f0e12d81fb281510862108bc288f70d1c23d46f18d761bc26bec6cd0dae2b1a680c6bb157111ee35d829d08f6453a2f5cebd1d7611fc6be447b8bd63d9c23d87a31a01362623f847d1b11235614c88d4a48320144349170a46f1b0c48943a79d8e361423f8ecc87470e8c1d35231a10a1c4c31789989f7316fc7dc40a7836a029c13852158e8e315a908c6bb2516460a731ce630d0547f632c828d278d444e1fa92d8929b253417691f2807b00f48fe4ff98c0e183433e4fb78cc63c0a16bc2d71ff135966b28dfe9a97444c6d1817b1a952b465688fb69a47358469151fb83b6079472951ef8166335a05ac1e5016a447a33cc6791efd478e1ee91e303e13c9e79384eea3672cbc25b8b229d1307940f38e88a35f443427c919596ce12dc5ce510da21a2bc28b5c07100d211928b4cab9096e2ab212cc2591731176e50384b7142517662ed85d900e92d2e5a58cc8a2bb0f7c9f451578c0e18343404f75819e3dd268dc11b023e048468d515384a6008499751519192040c486511382de05d46ad510d896e2bf25d3cdad19ae05c47004b4b9b4205c46f441a5834a065a53eca7d174e14945a550cf873a0e6c03992e29dff08e48164d9b9e26366c2408efe9acb36ac0b68d64a06f11a41f892949c5738ac22e4eef80da443270bc6c3142d) (ReplayFast.packedGroup 6 0x39bc1c785cb20a9061e05f821b030e08c48638d2a846302fc0af821b1cd60aac8cc410b88122f9a04cc09919de3a942198e9c81330264674843119d5026621a887c804f0cec7f084272446191400f82630016028c1068817035220bc58980270132028c19d81691fbe40a204cc169010201c481140278676488c00f8fe10e1640341068817031e06a40c880a307fe20bc10d8f99029a03e409692e527ce04542169219271e1b240438dfb2766126c63c8cb31bba380c8f78c408017109c00f820d0676488c417864504c62c4c7f0900d254e205c0c781a9004e3d8405183ff02164a7c7cc80f9025a4b949f3842d08aa505c038800b076e451493c400b822a0d7c10d855f0a7a11e40058c9d1956320464f859d075d002e8f780990eb608c47308efb00163c5a118d1ef19661f4c6ee8c4082170cec1068817084e4a9c911801f1fc240340c7802703e63d840518181029a19b47b6842d23ba0d7c0c181810676083440b8fe103e6028c21683d704620f041ff882f04364d348ce810b19be14fc2ad853d08f212f45be8e5d1cc2338c72f839f1ad912f65bd84bd1a3d2df60ed81dd1d6512f65bd8d3f1a9232bc6a18d4118d210cc25e4b7ba04e2dec6518c5f194a413405b898e96f72eec62042638676109c7f08263254d2de62a18086884f109c417c2a7028220aa213c33b1baa3f84322870b084e348c417442781460cec10691c116f237547f086450e1605140148fdf1a460e4486084270d4a38aa5bcc33b1baa3eac10688171fc207cc05188a7030246a40b283911c991c7ea96871e96d718d45fd4b5f8cb23e3c2e08682891724fc24589488f531b7c3d44a97952e2dda489cb77142e0cd44894b27941241f45364af5864605449334ab19f322c640b04a7f8c5a2d7c38c4a6f808e46da505c48b11a5265e55a8aad155e122c54e49198cbe1ce2376c2831231122667182bf19790b0e16186ed09112456296921b0a5e0eda425c5bf0b722b5a421c04721111b765e8811288cf195c94c42b585fa39f2043c2b51702282c04383332069021e5058b2715620ad45c0947114de0bb40438b830426210c5b5852128e2084c421833f05fa528a15ac08717062c9c55882b508ce1b74537934d03a20c9483d8b7a8dbb021c5c1907d1415021e5938ab106be021c5c0833f1095021e0438a6f069a1b74505833508ce0bb414c8b2715620d7c417916d132e1a947f8924b10ca2df43cd888916fe29fc5bc46dd94160cd4233808714de2c9c55882b5028a1b745bd871310ca23545bf46dd94160cd4233808714de0d3432f8b2715620d7c10982b50dba4f740da8f530e25021e5938ab106be282c48a829f269a07448be93ff010e51c48b2832516f604dc0a48145028214040e68b81132e2dac014846712262bd46218e3316fa2fbc939863d16f12c9e505914f17020ad491a885f10d61d2c5938a6f068e3d52593c833164e2e0a8a7cb7f069243545bc8c4d206b4e3c4cb4b279e5644745934f2f9eb604ec1a490351e5d44463119410a1a343448c250fb864e0d2c4a64fb585062612030d0a300c251c452c406195e21b5c87d83511f6a21cc8519111041a210c36b86ff15e6279423480612263102c57b5111a146102c57886d721f60d447da88750ff6261401a8afd0b8a2bda87dd0a315f6435e19f9514a147422c54949ed8b6e16fc8f489eca11727943058afc91ab0d3446a469d8d761b3434e507d86b21b64361833521161c4c2f48fb320fa21e2845c35910d641f63a58f54807314541ab832f007222a442f88711e7d41be27a84daa0a30ca4a024f518c960d2c10191cb28093cb686c8f2d28091e562df848a84a318ac0ce87b10b6e1e547a882508def149437b504188d2146c79740ef81c203ba808c6c31e8a0ce48c54ff18c5e1c4a7f6c3bb15893e6e16682fc908b211453a4f9585f2478a7c3cd01153242745634f839dee09d27bfd2ef136509e613c958b0a4209e27bec33525a93dee691868296ab18e45aa45d98c66176433e4f6b866a26ea7a9d07f20dd3c9e2b283ba8f531ea48bc4e098c66382272acbd3213640c259dc51b0a3e2cea727c51b0a3e2c8a726c1412419387e36991669c17147c5994a1ba29e2aba2c6ca9315fa163452c45eb8bd64adc50d4e098402186a6edc2130ce536ae9b489b29b4f09bc6254da3a6d245bc4d94d6b82763daa007c00f242519c60078670848f003c1234679801e19e216dc00f05b535960078e1e9a97003c9434d29801e3fc258cc00f1631348e0078f7e85cf003c1734cd5801e4c1a65fc00f1f3508ce0078232989f003c8514c4b801e43ea042c00f010931260078e4c9103003c44042c9801e0b2220cc00f08312fd60078bf4988f003caac4be9801e2fa261fc00f1ea530c600792be981f003ca014c01801e382a5fdc00f27112fde007935697df003ca484be3801e3df25eec00f29152f6e0078f7a97a7003c9ca426d801e09b2041c00f010503b600780ec859b003c1664673801e19ca5e8c00f244d2eb6007920081c3003c0704b91801e3e5224dc00f09352d560078dda9627003c704461b801e186a35bc00f0d6d2c1e0848d22952f203c55e4a7f8c662a32532c1130222007403480ae947b2f2c1d48bac941f19649c045ed8042009c1fc85ec93fb460c8b88afc93831bcc83e86f4931b13242e440c3801e)) (q (ReplayFast.packedGroup 6 0xa34a7f818f049511f628a856c884f559c27b9240883b13d409d850908390e7e1f8839e883b3da426d880522c108ae32586250506080c3958329045620dc334439f865604ec797834910be216cad687b30d1a13821bbd10f1e865522179cdb102de35c216ed10706c50b4e28a8728855f07940f486668557111c4924241818e0612118d11b231e1b8c5e841f18a6200020eed1bf0f36512a0e9c0e52235025604a8cf300b6017418240f78aea036e89c80f2812b01240238cbd091203dc0e980db012a32ba06dc1dd19ae317c07b8049008e122467181db197a046402d804f02b6053467c8cc702de036c68a81050eea0dac00190230aae15546858d0f07a216020eec15919ad074e00c805d03a6336c0d581dd048608e467c836b0005077602e801903a6336c0d580f70092011c2448ce303b632f408c804b1a06013c62f802b29be32bc77182ad0ef233e411b80030172410c55183c31a2e4c0c67f41d3808e0abc1558caf19f2056c0aa91b681ef011c65e804b1a06120468784791c1902563bb8ee280830f440908750806701048614003812a000c6f280f7006644640c3c0c1024f04ac0c240f79bca00cc04a911901ee34ac6f28033012a36bc88c80c1000630849038e77030a39d49b280710ee22fa43b093111ce5025673b8095024e39c46f280331ade000c0a68d2b030e39cc1e281d319ca4c2c73a84810a8e41620e9ce771bca00cc6b7814d1a56053c64281871ce6045c04a87cc830f37940a78c8502a239ac0a68d2b012a049c73880331ade00fc0019369247a3dd46728e751cce02cc1e38481208a447c8eb876b05e61dd47714095812a3792093cde5012a379425e8e771bca4d2c672814d1a5637940198d6f022e000c07987cd0ee239cc3b080cf07b24d749a040fb818e481a04ac0331ade036c06a88171b5d00ce092800323ea2ffc036923b1ce600cc67280c7190a47440018bff018e3214092923b1ce647d467287670eba0e7a019cce5086a441473c92fd0946479a001c0031ade00cc04a8e75023e34ac06e811501f102566f280950aaa372401980031ade3e64695811d1816399a04ac033022a000c6b78de5029a34ac7fe811f023a39d473392f105964d2c0e940339bca00cc73a85591ce6155473c80031ade025424b8e7108620f140218e770a7e049c6d7814d25ba34ac016934b0482074c6b182d91be603ec9f04127800635bc0198e75012a125c73884790aaa39e42ac8e731cee14fc0b98ce524a603de8e68c84812b00cc73a85551cf2000c6b795f91b5e4a3c00e8173264e3392019c033084e34aa019cde5012a12d40018d6f008e14fc0198e790ab63c8473d83d501ee11e497084b91b5e1fe43f980e50f161db486589110576394c0ee800901e503de73d83d5000635bc29f95f91b5e4b8423e8e7107b2479c9474033800635bc04a8127005a14fc6108557059239cc1e880f71b5e4d9406b92e10eda00cc23c8c85251e044401182cf1ca601040c387552bda075c73d82d31c5d03de2ab8e73046207c204ace67012a4d946d780f71bc908c69a5824081ef03dc15681511cd507c60018d6f2bf211e409280e51cee14fc2ab92fd1ce64d2c882898f01f7102425e40959bca399c04a8c850a7e1dcc3e492cb1cf61dc43c380031ade049406380fb04620f9c7c081f103aa07dc7298e2f00820abc0d18c23233215d4737821b083a4dea118c0fb000635bc0928e67012a321429f87730f924b2c73d8771005a308473983d1097211e49478111239a013c8028df318fe0b6497482dd172103ee7338095190a000c6b7853f0ee61f249658e7b0f6e1dc43c38053097211e4afc8daf01f639cc0c3d1cd048103ee06380031ade049473b853f07ce155c7c081f11cf207dc72984fb1c5e0ffc0c3817319c9025629f87730f924b2c3db87710f0e1d84019809500a602cc25c8de519ca11e42ab91531cf211f473840959cf60f9c73b8091000635bc29f8de5024a155c0678f81012a07c473c81f71b5e394c26a8e2f09f6304c27e82af034610341138f78812b0f9c09280cf1f0207c40fb8e531c5e0abc8cc8151111900ce3b987c90ee21d8425a8e77000635bc29f8e730ac60f442048125097240fc23c8d308007379423f80331a56000c4248230800711fc3e98e771ce603ec0019119239a4c9c64280772625000e29f847f0fa639dc4178e75006634ac0018e7307a2046c3af87f50971000e73983d1023636bc23c84811ce20564642884900f6102404a87630f8a439c2288e6f1bbe000c1bb931f1cf508c60ac8c8480671f4c6d78e77022e036c23f8e730a7e03cc3b88761105e39d41e8905908f2120473890e71cde101481f8c85018e47341208231006520be3e98daf0aaa46b23e9c7d3102f053469547d39cee11fc739934b19ca045c06a84bd0f9b477c9a2447f8a7e155c2ac8e791cea11fc73783cd0f9912f60a78c8488ff155c73c85591cea14fc61087d306fa12f4695816f08fe36bc1ea8e7b0836485c5fb817904a6339225ec557097a39e23e9c5571cf214fc2ac8e751ce20f1c3e6c47f1a5612f60b7814d1b5d11fe23f92fe884f109c7cc8d6e884f37940a6812b01f64464993801d01f10ebe06f9386873f4d1473b4263a1362f4c05f423180b601bc038866c8067045c06a803301e607543b887731c320f5c3e687c91cf6) (ReplayFast.packedGroup 6 0x241c10f83eb0a3a15a404b8763223a05ac3db88711f9613fc26e448b89164e3c4b241ad803206b449a448b80b2017414b889f0506000a10fc04b008a413465141d780b201742168e9927e6028c31d41ad820a248c47b911d10e21d1c8f588ae803304140d680190346016c02c8017002a01140238185120626cc8db92250002385447e4019803206b60d681a3043d006600b80150032006c48081d7089b4f0c00041d79fde23fc00d8019002a005c48089050b7e017402f85e5009601240228047012a318c0eb817911f214bc62c41d7809601240238f031e92120463141ad8096011465b41a386be2fb459e8bee820b04142ca81a3035a075c83393530dca122c47c8905118a11ec46f41d792122fb459e8bfb0696237a0d6c1051dae012c76983c5008a025405b80491cb6011c6c381a30b2a198401d801900ba537c69e802d022e06b422690390fc607640eb875d0006390c9a081ab047232620d6c04b1da60f140228095016e19840d687e5089e13e476d41ad808e361c3b791e483471654082805b0096012401d8017008a011c04a890721aa03e480a81ad1b0e3b5c72d8ed31a7a390c05b83c501aa045c0d141ad920e06b431a8bed17f6237c1a589088b3f0d2c4754569808a025402580470ad11656082804b008a011c04a84cd02ee15a6aa38d8c899b3b5c2198ed28917084c3bc442f89ee35aa180c4f711ca224c89f88ca835b435402e805f1fde178c8244105820a012c0228501196e23da08cd5bb0995041602e805f020a06b408c8fef0602241c82490d50bc50c0608281ad023201140258cb70e663f3c10f411992ca0464484421f808a025402d80590096011c02e805f05120614296912b160610cc6c6816b1b8906b608281ad12c601141a280490cb247f47c1889f04fa315c19b8fd8835b06b461e805d00be3fbc8fc821f11f2241402d804b008e06ec46286e52ab6408c26690d2843f016c0258045196e14b48118288835b017402f8fef23f2016c0d683552046087c144c0450096437210fc05b204623ec47e84f51c4906b610f81ad120a06ec41988c48377016c023805d05760bc408183031af106b610f81ad1ffe16dc7f781bb0916256a0ddcfef0b6e06ec4198a0b119906ee022809500b6012c02e82bb060606ea10fc045012a016c025805d127e23e44198303119606ee17887b2835b017402f8fef23f21c1c37e8045012a012c02480150036011c1fe81ad127e23e4578893712761aec1f6862d09ee56c4433885f283e3f7410084dd0ce205ac63141ad9fde012c02381ad11da23cc1d48d8d020620cc46141ad802a006c1fe8fef0096011c0d688fb128a0ea46c68103106623320d6c6571fde1c1c853909d20d624144ad868b0d82200c3288c2f1c122552082c10511ee046686a901500be006c1cc801700b603e402280950096012401d8047023202dc2198e051b1a39747708e45022e03541e581a383ae1d5208cc1a30036017c1cc90151dca046472341a3808a025402d804b00ba017c3a886550f1e0c0426587b3043e3c2208cc04b1de6011404a804900ba017c2f18f0f0eee3142082c045012a0d14024804700ba017c3c58fdb10ea21cc43888290fd204140d189290232255c0d684331b22397c15f88dd0ea2178c2b4895c835b012c02480470b56167c46e875112b90466366874720be011404a834500960124023805d00be06b40dd85b70bc61bc43a886550f1e087c21983d11cba16ac0ed887b0231087e0258049008e3bcc6c88e5f090231120ddc7470096012402391c90b66246c4a99085101a0c9408c8d911cbe0afc46993c106b61e1a08cc045012a012c024803b008e02dc2198d8d1cba16ac08c92b4835b1aec41486ff008a0254025804900ba017c2ca85e30ad206ec3bb8ef3085e47f4918804b0092006402e8289035a2664a0f821f1b2d1dde219859d1cbd06ee0dd919e8ad316ec2cf81bb88663c3a0d1c3451fb621e43a588730fd2194c022809500b6012c02e87b3034606ec4ad8751060506ee1a2805d00be16542f181ba83470d1436681a30d7617cc29bc5b703771a1413e83728347012c02489570a6e15a42db85b312b90416082896103761ddc0d141bb85f222ea082d263020a256c35d81a305f222ca0d1c6330ca617cc2db86590cf904164948633068a3f6c43987e910ea20a435d81050ca617cc2db87c4820b42ec1a286d50c66498c2ba8045012a011c3e285b7104e467c3788835086604846c89543057e068c72393351dca04143e3838c820b1dd43bf80090209068e0d191d503751f1602580490d0a306c7fc8d228f673a9c2198e9e8f170d14482890722f621c43a38c5723fa222a3c3cbd5112d1de602480450cb209ea257c04b008e1aac25740358e5620dc01a47778d7624b23b6c137029215b4471463d8c7a513a3b3c0d50f991d4602580490caa4dfa394c65310d919a632695128a0b141480745ed8a5256422c0c5d1281513f617882ed142513ee1b68fd71e69029606580a489c3480c1949168868f0d1c92644718e6e1a7c84c420f8c8a186c1078470877f012c2f683be89b714b427684eb0c1a1aa492d44bd8cbe14b423f870924b61cf434f86a90dca3e6c2758a431d1605446fa44898cae2f6a184c3091b8d11fe7be847f064e285223fcf7d157510ee32683ed088610ea125d1cd0c72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3432f826501462eb448e95ad0896219413e879b1fc234d45578199141240ac5b94533888a2c92291c5b70b7e47a45b7451186a2148c4ca85111e89148e1a883350d862dcc3669449177a2aba231c35116ba4f34438874708c6282436183351e8a22a43898995155e18b40058af288c7282438686c3066a118c389451190be3cacaa48b2488c72dd431789950073118c42f8f2b010e00e428a856b155e404c2c1446396ea13fc043908516da282401386c31c6a2abc9cc871516e20a6c5368b250a2251348dc938d08c513fe27f8b7480732dd40438039141113fe132917115e5072632a85d703924512257c3d107aa3bc2245c4f509b9083e0238bac802b0054107400b802a002a013c015004d11f600a8ab088eb00545af4471802a1762232c01517b10ff600a8572874700542994395802a2c62180c0150b810a4e00a8292845f005411742ff802a19b2172c015114d0a2600a86ae84e30054450423f802a409210fc015187d075e00a9018837700545e441b9802a40020dbc0151fcd06b600a8474834700547f2418b802a375a08cc0151f89041600a8f6c81fb00547c940ab802a3e3a054c0151ec5025600a857080fb00549764075802a3d82031c0151159017e00a8f5e80bb00547a3405b802a401a02cc0151061012e00a8e9a8093005471b4047802a38ca014c0150051011600a80748037111443040198cae186a00bc64b0b21005600a890d0036005c00c8045008e03f402280190036005c02580470956156448540158036005c00c8045008e03f400b8045008e242c00a88f70a46006c00c85590096011c78a95b31e0100ee320822a8037005c0228047184a46da00bc03b0036005c00c805900be117ca4488e2807700ec00b804902923422024c8e30037005c00c805900be006c2328209051a1964848401b802e0414031807d0c8204dc00a834b012a408443c80170e4e016c02580490036011c02e805f060a435438e8fbb07321a7c352818b02ae444c8d488f70b6a0b943c8873080fb005c971801880c7005c0438015026e11f41a5889d0652443c7a8902112be21e47e9895d0ea225840d088dc802f018c03e8019002e016402f855f02a254547dd846080fb018c054807d121a005400c843f108623dc28e958680fb0064022804700fa210c2ac89b280fb04dc00a893702922fac03e40a98152052423c8137002a1c9c13c80ab11ee00547de88710e8e046400c83f107da23c422a894723d622c208cc0151f7a21c47e58019087e012c94d91c7128a3c8c3be88cc815711e43938279129640dc48340a9802a1b5c09b80a90156167c475890718f621c47a0917f117502ae23c801517d61db2054c05b00b2017402f912a812b45fc887888480c7018c295890d0032154c2ab804b008e434a03ec8e50ada2502031c0150e4e006429e8553095e155c02d8049008e0174182925115ca37d201dc03b0032016c02c933d1c4900ee022804719a6005400c804b008e48f42558beb1e31005e02c809500f9005601d89350346018c02d8017002a011c02e883305f602a425e88dd11d622ec4a582ed2786052c4a0813b02063532054c0a9106602ac46b88e7278624f423d8b968157018c05481190686006421f883300ba016c17d952101560124022876881570c947f7804704fa08fc11b80ab035a24ec45982ed020635e20d6cfef00ba19247dc844b0d721b0479b895482330464031892c823302a44198fef0096011c9e18119000206b41958ab5118223940818d8d075223da0d6c04b008e3afc6c28ec70902243208cc017002a011c46b88e7127a0cac08c81030296251c09d8d4e82330114023852d28f502ae46b88d31146192452b40a986aa195c00c8063009601240228047015202ac296867b029209d414681190ab2054471185eb1219046602d8da2815702a400c84550e0e005c00a801b07fa052c6ed8049008a0d7c13840a9a30a0d5400c845500c6011402380ab1216156426d8ff70dca017402d83031fde1c1c00a801b07fa2f4c05481191c1e252c59d8f388153252448288e90152226c4da947882331aec08c893706022bc208cc1190376230208cc47b035a230c27b88cc815700642ab80aa81fb155c8db40ab808a29ba054c94908d224fa04ac05b00be154c08c40639fde4e3c031805f0032016423090990d72012434f805d00b60c1402386a505ca247c4488929124650344644063aa6643547f787070032005400d805d00be115432b86351b4a0ff430d85e30cf2571201dc93500c63fbc022809500b6016402580490076011c0eb890710fe257405480ab1066061446e8de11ace384c0dc81b701fa04041d141d78032016402f84650cae117c7f7870700ba43546d294b108e2178c0c59539276619e2031c0450032016c02c804700ba017c0318c3d0dc61194833835f030a1c3a031cfef00c6253c0258047127223f41d48d8d020620cc46740638032075c486870d00b630f417f806283af11e47f7804b008e247c47b83a91b1a20cc8a841ad8096011c6cd41058032016402f846480c748ec71240198032018c0d688ef020a06b4491801b00be0e547748045008e23dc2218289029e2c0a0d6c1051246016400d805d00be06b410f829700060a0c0eb94831139087e0828019124606b424583ff0a7e011404a821b271e445c05190fd1296) (ReplayFast.packedGroup 6 0x163c37190b10e7214041a28087226e21ac3a588690e9221943f484f90d760ffc7ab8a4b0a9a0bc483b843f0a6e22aa2c7c6bb1066293c560913710ca1fa48b4914a8a933cc442b854e8a17142c2a4449989ea12622c6cfa721f106960e281a48b07111c19645819466284a26ec4dd07de0cb22b9d40102c915b61a4836e8ad7193422287e68ad328443058ab6883f107c0b34567a0a648ea299cded1bd615146f84523a25a2af2288c7fd1ead141679d8b9681c3038407c44ff957210f617c89d083430cb421e8641291243540d0822b096327446148ab283430cb49c79489087a25f44b6834b034110f621e847ba71e267a21ec641291208ac55c441f830203e20d0c5ad10f21d2c17c86bf180a16fc2db8bd7065a10f48f481a1149a2acc9ce892712f90686320822b0342107c4938a70887b0cb455a8b8520a2249c4cd43bba73a51c453b432d88f621cc3f4843d14b20cb41dd8aff03922bf45a39130865b0cb48518b0088f707241968b010c9649d452c843d88f610f4549447b865a148a21ec3bb28e22bfa1ddc1c9065a2c04325862121162a4c4f291eb066a1b0c433885f0ff63cac93a8a5904260d6c80e907b15f10cb6196833d90660bf2196c1c915fa092c000832d010e443475482f913c90cb657e883314b20bc40e4824b15e200043308a59020635e48c7811105df53ec2b1424b84964f0c043424b839214fc3308ae108ba111457e853f1066386c52c934305e2448475341c985de0cb457f833d05de2bc412582b508d21c044f281c915f2159c4198a5915fa0a6435f87a884970cb457f89e505de092c58095331066021c52c82ed05fa15b2196c9e505de2bc423d8a59065a26148bc8afd242a1e8a196cafb0cb20bbc57889e508f629641dd832d15261c240e48af904122f4c57083eb0ca245e483e85250f4e2c041af843c8777279423d8a590d860bbc57881c915f2159c1dd447b93ca1b0c19a81c915f20bbc57886db08f62c04327908b15260a7c1ad949f056a14649499165145d11ee57d86e506c2419a19ec06116010cb623d8afc85df092c58086e305de3f3c54942ef84962c0457d89e503920bbc146863906aa1964419885c85df26144638afc8497279457d865903922be41a8824b14b241f457f863505de2dac57e86bf258e3f4c2db85bb10e62bdc85c86c7082a2a34340833324a90bbe393858c8497072457c835115fa422c17c8a931fa64d3443c832528e9072657d832d1602422c54981d1065a2c048458a9304260bbc0e48afd0dce279432a8a5905fa41f457f938516d612c4146833d1f8644d412592a889632bdc4f282f9130a06cc0ce8e3a865b279457e84b1130a15a457b84ff065a296227fc33305f222dc3cd946889630bbc4f2935f15fa2bfc19a84b115ee4214432882311aa2962258caff066a18e457e8355010e0be435f85d129de4c64570858f033212c415a82652306219442f879b1fba0acc34d850489630cd457e82f90dce14c41b384b115250bbe27f82ef15ee174495842ef8a222c04370853313ca2bf452c82ef0aca2bc435f82fd0ad6021c2b6c4c5221a3aa22b5d55b07770eec15a453389fe14444118b0089ff144458089e5130a14cc2b48af7065b2bf40e884ff065a2a4a2b4c5d10c661604a3681eb1ab914ce4c2851116021b8457889e514b22bf419991790f461d1c3cc8c57116e2bfc9c28af68a232bf4578806115fe14cc4c2851118ad14ce4f2806115fe2bc440f8a930caa2d541f58533053e149c9e688711f9652f4415929d056914ce4f2806115fe41f452c4523a1162c02288c85f1e564f3201ac64b006913fe2db85bb23d22be220fc9770342267a15ac34116ea00e419282b5155e28245b982f906cf0d241b788a90f750d065b980390682265450482b5118e2aba01cc03916ea0d9c60c899486cf00e45ba856d00722dd47b28b6d16e630a45044039856a2abc01c841f09fe26541b38b770e522c9227fc2b509fe144450d8b768a230ad455784ff14da107c01c832b0e0e0d545ae8bd32516040c85081131b0913fe4198b770a22282220fc2b5155e0cac5b8841f16ee0d2c34e8b72883f2dc431082b5155e0cac5b98833209e29b4435874b0a4500e615a8aaf0656021c5b984ff00722dc42b9869d16ee14cc2b4403996e60ad45578039132a231c504403989fe21943cd8b73056a2abc195870d00722ddc3838bd3051a282420f8199205513fe48e8b73056a2abc195870d18ae56b427f856b132915ce15a8349155d148e15a8aaf28720c9c5044463869241421b3c35516ba0d9c5b942b596e6148c2318b75056a4d34536834d1eca2db4a8a8b71183a44a45bb42b58a464d34536834d056a2ddc5b982f108c62dd47b28b6d17ae15b6a8a8b70856b148c9a68a6d069a0d7c50482ed0569148e192833f06762dd450489950d8618bc29181d116de41ec2b64523867e2dd4504833b132a0c945368b7318ae21ac3a582ed28bd118e9a68a6d05e20d345048b2705fa0cd4a308b7686cf0d9c5bb847908c50d9e291847908c62ddc1b0836708f2118c5bb86e520cd148e536847b069a148c5574571866a45e483f8f348a4729b4081847906be43421b3cb710a460d9c2b6c83316ed15ae7ef8b708ad3265443387fb010e2c9432695408a672dc43108533164a19342b4851310c115a638385330a7e)) (q (ReplayFast.packedGroup 6 0x39648bb841b84ba02cc67c4413879200ac05c81e70e9e1d148bb87810fa20e342dd85e0881f046c75c91bd0a7e104c97b42d182de3b32042ce8b1866076c0f281e91cb239ac0428ece8473010c8738ebe83e705340b78dc0835f10cc9a58cf8831f0f1c1e68ebf06fa3ae206ed2e9186603740c78e8b04b63adc0d780ed17a237040b68d84835f0b442d340dd81ba037c12e825b183d063e1388ec702420f34069818f03e634ec0f581af047215d464b840f08271034764440fa4160e3a1e1cb1123b50e2e1bc83c307150fde33091f0846b183c11a8c48810b477401280848713155c5f4419386fa485c20d93310b52064c93c861a86f7135415a43419d6a35ec0bc8cf48673163462b4097a3a6025a188c00d17190af62a08ea2840f12dc76a41dd86a23cb20dfc64924d1066e1a58203065252ba0c6c3352a86433479a413f9e4a566423a413d8cb23c8c9488fd12939036605195091f220a3410494c6805f1ee4231400d8aea1344157800d157a285c197862705361b1409d9108801b285c006802f01b229ec26880371742268c19c819d0d8a077206cc4d1006e024c5cd80d90b7207445ca40d99742268c19c819d0d8a15d49db87d710ca48c2049cc471886084c8be865906b60fdc0a094c1005100be013800d865a003455e8a17089200bc14f86c51c16134401b8ba120e2244a017c32d001a2af42248341142e29ec14c84d1006e2e8427b862907de1b1419a82ed2b56219c432886b0fb21e6c3a582b325660664209840f005e2e6c3318374805f0244106863920c10036580800d10be285c2ba8507037d00361a0800d0af2285c0cd8577005e112410d85751fba2c041f7893301b206fc27b832f0a0e48dc82e8867027a04fc235809281b324cc50b8341089200345808f5b0af2066c2bb802f0536086c36285750aca1c040c680d90eb211ac23684d709a606fc1f7829b065e141c1888867040e024e3ec8743081e104c3af80bb0125036649983ef1fba134434a82af09ee141c26f8867027a04fc3ec840f08260f4c05d80d9182506364998a17068211240068b0107de3f742bc819b0aee00bc14d821b0d8a15d42b2870109a211a4157875909ee141c24184df10ce0dec09e813f0fb21d0c20784130ebe02ec60940d98ebe1f0c3a1837b0862166c1d8400d9602165c7ee818d040a081c2fe85f1142e0a6c3628575126624bc0df84f7065e141c433886520be1e6c2bf82b905660e2408e800d01b2035c26f400d801a4b220dfc4d1055d063650b857509a20cb40c6885f0b2906360c6832d0c520fbc497893308da11ac50b829b06821b142ba85650e0213447ad882d055e13dc1978d070e320c44432813f0f3633f415c81e9023a03cc3b5877f0e821d5c2cc82bd037d063650b829b0d8a15943808597031a1d622cbca170aea134442f8b010b2b0abc283c4f7065e29fa0c6cb010d960d042ba85650e0213441f78629105a165c0c682af855e2e820c6c6290e0215941f7882d0c8e285c7ee829b068216dc362857509ee0cbc53f84df110e219c432813d027e417c3cd857f05720acc4998b950712047407985b10ed606d40c68740889315d41b48b01068216dc50b86c509a2268c01b8ba1033a0ce427b914310ca1e6c8df879314f50d061a08b008777146caa943418682285c2688575055e2e8430f86c509ee538443387fb28222cca1a0ca170d8a0cb43148341174213dc60483350e32219c82f93b703320cb427b83350e32217c5cd89a3065a13dc2688a9706760a349d243418aea1344157c037271e0da210ec6350cf9065e0e281968343508c0e6902d04e900de01b918721ae2e6c508938b06a22e5c36682f90d7e45ec439879b0fd24e3c20586f3133a2e1caf58333171e22dc0e88a74806f4e3c8c38037081626645c68a0d273a51c45384037806e461c5cf89a31852285a01bc341006e192c10e85070b8a21d43fd924929120cb201bc341043a1af401b81a0843b267c1dd8a12806f148481d85c50c3e15943258ffb2b0615ec9218875079a048482f87fb101612e42be8665006e0abc3fb8449043a223c61145918d7e1af450642198432051418f458f97c24fb48754537a9a20d5c41f450ba2d21be225ec5090a262a7a258c4470a9a557440843db819a4f7c2b143bf95720efc29b84b10b1e20cc1ed84bd14a60bc423c8ad32686449425b91211d510f6e529810308f2142c569852d0abe43fc8978ab515520f6c37b450b88f212dc710912f1acd12c655c853708f220cc2589533098a021c25b82fd15ca3aa2258c833271e2ae429b90d509622adca5886b913a20ad45268f27156512c6258897c877f142c29b870d0b1e1644553883314a211e432f925b0a5a1b8408185252be6367478084c9077d16462858537154e20cc528847907fe2dfc2208103213e414c91d81111acd142e3868a9d0b1e14dc2858591010e11e4419865f24b614b43708ab507523c041de83db2412467485f45918a4a14da285c6bb096e142a2c7c58f159614dc56e851b08f20ffc7c3458f95760ad429b86bb295114de2c7853710662aec17e938f12fa274457295048b1f163c04383250cbe2ab43718739068a42c42808c2d10660ad45728a9d09e611041b794670a9914de29b858fa7862ab229bc53716fe2b1c27c8c2d21622b2c55385012aba42f229bc8330cbe) (ReplayFast.packedGroup 6 0xac69d80d5022e11941ee8ec304be01f467c8c970f9a3b2201ccdfd0072001c6c285551d9a51ec0b7934b1b8101360a78c96807337f49858039000e51ea01cc039009a37f49858cf9005634ec0038d8517e2481c00180c704fe453464b4039809a00e476180071b0a00ac69d80d5022e00fc3aa83c50cba3afa026c0b11bf900e691e8dfc805737f402c8dfd00563b0c067812b000e36140b7933d1d9900ae6fe80071b0a016c6e0802b018205ac67c402b805633e402d8dc1000e05ac6c2402b8072016c6e0843f009e37f4026855502b21c4464b8eb9085a3ba403d80bb07964c5c578875d1bfa15540ac8c97005604ac0038d85007e03fc3a781d52046301c022800307d23a22026c00700f100e601c8ec707a2325c05d8ec90812016c6e0930f000e361401f802b02361d7c3a98dc1000e36140b58cf9000e36146e0804d02da3ada026c26104d60134001404f9bfa05340038d851b820b446e080531d7201fc76383cd000e361408d84791bfa015c29f84b900721fcc64b875d009d015e02b8dc080ff01fc260806d024e37f203fcdfd029a37040038d8502de254476640539bfa001c6c28053029a370403f855505a101fe4ac8053800e014c03ccecd1bfa07cc6c2405b829a37f202cc14d1b81015e6fe812b000e36140b5930919f1014e6fe814d1b8200e464b802b000e3614763811b007e05ac0b68cf91d6e014c02b8557009e3b0c130875f017609ac001804d0ea5015e0c38dfc80a730cc1e083d107123b0a027c07b0aae3b0c98a8ec8807b053c6e0403982b237f2004d0e71d71001e6fe80071d9a00f4763800900723b0c2a2804f029a014c21884351d7e33e424f80c1212a13c48a388330ab62cfa029c04f029a370401e8ec700723b0c1e880071d9a15140ac8ec9192e102405d9433261d013e01e8ec71a76047c01c8ec307a2001c7668545001211e425c87f30eba013c6e0814f2696325c67c93451d91013e7638d3b08f23b0c1e88ecd0a8a4b8201cc1e3001211e401e8ec7024a001c76480391b82053486d8d3b029e00b408f8c97009e0cb42068eb907be4972027c53f07fe041422981d52696013c67c934101661d7c5f984a11d720f541e3818f07323b3c75f85d3077100e60038ecd00123b2409b8f8d09aa00e2026c1d91cb100f676480071d9a00f4afc8dc109aa4a3c07484eb007100f601e85591d8614fc09280071d9a11e426084971d7e0f14218804d00b2000c05e8053018e01f471881fd1cb23b3c331859d089e43dc1d8404d800e3b3401e853f0ab23b0c23c84971d7e014c0268eb7029e05d46e0404d9d16125c75f803d098211e476485591d8614fc09280071d9a3e6469d811d00a6053c03e804d1b81014e7649253192d01360ea8f991a7600b40038ecd0862399475c804d017a02dc735826119f101361e280430e8a4f843e883ff2636502201ed23d000e3b3400484971d7e3b0c21883c5007a010c23c81251f42451c69d802d1cda000c05e94971d720eac3c68c151d16014c08e8056807b03ec64b8f9902ce3e6469d80090212125c75f8125000e3b349a58cf9086e05f475b934705b239b47458df3023a478401e4009824a0434afc8dc1000e3b3400e93272925001e6fe80091d1601e46e080070aaa1254af892e71a7604748528ebf00864aac7618053009a03ec64b40539d16076c0f281e903c2021472c8e6b1d9e390406e8eb8809b12a42638eb8800f37f4003804d192e02ec029404d800e016c0268ebe80b737f409291cd25fa33e401280b7079101360268eb91bfa0024745807902b2370469d8ec71d920484732805380a63b0a026cdfd00123a2c03c800702b2370469d80d71d8e013473593650ee61f2409280531d864b0405b92cb19f23b3c1f18d0480a7155c0f1404d9a76013402980b519f201fc99340079d8e37f40038c9702b201e46e08d3b01ae0024745812100b63afc02183c70eaa07940f080851cd6390475c80f71dfd016e03c8dc101ae37f406380091d16048409291cd081e013c3aa81d503d23864767400780123a2c763812100f237046fe8125000e3afc251840f25fa048c01280d31a76476476183c3080e3ae411c80850ea9001e0048e8b1d8e04841e3802b0086016c802877100f237046fe812523b634ec0918479000d016e03c8dc100f600247458dfd024a07940f480851cd63b3c20d805f1d85001e7648ec7078e010c048802b1d1604845fc84a1000e45dc3af853f25823ae4a5c8c13019e486402d81f7111901e60048e8b1bfa57e4978814d08f2128c6b08ebf029e325c9a58cf900f202cc16581e31d923b1c76192c1081206bc4c742cb9d8e0f1c0218d3b005a3a2c6b0853f0aae12847618085083500266fe8c3305921a9416580091d6d0b2e40c91a70596358c9a1852f05b900262098cf9001205c46e04009882633e40278dfd024a57e40e992f1029a053c25182bb059e3b1c69d8c971d7e396408f83c7263a02cc55087550efe002220dce511d71104e6fe934b239a4c9c0b3801d270d021674581e1010a3902207c3d1031e0f268ec8ec2871b046c2408eb91d9e0f24015803f082639ac207838d17be1f1c3e787d10bc216742e18e590836015a207c03f1d9e3ae4240811b082639ac25a8379079211243e887f1097652e42078dfc8893104c73583c9005617842ce85bb0b7a))) (q (q (ReplayFast.packedGroup 6 0x2d629080b4859717b45a1852116b50b2690483bd08b21a120dccfe91dee18d400c4127a4d6049c05c81b905924b6c8b993d905d102e605c8b9117ea085401442c784060fc437f92470d32408443885fe83d30b1c29681e8836f1ad415080eb036d05fe14e834d08d2146c09d8fc70ef605fa15fce81086639fa0fec1fd0a5650ac7e694b324ee426c15f82cb0ab20d8c45c41fd8a5607f4167855d25ba3e32167c52b03a63e320fec1fd248a50ac1b142cd81824d2c98641fd83fa0d44295903306920d34a158a5483fb07f493b852b26963f34303942b02a20b3c1a041fd858e14ac2ae84c3059a4cb43ef81fd05a23f34a46915714ea2e5c5528dfe85a30b1c7e69157069a29d2166d48d285657941a88ae51bd10b1e29582cd0ac20b1c7e6860724ee50ac0a882cb00720b3e391847e859b0b1c330852b24e20b340c185591f1212aa166cfcd213614ac16389b2859714ac9d6846f29e612ac348855a858f1984295927124ee074c96e8c611ff90afe0e992dd0abd0ab63758c3084ff0a741a984690bf20eec234831284f31d2c79d426d82760cac28d904110be413c2f8826c84ef2454870427180be0ad2136c5ef0f69097e1f883a90a2e41e494d42558cbe3eb2127cd571bd109266d08245999205cc6f8423982de05cc65d42359b6e33bc0b58d76846718dc0614231884a4c62042cab3010a5332105c669243e4982032c065098907fe92c902d0cfd07de2db884b10dd07ce76284f080f30cac03c41e98002157a0f3c35121b1079619181570639078687e80a31a69076e2b181d99c2a021a0eac2cd265906ee84d8bfa836310b407b41af85fa3ab20c7c64107ea5454a28815724d9059e2ab86ef0d0a4e6c5cb41318cc245aa093c215189e09b413b40b985425312028ccc502f2354a002c20d031e0c840b382c7000a4d640c7820d06420a9c14f911b0d5606ec39b80b9140635e40b78dba800b00140c7820d06420a9c0dd829f00a22b6c7f1827901710266513809915c62cd45a08b4314c215c44fc409b89ee0cb2002c18f041a0c8414f800500a304c443140059fc20014063820d031e0c8414f870b24460a9c04d8029070608cc32c8f89239a1a941be8245271e446c0d7932500a24d0c2ad928d076a049a0d7d5610b4a4a920c7c14f0009061e72782b482cf00140a791908173001c0d7800280a713dc15a400584924a0410680531fc64e5c12780051dde07dc2ee941722b64cdc373818f0ab60612002c167041a000c00380530d560c840c393a7250209241b58c93269a000c05c800706d634cc4f881211f2237cc0e993b11d5a00148678e96800b0f3c00241af86d63ac20b3c20d030e014c3558321029a27c2029c20d272e4a04124927f030e3e448d185dd00a60484003405384924a0493f820d272e3e448d1805302cd069619a800683273a1c6b8817919cd063e2af83a2830f412c0c381310609061e10693a7272e412c9a6932d0606157c8348b78824f049c0b3c421000e0cd4095c5811475049e0908ecb19ee05e46c1412198b6000a08ec4fd1ed6290a082c2f31d0d03feaef8b0917722c8200cc707003103ee31a9515290a273486a80fb13d500d69c7896913de03fc19f89cd280e26ec41989f513da00d207fc9ef1eca27ac2e2803d271e25a40038329139a51c489489bb13ea192c9eb40fb864a284c366834b01f6279c4f186531f6621c47a0938f00c225a4187927681f74e3c4b4862b0406278c1f8926481ef3ba419640f3899a33ea074c01d00461bac58340dd8dd243cc24340db827614248c180cf9ed2217c7ee906e816b0d448b18805065a4174316868d0d2a4522059c3431c46001a058cd110a7902161ab8ab280ff495ca3b868480fb06c40ff40798c5a0fbc2174077864e0d9a02fc51f073d016e1e5930480b3182411a40578d7a3ca200ac6ad00290156383823080a71c2c6c0404f878e12ba026c20b034900f62c8905a805b35141568eac805709c402f855a8013361c6e1816f1db9001e6fe8009000e36140158cf9016605ac01e8c9680574d2c8e6802b02cd002601c8009258237f40278ebf07b2002429f80cf08be0ffc0168cf9000e36140158d3b01aa045c079816b0ee237043b093410099013e004853f00723b1c0038d85005634ec06a8117007e0f1c3aa8dfd019e013c75c80391d8e001c6c28481078e00ac69d80d5022e475c91080db07fe172ca698ece809f0f7c02b402d801214fc01c8ec7186600b41e083d117d23b0a016c009009e3afc0298ec31bfa030401c8ec7000e36140158d3b264e47340108077192e106c02a802d00af07540428131008900b6016937126710156060920f0011014e01c8ec7000e361429f8c33239a2fa464b83df07ce0e32027c0090a7e30cc02783d917d1013e00480392581002600480391d8e001c6c2802b1a76035408b8c3320b203cc1e883cd07aa0f1c3b58ec31d723b3c75f87751dc60aec0c98e59057e3a2c2328dfc801300e476380071b0a00ac69d80d5022e00fc23c84811d7e03cc3b8804f18460022027c0071b0a00ac69d80d5022e03cc3b987c90ee21f5401c8ec709023afc1d384791866015425f8dfd009e3a2ca5c81e503b60f747358e591c2224ac12a8670809f01540ea8131009e3b3c0f385cf1cd603348de83d70aae3ae476193051d91013e09880071b0a) (ReplayFast.packedGroup 6 0x43549c783d907ce51b406a402d802e03ec01a90d50e0a426438e87210c0204f401640d58dda38a2016c6610a7e038419688330dba0bf40908ae505e63aa47568d791d2e34cc0c780d5079a101482c815d005a3a9c7c490f081c3056c17780e0827b005c86a86e10dca048617e86610bba2b945208eb2808300d400b95330e0a08a42af815102421c7430087370e7a1aa43728f9b056a2b940204121802e1a7c32f873681f74f0c00b4035889a005a016c0cb2576158a00bc0351f760cb401a90d52a2a001c390869f0e46181c3008fbb271e03ec00b8ee9046251ac1ce9257219e16bc2b18073258a553c446800302422664af586ed1361005e00b803521aa54540038fbb271e0704016814f20e60d040d0844301432a7419389f6810b3c6478684051dd501067588dbb09aa3ab2016c03501f6158c01691a5019227c2016cfbb271e00b476f403581f6072c2b184b5067e0c940e08017006a1b349e587ff10e61fa479889d0806b03ec0e5856321aa0104a35833f064a4e3c0e0801714260d4405080fb0396158c01a8041271e4354042915b172e54d47bb40858e0a18d40cb8d590cb2020a01ac0fb0396158c86a804128d60cfc192938f0382005c0428157006a284c1a880a19dd22a641638b14806b02140ab80fb0396158c86a804128d612d419f8325007a070400b8ee906a21ffc01a8a910ca63e52042c0fb039615842b1928d092a01ac38280850e3646dc9d186b1015e09bc1358c4e810b03ec0e585630ac212542498041271e1c144408161017e46da020c0fb039615842b1833f271e070400b90d50c82426404e804115d2055c0508085251a02bc24a85610ac64a34248806f00e61a9434f813f055e0d8c09e8f230bba0622157c8b505c60bf209fcc8d03da4944247408581f6072c2b18ae9014219042b0938f002e1344042813f052d02160e5804101f6158c5748157067e4e3c0e0801721aa065c8ad818880834354320809d01f6072c2b08563002e134402080851871010686a8641013a03ec0e585610ac6005c2688041070e10b4042c157014214f40578b0e808303ec0e585610a020cfc192938f03824354157857b010a0102157c1c10d9a03ec0e585610a02158c25a833f064a005c1a8917b10e61fa43ff8f3113b5072e19f8325271e070407d801721aa05440ae81cb0c8230e4214842d27720fcc99480732a9e000c0c4831d068106265cb8bb1027606220e5c32d02ba0cfc192938f038203ec86a81cb0c6a0bdc77441cb9dd20e74039954f00060d0418e8283133d070600b90d5062103ee00b84d1006e4e3c00b84d121aa1c3415790d501f62acc00b843f0396070422a80fb15723af434f8a9d0a3a194ca9f89d112fa21d417c92950fba48fc2db843921da2ad207dc1c12a2a0c9422a801721aa0d2c07d8a13061e0c64163c98715d618ac32982c68633267c189c19b165d0c3e58a899903362d3207dc1c108aa435407d8999065a066c59440fb86960cb41878c4d01f50c3e305896c8383005c86a81c11f760c941888341061e274455c8ab3186e25f20c4c18913010c3e7dd83250ffe005a0e5c721067e435400b94b10e3a190c84c81c1887e06861968311068206844e88ab9156630a44be41a18696100c4cc922d133d065e31a8e6280cf19647bd4017802e0ad2016c12f21c5005e86a938f005a18d4a58801721664eb4a6c860d03fe04d49b480670abe3dfc0afc3fb0c321a940fe84c30156072c93c8c9b0212065c01441358ac2156c7f48ff9026600aa00bc52b005a545431a830f271e005c86a8061026a51dc2ab815f0381063e74b840d1925059e6498ead081a3a5a0afc157082e49b209ac52b002e018431a938f21aa1c1409a856328d64aec32c8c491dd104d6a8a863502a20574195926c805b0c3c09a80670a56155c0164067a1660544428402d802e018486a938f031e057c0a8814d029e21442aa8ee9000e0e7492b90cf00e64b14033954f005a10240b3415f802e018486a831302ba057c38e860709de411c774415f8d460cac2774135861e435400b938f02be04d493b816100c247340d0856328d633449f1801d063106860af8161239a49dc00b938f014a53ec00e810d236d04d6187815f21aa005c9c781350a5601840d09477180607020d0c1a10ac508ee3598c8f1d290686a3592bb1dbe055c774413582be43549c7818f01fa157c0d0806f098604d40d98b2b0a4e37d4a1186108343158407e90d5271e08ec7e681fd0c32183484d81a082bf057c859815510a1057e7cc90d5002e14ac03082ef10020c4c071815f0656426c8db432b86fe3ba2177c12f05dd063e509938f12da043c4e88017006a03ee0cd89f6806b03ec01a4017a71e49c49e7864107ea49b409b95250a023eec19290d5031e055ca27843f021e0d0422b801706560c7450943418ad22e5a195c64b08ae005c832828312f90c76141804086271c84a728722861f4e3c08790d506d10bdea52839d26de01fa0dfc5bf037d0a1e34c8838836f0bdc1b7419fa4ee14ac0db82ac8313284c9ce8a510c964f2443a905f03ee2772020c99908ae1af42e2879d06a216b491c922d24fa2f5c43a8871050e0a1417c905f1e82259c441857d00821e24410819f03120c2a181c6bd0d7e28d2179cbe12ac6163a174c10f006d0b768b782d182460582167c33325e5)) (q (ReplayFast.packedGroup 6 0x2e5c0d0ca5115ae2a9c4c081f70d8a06742b541979eca01fc1a28017021e27644eb8197139e14c49cf89d313b620ec509407f834206cc38f8345021e03f49e2801f0cb201fa0d9c1a1068a043c0d993c501fa1c8c00f81cd042218049ee41b38342005c1a2808729b611749c7901b291a13142a193432696553c3c141a1867e06cc0d08345278a197c39f41b3867e18340d083450e7a4f120d0d3ff067e06260c4819786a20d244f04189817a04fe1a8834915bd04f627c81c8807700ec538813d05060d3c94b88790e960cdc1b8413d827a2e2a01dc13d0076001c19b8329269a2b6209ec03b027a0ca4003413d827a51c400b89d9159e0ccc0ee413d802e0a0c3258a71273a4a5c43a87fb14562764a88948913d500ee3258325027a00ec538939d1f4628e419f89d8807700ec10d8343027a0d44192828303a23d2c5e0413d84361c341a1832506a21a74386864b14261b0ca4d86890db21b54538917d03a205245e08bb30a42229201dc325271e0cfc4cc801703ba2b3c201803b1615048614d80fb91a2418c23140e585da0d1a06ac29b06ae0c32069c5b70b7621ba065c017010d02f600b8011010d00fe00b91fe80230be401f80bd01a64e3c07280d50cc2005ca47853100223e34065948d08ba358c22382bc81ab0ad401b804112fa0a0c31280d50f7e1fec3348a9c81cb4e3c0698661007e005c92f91272192460400b9127219235546f140cba91e0cb205ec0d30d7e0be406584b70da23ccc42a885920be1d2c06a938f01ca02f41928f6508ae26642e2857d0552043c15a870108d2392a05ec0e5007e034c00082f9019612dc19f8017017a37e2072c0d305f2032c79988590e96039425b850f0da21524222938f01aa25ea072c3270ad9032e9c780fb021e0be4069803f0d7e032c4bf829b064e0d241b787bf0f7a1eec3fd87e91e8250a418589a7040217c42fb88d501ca0d8480e40cb85f2034c01f86bf118e0a0c3128c2901aa032c56187bd156a1fa432d86e11f5e16dc28540fb85f2034c01f86bf006e4e3c09088c70506189407d80cb0dc22ad2090c9a5008225fa07dc6bf118e0a0c3128c2901aa2afc0658ac30f7e1ef43dd8509156a1fec3f48fcb0cb63ebc2db95430cce19ac37c86950bea151c26c40e5949e231c4bc40e18a1213cc3a690ae81ab0ccc141837481a700fc19e82f9007e005c6fa9343271e435406981b31c7603545c3819d1339035600b81e31af21c1431a86571b4a545462581512311034e00b8ead1bea3a9c2a391271d51032e36781be807f0ba401f40bd982a3a0a01fd38f007e2af446389a280830c9c09d804080ff0844a604041869242aa01fc2f9007e182c1748333271e25f201fc5152aa100d614d84fd22f222245b0402d8e0209fa00bc0171066005c32f807f006a00b486a938f008200fc19f9489180641ca01fcb9714ea0d3401f4041802e0bf403f802d108a30ac6138ff321aa2e5c181804100064e3ca998c93172e29d4369899d056a2844111833322661e7a03fc041006a005c86a938f0e0a18d432b845508b601fc624883300df0bf41968ae502cd010601a8017271e54cc38280d1008218d432b94b11b4a1154a42869f18923fdc2ab847d1a46516c3584041802e435401a937704fa00b49c78b972016177c9ef8833278601bc0f68a75108a0444a058d791d66040c4d78fbf158900d60168017271e00d413e80bd172e0104419806f12e6276c7df89c6817b00d400b90d50e0a18d4a8a83550cae52c46d2821d0d3e07ec05e825b19c23dea05ec5e325860f8c2b1815d0361010601a827d005a005c86a938f2a66402c41993c3108a309c020806fa30e005a020ca75172e0c0c4ce82b51f7e3fb201fca11133a2e1c6268ab6806b00b400b81b9172e43549c79533142226745c3803705f22adc91f8c4d11322e3a018cead1d4e1024649402da1aa4e3c020806f0302155c016815b02b203e47dd802507363ba40188fb5000500c6037802d02b63eec07d80410aae005c0ac90d5030203e4012839b1dd22bc40c18035003a02bc0a693930e464e3c47a86610a7e0a5c7b9807317860edc0188c6f0e6a3c0c5f38d16805b01bc0c1802d0d3e005c33090d5271e038400b938f21aa00d407d802d00de23d402085570d3e1984001803f0766034c0658151029e3c6ca368fbb27361bb419684091e1d00fe330865f10660bf40908ae52b3a3aa46bc8e971a663a9c71d8d1b007e479405e81df18461dc2069c01700064e3c86a803501f601bc47a80410aae198429f83b301962ec499f8feb274251b48e492e109021bb478140cb87c64d6a037c01701f619849c780d300de177c09e406f802e00d407d856301a6032c0168f990d3e198486a938f2a661c1400180d50c82522404e8253027a01bca0b813f02c203940a5413f8cbe20cc86282e70242099c2d8413d90660442065c06901960b72069c035002e158c020866121aa4e3c069806d00d2034406580c51dde000c8db8e2910021bb40b4833f04ed034e00b802d0d3e198486a938f01a6000c070c297106624645e1812081a700d400b85630082198486a938f2a6603541ff86411f76522404e845301c2055490d891504ee052c68c839926b61bb40698eed1e0648846a440d5806a158c33080d508c1038601a856321aa190404e8253236d035601a80170ac6) (ReplayFast.packedGroup 6 0x26a20d9c011130506860088b9c8337004453c418980222e620a3c0111725050e0088a14827f00444d0412180222aea08dc0110d91043e15080fc8097012c10b83fd06460fe41fd80fb854e00a2079c0f31afe045c69b40f38236347206ec3d307aa367a065ce011c4e05d46d6404d8542013205ec011137e274450993af142902e6372955a816f19ec24440b382ca0ebc0b4407fa6d24d2c2b140618022388a01cd28b0072024c02dc011016500e632c949d052218dc22a8423051e075c01c90950c2a14fc33083ff00c20a2400882fd15ca33cc74b8ead1d4e02dc1e5805b0fca1f2c1c5838f1d3e15d4364849a80c31964a4e82910c6e11542118039212a0d541f992910b6e3a64a7a853f0cc24f141b195e527ba06d47b78ed71da603cc7688cfb106a0de405b83ac807300e4acb863708aa108c03f83f30cb2527414781d705223a649489545251614f484a80610cb218dc144835f03c9018698f8b2300c2158c99680110686388c3088de680c300440ae91211c46184405e40398022565c31b8455084601fc1f9865925224c7ca4e828f2a8a4a2c03080390ac605748c791212252388c5728e831cfe12046b840398cb2527431b845500c2565c03f828f1d3253d4948928b01720d7c0088343007102f615f8ce6817319648338f5927ba1a7c2d3859325850186acb865900c100e6711803880ff1964a4e828f03ae20cc29e4061a93a0a3c29e81d680af00445b3403f8d860a6c8e2403b8cb20c040e14037802207f4295942b01fa067c23f86c90022001c75d8342806b0044598402f805e00d4641822118f900d611382251c5900be71e8e690446325200bcbd127c5004e0088103151d00460d0803f0022037450b4011807600445b280bd140d00460088037002600d405e87ab106626fa009c011006e2ae4509832900220ad400b808700ae00bc00940578dc6004401b938f20ce0d1486a813e807f004415a92d7007d004e0098a10807f004401b8034805f0ca4284802e8077015c05e938f133e004401b803b00fe1c04234805700c2032c01f833301ba15d432b80bd271e02e409f40dd817a2e7a065c0bd21aa2e2205cc34528fa29da01fc565007d018602b80bd172e004401b80bd271e267c0908ab8805f3cbc01740579426032c03f84790a0612dc0088017098a521a01dc011056a032c01d847900ae018420586c726e60c943ff803480af143439382e900fe11a4857880503121a5a01dc0b9019614349c78a13096e015cac1803a80af02e450980cb0a1a12dc9c786d705d2043c89e80fb0a1a12dc9c786d7021e44f400889d5144a25bc51089c30696080c167872d10e621c43f687e91e823d3402b830b0b6e288c34d80dc821f1a3c35e899913b20d2c101872d1e86567a07dc0cb01720ba4509850d01f643e43ff887313b226e43f480d31e9903ee9c7896d0652274205cc0cb0dae143437f938f002202e4193829b069617ec39688711e8253444cc8bfd08d20ad205cc011006e02f455c407f80220ad201fc6df0d8a540201dc03b133100d655c80bd13a1004600b8087002200fca4780350bb6523c1fa8641002e13147dd94a124d900d6008803f271e01fc05e899f017a043c1998035154e03ec05c8b9681f702f4a4783f50c82043c9c780170cae45a42628fbb21aa49b40ff815115ae06746ec4035866602f4a4783f50c824e3c14d924701f61ec43d78b9720be1e6c3d284890cae52c46d28fbb21aa49b40ff86a504ce055c01a8143045e0e1c79e883314e100fe0088017108e04dc087938f00fe00fc05e8147036627ec4b883771461051e01f8147017a4e3c4b64147828e145487c88711e8202f40088017108e04dc087807f221e27420a3c0bd142d00fe5cf801716fe284c0088847028e050c320810f271e01fc28a803f13222a9c199894d045614dc5338b970c9e35945a980fd1e463f0429d403f802e284c0088847026e043c03f954910e23d048bf8ab88023043c9c7807f002200fc05e819b15fa2e7c4cf83131571066e087938f21aa5454192813f817a2e244cf8ab9103a080c1289246807f004431a938f002e00fca5a808721aa545417b84c50bb63b9c7898ea102ba3294095c40d065900fe008810f271e27444b68661039227dc0cd8a16802301fc9c7810f027e004400b845d21aa3b5c1b18e1b268600fcaa785e700063c3c8f4812b0dda004e05e8b96802304fc00b845d021e4e3c03f8011172e02f4516897313b61eac53a94ad06c2386c50c9125040d00460878013036606e400883bf139906e61df8a988367005c5bf80bd13ad004e09f807f002e1c0c0d0832904060a0c312801316fe02f44fd89e90c9a06f41f682868027189414180fb08c6004c14d87bf14261fec5e686690cd627fca1f89bc83434e3c4b680bd08f504fe00b8a01017a34ba093cb3714f902e6326844505063ec43e0884080ff04fc0c48345271e369403f8017027e0d143828349069a0efc32f81b3017a2dfc5cb8a511532068437286410d8e049c935900b017106ce41989b8827f0cfc09f419786920d341df8a48827f005c0438345271e043c7b28189273e04fc05e8b97069a0d240d0413f802e04fc3928345021e06249cf845d00fe14c42628087032e28042ed83091d8104fe03f8f6509ce0d240cb80bd06920d341a2801716fe043c09f939f1abe)))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c28243b7a91e04f21cbca75072e0ed64198b9a872f2d8c0c4811d172e4f3429388710e8e3cd40e48397156e207c508439783120ce4013899c860b04740c442f38c8a1bec650842a84e7138404342279db23b4a0fac047188d07be292822683c309ac8ba41d7823a460a0cec2f3042e06740fb41cb888e11140eb41778b924bc45d3413388323562068cea91a863bec2c38f16819b034478e40a99ba605b46ce403d9dba34540bb8d9c800b00f4002805d86ce001a002c03d076e449c2aa8005019a4b14054403d826640240998305076e08241db81f5224e0ef499581ef05fa0574026855501fa15640f08151078601ac03983b5064a017430e863f29fe09cc1a2803d00424c9a01ec5590aaa0e5c7748685077200f458e81cb1faa2c5a1e1c06b00e60f0c1db43b5a6560edc1da807300d607bc17e86e90b620f0e300860f02ba01721dec3b5224e01cc9e1813309950eee0308006844b0d5c11243b785fa0edc1ad805a87731e1478d837b17610ede02d829f04262bd21dac133060908861108ba487630d0c04343af823a162216fc5c904ba0b7a1d6c61929cd0eae0a88006873f315c187433186622bba1ccc11d000d0e2620a861a81cb0a0c072436588823c2219bc11d2b59073e30686190dd612cc25684c1212e073c9194335866a267a187c30f06a204744cf9557066b0be44b6430f84960c3c4d1424b856a092c4d18351023a0cd44ce869d133d0cd62908351023a1ffc4be83030cc20cd427b81c9133e115435d91b107121fa431b865901264fe44bb4335823a0b544c54303810e092c15a8303023a142403f88712102268a125c11d066a0e6418183370496021c20e897c8497092c4bb8087066a047428483650e96517c178899e84970cd408e8467010e140403f881124de262c901811d08ce14042c4809304950cde0438337052a0cd4284811d00fe20442a68973088a25aa1ccc33507320e9c4ce897d00be262a1ccc33506aa2a5402a8345074e25f44c9826d133d0e3643588791e7d0d96403886b09310cde4198976852b047414a9140866b0ad4187c05b02920d7c025424f85fa093a14ac86b0e96568a08ec337023a0cd44b6411d823a0e3415a411d9efa0a5408e800b013602d214ac335142e0e9c7be411d861e0cb408e830f071a0cd450982950d7642a442f8f2b06ca28c4ac28a1e86cb0e3415a8f7d064a4d3417e839906ca3ab21ccc2fd066a284c35d90a910be3cac41e8a451d590476187838d066a0cdc08e839f14260a541858399226d0e7e187832c823b0c3c1c68f7d066a0c9410692ad052a0bf41d5831f026e04741cf89bb069a3a3a1cfcf7d073e1cec280833514261aec1c6830f052a42a442f8fdd1fea287c19a8a130d7642a44348749071a3d5c4fc411d866a0e34187829514262714513811d226e3e740cb43ab86be3df2187cf7d066a0cdc013896c852b0c3c27b84f9143d027e14a809e8753142427a84b0873321a4ab4896a871b3df4192807485ef026c15a427fab620ad200ac473008e005211cc4f505690146633823900a108ce4548871065e46ac80f8f3e832f0fbcade40dd9e8a284a03fcfcb0e8e126202ac07f1066197c38380dd00aa08cca4e405580aa24641c68833032d015603f8833215a315413f889501ba02bc85a801d00aa044c2ab93a280ab20cc03f891904fe225462a865f01ba02bc01091cd19323b6c34f856300aa06046c3847118722d3c1cd8ed084ff20cc8568c550aaa44bc95d827f216a4e8a13fc83301b901fe48c838d106642b42968f5918aa037413f800100fe0ad417b8ab9156a16fc4cb42f78276370c1a98a7314ee297c3ca8a6a84ff0bdc3658a75031244ec5b88ab704fe2d8a07cc0f902c1090e121816081bb31541cc84c915ca0bf41ce404f9df203740278f06874f3f3c1cfc35f07190e0e2ad838308b20ef21c6c6ab0cbe45b41c683a7073e3eb21d3d34b216e22d21d1c98d174d0e7e37186e509921aaca3790b702a217221cece9119e605dc6bc4399974e463c60f438fa34a27c21c6c6e505f90e2e17c8eb087131b34432887321ea413a0cfc19f03f90e0e1c18d931b1236621c1c3831e22121477a43839b123bf2012c025003a042456840138026089a1bcc76307a63d9a19fc33f010d0dde0bc8ccc86d755dc15a412d82aa04b40714369999e381a165cc4706c5004600882ca8133004404c411d802204721b3c01108fd0d5e008908c869f004451e434780224b621a1c011232909660088258868300448d7433f80223042195c01116190c7600884e881ff004407f431980224d8a189c0111c710c3e0088e3e861b004454d430b802226b2184c0111485099600882648607004491542f78022423a179c011178d0ba600888da85cf004446c42e38022294a16ec011150d0b3e0088a80858f004450242bf80222c7a15ec01116b10abe0088adc8553004456442a18022277a148c011176d0a1e0088acc84ef00445da426f80222e82133c0111511096e0088bbe84a30044534423180222a3a117c011179508ae0088a8a845300445e7422780222eba112c01116b508760088b20842f00444db420780222d0a0ffc011068507ee00889c883ef004452341ed802228720f2c0111451077e0088a3e83af004457641cb80222c6a0e1c01114b9070600889f2837f00444d541b98022) (ReplayFast.packedGroup 6 0x5be0b791b682e30f2c0c5416f82de05ac29888330346414c088416f849638520b5d3ff079e098c0b5816f010e092c383817129562b9417e86071b4214cc6d3824482e30f3c131816b02de4a84043824b02e2242c8d3811120a62b94299417184c605ac043824b09da426c2a1416fa5123c7c3538a650c2505ae131824b09d613b49508f8d08ee0fec9478087264e01441a0816b1aa2330c0bc8dcc82d705ac6ca8173197105ae0b5816f1a1904060b88100853f047402b426384c609fe0a4827582a20172131c087049637ea12dc11b0d6d095624c81fe84970f3ca3f84c4844b08940ff8f9e844b32fc6a58168841b07fc76f41758c0e030c0be40a989f2021a004c009015205d410641ef844a0d5c0f742318dca0fb2106cba31b8503fe8be821301fd080ea2e8cc082fb426c23a40b785a6015424b85b7068a02dc38383cb06be348c1f583f3263e05f415a80611c9e265c1a3817b061d05f6370908282f704ec1018f2f0f6a217c234805718ae2d920b8c17d02f6356a080d0171bfd03fe0e9953b223502d620c95950a79027e6798e91073a05c46dd81d31be90246106833b01fe027c1e680270122425400c409181fe009c1468254804f04641258027067608340488231034204049338345023a02d44fe885f1e5655245a04101823202440d0802704620cec08040918122092c366831d01fe009c19d820d0e160a341e88443269a2b941a8825b0a421cb4439819b02861e943f48b390de606d42db827504c61262048c24b0d9a03fc08c833b053e0c7413f88650fd2219c3ec8443269a024457286f30b6e126421f91c30569092e16f826e82032b9417e811d1d0903fe19d836b034a51240d0821d02320dac35f8ae504962b9410e80ff06d6040412dc119056904062e685c50d9a1afc29f821b0a423fec439879b0f4a1fa437a819b05320d648af82c105ea387c25c81010ff241643c48e93056d092e1258c0506b20b7210ec3a704dd03fe013811905560e9c10e825b088e03fc1b6d33b1e150aae013832d010e009c08c826505550dae0a182df86760e6214fc0270659092e32585210be508c61b581a0845310dc0ce846d1805002e1b182d9001507e61ec8da682fb05ec0be8cb083ef35c46d8816b19cd033e28480cf126105de2738406821b086c02d8283074e000c1e381f706b60a7c8be81410292054411481f908c222e42e4817725be4bf4086824b128508a61e382df21b60b840e3825d08ba22e40bb85630a7107de0fb832515ca086c141805b074e0d441a6823101ba415c43541f784360a0c00183c70fbe016c1d3832515ca3a441b6826122161ef43dd87b919e636ec3d287471e5605cc0b580dd2ade07dc1188e1f0451002ea83800a85e7198417941f583ea002a165c2cb0015027e04f800a87070e0c005403b8076002a05cc0b9001500e601c800a8127024c0054499941e002a05bc0b700150b26164800a826b04d4005415f82be002a177c66105dd006600c800a83e707cc00541bb8376002a169c2d3001502c6058800a892f546c0054493a8a2002a248d5450015092e330824a81b30364005448fa8a6002a131c2630015019e033800a88e311c400544899caa002a243d1fd001512162d1800a890747ec005400f801e002a240d28b001511fe9a4800a88fb3fe400542d785ae002a23dd157001511d67f4800a88e740bc005432b8cc20caa236d4ed00150c06180800a85270a4c005446b95ce002a233d3c700151196330956a88c719847cb44618cc24f4a22ec66127bd116e490800a88b353f40054457988e002a22ac8230015113e849800a847f08fc005444d8b16002a225c6611f111126958800a888745540054439ab2e002a21bd539001510c6a4e800a885f55d4005442b9876002a214cc0100151096a93800a86ab0d540054423aa6e002a210d2a30015106e61c800a882b54240054413a9ee002a0d1c1a30015103ea26800a881b4fe4005440b9fbe002a203cbd30015100e948800a815702ac00543fd8ce6002a1f8d1bb00150fbe818800a87db3fdc00543e98ba2002a1f3c5d700150f762ea800a87b719dc00543d98cea002a1ebc66f00150f4632c800a879f195c00543cd8c72002a1e5c63700150f26319800a878f19842ef428d851a002a1e2c45500150f0e22d800a851f0a3c00543bd88b2002a1dcc68300150ede340800a876b19fc00543978cfa002a0cec6850015004e009819d1ad10a967db8ef281bb315c06e40fb854a03ea00dc62109ea142400d43778d86510a182c11d083901e61a4807881b713d406d4211823a13ea0e4c21103910b5608e844a82f705ec1bb419789e6065a01dc0730075097e328825e811f139c04740258dd6009212ac35f04a9016630b805885a7195ca4e4297823a413a136d06d224509663f0836284970f6c14b41c9803e53020c4c13b06924daa005c00b17360e9c0058b9b060a0b4c0c48ab70692107404381c92a422d8c899826d172d07261da800b85a614842688189023a1ffc55b838d03920b5412c80870016092c19c8b9685ab0624169811d05aa2cb21c6c3ff09ee02d2169c38d05a62d8c0c48a1122f21e84ad142d3856a0e340c482bb03fa021c1698a11076e0a52169c189057607f4043811d17360b4c5cb438d83120e5c15a8a7514220474a568b9b06a200dc0438515071a)) (q (ReplayFast.packedGroup 6 0x21c05980c9097a033c3dd807f0569033e08e834506de13fc064c345023a02441ae830315ca520406e40b3810e02cc06480d3019e140480184bc81a70f3c383809108560efc528832d0dca3c7c00a8534819f03245098035010e02cc1e783031e8a217c7ee80cf07962ae4109845705120fac1918093026e122c54240cf819200d404383030c5e04740598dcf10c2296c1e7947c819300d404380b3079e032478f8501019e02448be8303026e315c049885f1fba04f426e82b4819f02cc1e780c91e3e14d428081c90dca00d40438707077e0cb400a830318ae18bc433886510d6417c3f4874b019e274455980d322b1033e1e5811d081e2ad436780cf087e03642db83b704fa10f41ba40d9aa862742067d1a10569005614682090912036410780151f5212642c280ed0546042407740c9874e293201ac0870166048401a80e1019207ec0f2917d026e033c27980de81c308ac148917d012604dc15f8dcf01bf14440cb40c9856a02440cd813f0192033e049832c81930ccc17c86bf09e611043188f5701c22054409881b0d361f643cd874b05661044111837481670e9c059883305c502ce1d38833016502de21f9117245102ce52f8271149902c626d852d02a2157a04dc26506d900b628d813b08d21b4414e802d02060d4c7e387a30fd60b0a04cd3c3056a021c182813b1066066c301814280f301e404c93c316fd02661d38ab903420ad427a813b019e0cbc509407980f22dfc29a85c680f30e9c03c8acb00aa0d145b281a1142622a43d1883322f22a1203cc07916ca01541a281a1023a410442f8e35142501e61d38ab88057245c38a400f874e003c0c0802b02b6053403c809901721c1c21482b5065a01846df83be81330d5424080b680f3003c01581590306060403c408f88123a0203cc35501720f3c15a8039065a014c02b812102fe0146419819a80730f14238841a805720cc00781810056155c02a803904c214041aa918f00a21f6c02a848704c21f7c03c8325231a121c5818355016e01541a280b9065a0ad419a83bf080205ea046c23b065901e6572806103ed0146007802b0aae01542438355231e15540c080390fbe09840a7815115ca01847428c871a5a35c40798e810ece339a015c039001e06041aa805501720f3c118802b0fbe100c2248261051e0c04055855b094e0f84028815115ca018404c8e4f1d0d01460c0805504c2463c3ef805100f205741968187051501e60308ae5020900e601c800f079e10c41aa80b900f2067421f855721fe0bdc02b82b5028e023412f8034811b04ec1df830c80f30f3c218800f0306060402285b7017200e41aa809a807320cc007818103060f3c2188039011a155c0ce8079008b0f9c1ee804480f30f3c218808d06aa463c28082c900f2366c578407986aa02e41df82c9231e01e46cd805680f301e415a408d86aa02e487f8231231e0e0c5788b23053e015c5ae83bf0c5a147c0c4403986aa48f4990819c801f003c0468163079e00e40478d2703fd00e60b5800f011a058c0b091cd00aa1ccc1aa80b9079e1c1c2db8039086202c4123846721420ef470891b702260b642da8e2501370ad404d83468163003c04681ff02c5020e2b18017236d00e60b08d2707b60324624808304ae04cc01c408d801e0d5409191b7011a01541aa870704c207e42b1812f02dd02360078055079e02348e6826102ca023e23681fe811b0d5409191b7001f05ac05c800f02a602c42b18707085e486c04781550ae602341fe80b313e1003e0b580b9243602c4007842f011e0f3c3838225045211b40ff8168801f05ac38380b90162158c217921b011e003c04680df080e029206fc16b0e0e02e40588563085e486c047800f011a052c06f81692436023c20381fe816302e402a816b0e660f3c3838553016203ac0d18ee90315068e90d91cf07e2303a0c5c0b109220cb2075c16b016202e490d8553079e100c1cb83c924f60f3c20180f6816353e40b580b902ae2d24075805502ae154c1aa92ef0e6602c46468c0d15ca379c2438060816302e40ab8355079e10c4058838f266505ae1aa80b90462157c897816b0316037caa589b2831708c42af816b06aa44bc02a890b025e09840b7c46b099505ae1aa82310abe44bc20980550e0e05ac485826102fa101ca07416b84620d542af912f1b56158205cc3cf0e0e05ac02a925b06aa14b405c869f0d5205bc2af928d2576075426d912f216a2b949ea416f879e05ac92d86a90d3e02e41aa918f09b60544a17852d00aa1c1c57283671f3635c47438179059a339a0b5c18b06ce05bc1d5816b02de14c412583cf03b64da40d1947d0745068e125816b02de076c0d1853109ca062c1e78707035a45bc26482db20a607fc04a811a835b05ac0b7824b03b64da404385310316068c0ab8155026e38841a191690bb6245c136829b0661068e02e818b829205be1d3816e82e30d0c8d983af221905be0b8816b0a621404043816f027a04744fe88690e92153495e854a82df062c125816b0a620ec419e8ea9010e1c1c2778175034205bc17c8567058e0d940e0418b82d614c4280824b079e1c1c2718833080e06b41e490470316159c0d183b100ae3b9c7898f09186a10140e141a3810e068c09e8f128347021c8d9910d04e616220c5c16b0496021c2988e21068238920b8c3cf02e1) (ReplayFast.packedGroup 6 0xe0418c85b701e2515c90e401b84de015c01493c506c6006c19f8eda8037006c02b8029278a188402d83ff222e4eac1ef8e1700ca018c5188ad507023d74874401b8036021a014c029010e019602b85231c2e56b4434874910ce1fec02d832d014619143108051000e006c88b93ab087e0f7c0318381013a0ecc7a7910304a605540a8850120da335c69288e118f2384c2a7811f012e4d04105875e8037015c29182b5083a006c55540638146191488b93ab012a10fc1c8860f0c8e0b5413e824d035203f403192cc8053188402b805b0a46001c054871710d21d2403d82b5010e019422388610aa214047c2810f08de0ab47d280e92986046c1fc93bd005101ee310871710be203c1d48ad480af024410e8055823a0c3c028c10d000d013610492b91f5100b62a98226800309bc026933b009a00b402a805100020ec4784402d805a0ad2026c02d009a0ad2016c055065a0efc00c8057005a068202ac32d00aa013404c83be80ab42c42988055013501e699d80551dad01de08e8143066604fa036c061269a0bf45728df5000701849a682fd15ca01b49a5910703c245d4153911b00ee09844ba8159017e09a42b78e3b1af234cc72b8221000501de0309107054e107a036c0c100c24d3457282fd12ea0c2c98581851d5201c4756854717d23a9a02fc00f079602d202ec56125e2158a02ac1cb06550146028948f010e015405c8001087e014402e8e1502ba10b431e91ff070101761d3805c80ab10fc02883a7222e3d3c02a81510775015621f80b900020762028c0b90b06021a025c17700b5010e1e8828d04b20fba009c043023a001428080130a564f3c1a8872d10e21d1c196862d122e1c4a023c86d061d010e0d08013000a140429593cf06a21cb443c874b02863cec01dc3250075004e021844900b60524024800f008e010c002852b00a213bc01186a308ee012c05f816101e2048c09680e300e201a488080af089a007ca4f94e9142e29140099011053229ea025c05b0292008c8db805b02920144277804b000a14ac1ad8d8a80a3016c0a48043000a14ac38483fb08b211f40ba8d590aae0b448db4047861e085a021c5b7000a14ac2968b69173e1b44196826f031a285a017c5b7065a2ccc137911110721d1c70b83368047008c0a48275004700142ab8023008e00ba01dc07506cd008e0028557004600be021815d01ed008e002802f07c614ac87380230aaa155c38484d10a7e00ec021c07500b900ee1e0807300da056c0ae803b146e086c31f8237258a030c0218d451e1637446538d131d5a392463a80f48087010c651904d0dde2cba021cbbb00a2304c02180d10ebd01466e28cc70216372a021cbbb00f6304c3af875b0ede1d949b28caf1a7e350421980ac80774e6c99f8f1b1762000c42480d700f63fac1528809023e010c2048fc90ea9008e0028557004600ec03a8091030606040ae80f7005e011c1f1819d26de11c2023d10127d213ba01dc03b000a155c0c1818107a211c201dc023000a155c01780f702ba121c1dd402f86fe411c27740238292016c0028557090d0016002804701fa007c9938181005e008c2ad402f807600bc0028047255e04d413a84ec807700140238493029e4a82017c005008e03f400f9327030205242768135004700ec0554005809a011c07e801f264e008c002942b0232052403a928f0fde07bc086830e800b011c02680fd003e4c9c028802f008e001407e801f264e008c0c0803d22364a3c7c5810f05c213040e282fe80a3011c07e801f264e008c0c081830ab6014401e928f1f1649c4225928480a3011c02680fd003e4c9c017c363284607341b3805b000e08dc0a8802e809b003ca1793c3000202c402e403d807a34e467d81791b0d011e023819f275a3f3407e85610abe130c08d804d02be069c11f404d808e157c7e680fd03fa067c938811b08de073c2b083e52136119445c82d90759011e07e801f008e014402680af00da0314265855c809b011c07e890b02020524026942300a9013602380fd032221dc485814919a6040402893ad06ce015466581ff02ae4ef4026823718d60eb4172839b02560da202ac36303d2003a028c0fd003e01a405789b2808f03f401193e30abd00be1d684ec804b148429382dd03fa0b3a00cc051002a003c3108399003201e414b883310d61d2c08e8055068a2b941b74019801e54bc058819f0001005604380350166017c00a80190286010417c81a080330f3c1a48707040e0b740f2829106c20c9c46382f9037e0dbc1e6828d08aa105424487bf076e09dc0da88290b6e19442d0401580be0f3c059803506920c1c383811d060a0284372836127fe140429a807705d6009400a801905f222a46e78b41217a2c1200cc9f90b12279a00ad3ff0a6a0f3c1b081c90dca047438383cb002a011c00c830303fe08546fb9327244a4d0c6de81ab020e39b4120802e80ef0724182811d069201dc1b789f90f76162470e89e7002a0c0a050c30515ca01dc4e1405f816600d4183807900be20cc17e8ae51bea47dc75384450626298405080da80bf20cc1338a6300be2a0a059c035010e02e41838367000e497c02d85c70a0214c40598bdd02e102ce71091f7182a3c2488b8ea9016e0be44874035806a02e41d380870b8e07c429891691c4247dc78484451066292a01ac035023a))) (q (q (ReplayFast.packedGroup 6 0x3cac1a893cb2a9227e2043c143010e024409f81a1002200bc19982f92aa1021e0908143005e182c193802f0ffe0a42042c28106e101fe00086bb023a0e7c19c91b110ca14a43f4840d14c101ee3ff8ab880931b3c02440798d761a1c79a407390be3cac9e5406b8a7e002a01ac001084900a601e8420801b00d40068028801f003c1654011801e0042032c00f06210036007800c80c7003c8854057801e4f1202ac00f117d014600788bc8097003c4e54049801e2eaa021c00f16ad01060078362807b003c29e4035801e2d12017c00f04dd00b60078ba88053003c5a84027801e2e7a012c00f142d00660078b68802f003c5ca400b801e0064005853b0e1200040438017004a211c0138091005205d48db84951c2a008c8298417021203e2014c00f004a4d3c00c4027804a005c00c87090002016c0138175080d009e0078001008646da012c00b00321c2400081490095005e00c827f001e006400088470ace005c0ae934f03620fe49fb847c802f001c024836680170064005827f1f1a003c005801904fe449c4238087024e00a2005c00f0032000400b89b300160524016400b801e005c4d98019010e211c00590530252150a005c00f0032021c00580cd108e005c4d988b90002009427886070c1a009c2a1845f00e620646fa8ae506b600b6021805a804f4df4a9583968017005c4d98001001604a423584ce8017003c00c8847002e26cc45c8001010e150c829802509e207cc30c806b001620646fa844f15c9009638486a30d5211bc66a4017801e00643848001010e009c130817d004a211c18d84f10d461aa42378127002e00a60b88f14804b00940434027810e032c012d0b526d23c7200cc025001e14e40008029003200f40f18e6d05ad006600785391b1e00a40168ca91a2a4d0c6298001004e0ffc1e593410ebe1dbc017860d006a1fbc6ce801902a2053404980071a8e44848228eb0806b00040f18e6d077100be00083cb18a6115c033801903c61fba014c00f1b1e14e4629800123ea4d2c993808907a2002404580270796186a013c00f1b1e14e46298001065a159c7868029004e09840be8066804f009c016c241029e04943f74029801e159c1968d8f0a7200041e483cd00520904063808500e24dea014cf0d065a009e65484091e3100960078d8f0a72389a00cc00107a20f2c0438395003205444d98da720e9006600080070816018200ad1711f3a4172007c001001e006415d80148033006401280010172024409082b503360684178804101790096000800f002a0e9c00c812103421eac09f40198002003c0438025004e00641838001017208e40078b2f023a075c435874b2a4600d200cc029165e00a454e93af003100a60128027804e144c08e807f0f76548c00c4027800202e415a4025800202e411c8019052a284a011cae505fa37d200dc70b02c60c5412d40018036024401180250002009c08e85150a0200141a8869d16fd009e0008351004a047448b88a48047009408e800106a2009c4528521023a009c1a888a5023a0d4434e8022804f1b0c15a87ff13a10096000802700a200a4393836306ce00bc196801b222e4eac1ef802d07ea028c01283f70262118c17982fb1169009601288730f4a0d4401b800528aa01548738553044e07b2016c3f5004a21c47a083510e4e07ec17180d5026e48bc2768385108e515401682ce805f00a41b3802700021c9c1b1802510f21d2c4388f4110e61e9443a87fb0fba0d441ff8623005e0d5c02b81fb05ce0ba4167825105c606dc0de8797294e035414283a5040a04e41d0405780aa07b416382a1037a10ec162827d014d01568bc90fb055100be0288029004e00043938363006e00ba028c2b50002192c9e488711e8200a409094270285009e0008027064a01442db81a10b7e01548f481de80ab0d442d6827910f101461a881a10b5a21cc3f490df0285009e00080070e4e006c0138366808f284c19382ae805f00041a880788053024400d402586a24a5cab781e7004a099a00dc055027e0144192828300aa006c00083510c9600a439788790e964d341848372805301441998055000214a416340238a522d0200dc0010c96006c0238028803704840118625003600041a8864b023a1a740ee8b7f006e34046be90ee8037000400d802f06a20a1c08e869d159500be000801b004618943258521005204747828ab880530004090801b80360d4432582830e560ca43dc837080470c3c0d9401b861e04fa000c01b00320d3402b800123da006415d80bc8003006c00c80230576015c00080bd0032039419382ed0cbe517c30180410f7a04dc3d29179005206e4a9e81be80532f8c15a40238036015c0908019077e0cb44e8811d069a1b0c8f582ed06ee2194435830f0f361d2c10494468037015c55e8a17069209bc31080570a461b0c8f5829b1152439442f8825026e04ec7ad82b511a2421c18782010bee015c291801b04de00a401b802300c600bc03d91cd174e0d8c9dd8b69166601945c6407b8036008c0b08f9905de1ac469a80e280cb55b45ca402f8036008c13780570c7e00bc0b0824d1f321ac2017c023239a0194017921c80cb1a8c27781a50c1a46dc5d3823d04b1018e8f588650f361b0c0cc82b901e2090c0b14029800a47ac432879b0d86445c9d58f4f087e114c2ab86a3178a) (ReplayFast.packedGroup 6 0x47a400d80172a7d006e00189cf131227fa00bc0030a3a194c9c889d4802b000c29089f8801b000c05e800302860004001800b001a004c196809114260454187839f10ca21ac3f4874b0112000c0358917023a284c572805100aa012c15a86d320ee452c21383d5069a02144e08210801b002c006803480230ce4187400f8006050a006c00f0002002c0c0800d085d003e0058001000616dc0488181001a284c5728013001e15740438501023a245c049839f27f6012a007c00b00020cb4048870b03022b9417e83d707b208b40458d2913e222d40c78317071100360058003096a130c05e802515ca284c04893cf063a1bd4427884d0e8e3cac1cf81fb03da214c1634009801600041e283cb00cd000e0008003001a1122001c00300b60d6c109917d001205140058001001a0f44201801300064f740e3800f26d209740ce400f8016000400188b90b9200f402e810701550026aee934c8007002c0008003001e02440088ae505fa00341e8801d002a006c7478e8d00120ffc204801719110076000800f04260f44048800300222b9417e800d064a0c7c86092a7043201b40a086ab01f611cc13d81f51ab20654196823b06fa11fa00dc0010016003c1e880030122004457282fd001a100c00a832d002e006c00e8def02a203fc6da816d1ae900762048ea6803731cc0a880ff1ee205b46364017817e055c0ae8b4a802b0004109831f254e08647428e81028207d41968409190e02fc6ac8472801f0004001801115ca0bf4006849900ad000e0008011001a126403b80010022003400182610339000e000800b001a0bf45728011001e0f4400a8017062e1c2c001815d080600c4196400380d6000c0088ae505fa00346d49147182e058400d84790946013c6d08d2125c237b200dc00b00020444089805f28e50056020910703ee0a9c88d8de6801f00041e880631d02003c0a78de6801f002c0008e85190e1024004c4030659000e000801115ca0bf40068009002a000c130847b00c601040078091065a02fc0368c87011e3a12001c01500122b9417e801b00063e6463b400395ca0bf40ad8041228e041404880028037002c00080150012004457282fd001a006c0c183d104c2473421b83b7011a0f2405780210735006e9b08014802f0004008800d04a90056004801115ca0bf40068015001600140208213002e33bc676837b1981005e03580010492005c88d80e70642057400d81731d4a3aac7578c910d260f4c5f2903d2621006e03580011b6a31c46d98db9017610241bc9344802f08d40b98202802b01ac000800900222b9417e800d00c601040488017029e05340e98c8b0326006c00a8ea51d5e324434983d317ca40f49a2401b80d60004632800d19d633c462e8cb5195a0f4c05d8409022e0ac42288cd90fca07ac0198cdc802b074c0bc8d73086a005200bc00b28b2157200ac14f03a6322c63691d326890026000800d0022067400a90b7002a4734806801d0012451c88d8160802b2b9417e809e8023005417e8ae50046002c2ab934b03a6322c000800b0aae00141e2832d1d62014c00840158002002c00b8015078a0cb41e18ae505fa01041e8801b04c2473405781bb0042120c0b3401b80160004048870b078a36a41249147093a05846948417079213bc00d84a50079005e0058001002a0f141de8ae505fa00340c082ff00820f440488301076a0f2400b801f014a51dc037401f803a446c8c64017801a4c9c135801f00f900560058ae505fa00542ab809f264e002400e911a802b002c00083c507860bf400b914702c6058402c8027041a105c3858014804f0bf469388b4802f2b94127401587fa22d2006c00d004e002c0068029006e005436c86d5002e0a44115822f03a20abc02387fe802f000400a86d5001a00a42db801701220d441878f4510ce217c82f8f2b22b200b4ab88b5307d22d32016c00b006e55ea00bc00b001a00a401b801715962d041a585290465005e08e800d00f50056005800d005200dc00a80171572047401f40178d8602441a8830f1e8a526c42f86531e564f2c5a040158342003601485b7001a00bc86f884d1e560d44005802f006e00448bd400d8016000417c85b7023a003436690df00f2213c426832d0e8e3cac1e2839f052e43f405185e90c1a3ecc146834508b60132006c00b000200a401b82b5002a005c01683e90a3e0032016c6cf0a3e010a00bc00b0002005428085b7031a550c196884f078a1d1c1cf813521f900560058029006e0ad40328001001616dc0148037056a005419683e9002d005608e84f7031a1a5400a4017801600041e28017109e1d1c211839e802f550c36780168053002c00080290b6e011400980050076123c21c850116ca0e1c030802f073e3de4432802d0fd20fa486f80492a8501160c3800b005201140c0803d26020e2c5b24045807a389a014c001001611e40148013007a061c713800b000211e40148013030e00f4196818103064c040228eb124120be47808083069e0af2041c6c3213a0ad2014c479012a016c01480758002002c38583c50796513c03a8149222a47340ae86a30d52020a014c0010052002a04ac00b00020f1423c90fd222e00f409a4061812a43e202bc06100ae07fc73e4095a336437a049c6bb0d4217cc42785e92505022e57281ae81131b3404380dd10be)) (q (ReplayFast.packedGroup 3 0xad400181430016000c0008005001a0cb41e28a13004a281c0448519061e024405189d1085a4ea450683930526116a006c11d071a109c00c4005800600140a1400980ea016a002c0010016006c00680050aa61c2408e818100d2004c00383cb29ea124c1fa80af02ae00245d3400d800600940018a13001a0224187400d80160004006832d078a0f2c03880a301020a3422d400d8006006c50986cd122e047425a800d0c5a3cd4029885f24223cac2db80168037000400580030302284c007811d085e0cb40098f3510be3cac00d86cd003a52fc4fc401d8d9a04740398f348037000c012401780061b34044830f0122) (q (ReplayFast.packedGroup 2 0x447400a4005800600040058005078a0f2c0078a13004a02f41a88091061e00441e8852100fd0016000800b078a003c08e800d000a001c00b80190306057490280388033002c00083c50826158c24a86b107a210c200bc00b00020f2c1e294f502a2055c2098563090a10b4302848d07e611f48e7821e801b) (ReplayFast.packedGroup 1 0x800b0006004c1e29117006e0022001c003001e0014196862d00a60474509802b10be3cac01283510f5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28610 : (runProg 6 (evenMask 217) (s28610,get4 s28610 0) p28610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h42 h64 h78 h87 h90 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28610 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z5369 u90 90) u103 103),Z1023,Z1023⟩,⟨Z1926,Z6286,Z1926,Z1926⟩,⟨(R u117 Z2737 117),(R (R (R Z7460 u16 16) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4125 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1196 32),Z5479,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2198,(R (R Z6817 u64 64) u128 128),Z2198,Z2198⟩,⟨Z2908,Z7691,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z505 15),(R Z4538 u103 103),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R Z1444 u90 90) u124 124),(R (R Z5671 u42 42) u106 106),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2401,Z7016,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7831 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z797 78),(R Z5112 u124 124),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1694 65),(R (R Z5772 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,Z7254,Z2598,Z2598⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,(R Z5391 u90 90),Z1087,Z1087⟩,⟨Z1969,(R (R Z6492 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u53 Z2755 53),(R (R (R Z7482 u16 16) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4254 u90 90),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1276 121),(R Z5535 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,Z6871,Z2232,Z2232⟩,⟨(R u121 Z2932 121),Z7718,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4574 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,Z5707,Z1498,Z1498⟩,⟨(R u15 Z2417 15),(R Z7071 u16 16),(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z887,(R (R Z5155 u42 42) u106 106),Z887,Z887⟩,⟨Z1770,(R (R Z5788 u42 42) u106 106),Z1770,Z1770⟩,⟨Z2635,(R Z7296 u16 16),Z2635,Z2635⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3832,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,(R (R Z5412 u90 90) u124 124),Z1118,Z1118⟩,⟨Z2032,(R (R Z6652 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u117 Z2787 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4316,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1363,Z5552,Z1363,Z1363⟩,⟨Z2273,Z6921,Z2273,Z2273⟩,⟨(R u57 Z2951 57),Z7754,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4616,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1546 78),(R (R Z5729 u103 103) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2455,(R (R Z7162 u64 64) u128 128),Z2455,Z2455⟩,Z3317⟩,⟨⟨(R Z943 u23 23),(R Z5318 u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨Z2672,(R (R Z7361 u64 64) u128 128),Z2672,Z2672⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1163 87),(R Z5456 u103 103),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2079 u103 103),(R Z6733 u16 16),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2859,(R (R Z7626 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4382 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R (R (R Z5653 u42 42) u103 103) u106 106),Z1389,Z1389⟩,⟨Z2321,Z6965,Z2321,Z2321⟩,⟨(R u121 Z3036 121),(R (R Z7802 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4724 u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u87 Z1597 87),(R (R Z5755 u42 42) u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7197 u16 16),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3376⟩,⟨⟨(R u4 Z984 4),(R Z5339 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z6106,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,(R (R (R Z7422 u16 16) u64 64) u128 128),Z2715,Z2715⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1939,(R Z6330 u16 16),Z1939,Z1939⟩,⟨(R u117 Z2741 117),(R Z7466 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4134,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1209 87),Z5492,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2212,Z6830,Z2212,Z2212⟩,⟨(R u57 Z2914 57),Z7695,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z535,(R Z4552 u103 103),Z535,Z535⟩,⟨Z1450,Z5686,Z1450,Z1450⟩,⟨(R u15 Z2405 15),Z7025,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7836 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z819 1),Z5136,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1718,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1718,Z1718⟩,⟨Z2606,(R Z7274 u110 110),Z2606,Z2606⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,(R Z5395 u90 90),Z1098,Z1098⟩,⟨(R Z1974 u110 110),(R (R Z6530 u64 64) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2759 53),(R (R (R Z7488 u16 16) u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4272 u90 90) u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1293,(R Z5540 u103 103),Z1293,Z1293⟩,⟨Z2236,(R (R Z6882 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u121 Z2937 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1502 32),(R (R (R Z5711 u42 42) u103 103) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u15 Z2421 15),Z7093,(R u15 Z2421 15),(R u15 Z2421 15)⟩,(R Z3232 u64 64)⟩,⟨⟨Z897,Z5163,Z897,Z897⟩,⟨Z1782,Z5806,Z1782,Z1782⟩,⟨Z2649,(R (R Z7303 u16 16) u110 110),Z2649,Z2649⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3841,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1123,Z5419,Z1123,Z1123⟩,⟨Z2046,(R (R Z6670 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u53 Z2807 53),(R (R (R Z7563 u64 64) u110 110) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4332 u42 42) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1370,Z5557,Z1370,Z1370⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6935 u16 16),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z7765 u64 64) u110 110) u128 128),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4640 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5736 u103 103),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R Z2475 u64 64),(R (R Z7172 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3337⟩,⟨⟨(R u87 Z950 87),(R Z5325 u90 90),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1828 4),Z5864,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,Z7386,Z2679,Z2679⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3878,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1169 87),(R Z5462 u103 103),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u57 Z2095 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2883 u64 64),Z7643,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4412 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R Z5658 u103 103),Z1393,Z1393⟩,⟨(R Z2342 u110 110),Z6985,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 Z3040 121),(R (R (R Z7814 u64 64) u110 110) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5076 u90 90),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1611 32),(R (R Z5760 u42 42) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7204,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3385⟩,⟨⟨(R u4 Z990 4),(R Z5356 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z6142,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),(R Z7435 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z5378 u42 42) u90 90) u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1948,Z6358,Z1948,Z1948⟩,⟨(R u117 Z2747 117),(R Z7472 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z228,(R (R Z4152 u42 42) u106 106),Z228,Z228⟩,⟨(R u87 Z1218 87),(R Z5521 u103 103),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2220,Z6836,Z2220,Z2220⟩,⟨(R u57 Z2919 57),(R (R Z7704 u64 64) u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4560 u42 42) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1472,Z5693,Z1472,Z1472⟩,⟨Z2409,(R Z7031 u110 110),Z2409,Z2409⟩,⟨(R Z3179 u64 64),(R Z7843 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5145 u103 103) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1744,Z1744⟩,⟨Z2610,(R (R Z7282 u64 64) u128 128),Z2610,Z2610⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,(R Z5402 u90 90),Z1105,Z1105⟩,⟨Z1982,(R (R Z6566 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u53 Z2763 53),Z7512,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,(R Z4284 u90 90),Z334,Z334⟩,⟨Z1305,(R (R Z5544 u42 42) u106 106),Z1305,Z1305⟩,⟨Z2240,(R Z6902 u16 16),Z2240,Z2240⟩,⟨(R u121 Z2942 121),(R (R Z7731 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4586 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1509,(R (R (R Z5715 u42 42) u103 103) u106 106),Z1509,Z1509⟩,⟨Z2439,Z7126,Z2439,Z2439⟩,Z3237⟩,⟨⟨(R Z915 u90 90),Z5183,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1790,Z5822,Z1790,Z1790⟩,⟨Z2661,Z7343,Z2661,Z2661⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3860,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1127,(R Z5428 u124 124),Z1127,Z1127⟩,⟨Z2056,Z6702,Z2056,Z2056⟩,⟨(R u53 Z2818 53),Z7576,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4346,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1376,Z5568,Z1376,Z1376⟩,⟨Z2295,(R Z6940 u16 16),Z2295,Z2295⟩,⟨(R u57 Z3002 57),(R (R Z7775 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4674,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5742 u103 103),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R Z2480 u16 16) u64 64),Z7183,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3352⟩,⟨⟨(R u87 Z961 87),(R (R (R Z5330 u42 42) u90 90) u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1836 4),Z6022,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2693,(R (R (R Z7394 u64 64) u110 110) u128 128),Z2693,Z2693⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3882,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1176 87),(R (R Z5467 u42 42) u106 106),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u121 Z2123 121),Z6768,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,(R (R Z7672 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z440,Z4484,Z440,Z440⟩,⟨(R u32 Z1401 32),(R (R Z5663 u42 42) u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2347,Z6990,Z2347,Z2347⟩,⟨(R Z3073 u64 64),Z7821,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z5081 u90 90),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5764 u42 42) u106 106),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7238,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3417⟩,⟨⟨(R u68 Z1006 68),(R (R Z5360 u90 90) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R Z6174 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),(R Z7441 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R Z5386 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,Z6426,Z1957,Z1957⟩,⟨(R u117 Z2751 117),(R Z7476 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4178 u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5529 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R (R Z6855 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u57 Z2927 57),Z7712,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4568 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,(R Z5699 u124 124),Z1476,Z1476⟩,⟨Z2413,(R Z7038 u16 16),Z2413,Z2413⟩,⟨Z3183,(R (R (R Z7850 u64 64) u110 110) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z864,(R (R Z5151 u42 42) u106 106),Z864,Z864⟩,⟨(R Z1762 u106 106),(R (R Z5784 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2620,(R Z7287 u110 110),Z2620,Z2620⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,(R Z5406 u90 90),Z1114,Z1114⟩,⟨Z1998,Z6630,Z1998,Z1998⟩,⟨(R u117 Z2783 117),Z7520,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4304 u90 90) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,(R (R (R Z5548 u42 42) u106 106) u124 124),Z1313,Z1313⟩,⟨(R Z2264 u42 42),Z6912,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z2946,(R (R Z7747 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z611 15),Z4596,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1518,(R Z5721 u103 103),Z1518,Z1518⟩,⟨(R (R Z2451 u79 79) u103 103),Z7135,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,(R Z3259 u128 128)⟩,⟨⟨Z932,(R Z5313 u90 90),Z932,Z932⟩,⟨(R Z1814 u103 103),Z5837,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2667,Z7351,Z2667,Z2667⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3864,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1158 87),(R (R Z5444 u42 42) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2073,(R Z6716 u16 16),Z2073,Z2073⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7596 u64 64) u128 128),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4361,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1384,Z5575,Z1384,Z1384⟩,⟨Z2316,Z6948,Z2316,Z2316⟩,⟨(R u57 Z3012 57),(R (R Z7790 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4694,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u15 Z1572 15),(R (R Z5750 u103 103) u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2498,(R Z7192 u16 16),Z2498,Z2498⟩,Z3359⟩,⟨⟨(R u4 Z976 4),(R Z5334 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z6078,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,(R Z7406 u16 16),Z2704,Z2704⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3886,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1180 87),(R (R Z5471 u42 42) u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2189,(R (R (R Z6792 u16 16) u64 64) u128 128),Z2189,Z2189⟩,⟨Z2901,(R (R Z7686 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4520 u103 103),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u32 Z1407 32),(R (R Z5667 u42 42) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2362,(R (R Z7000 u64 64) u128 128),Z2362,Z2362⟩,⟨(R Z3077 u64 64),Z7825,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z5093,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u1 Z1663 1),(R (R Z5768 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R (R Z7247 u64 64) u128 128),Z2576,Z2576⟩,Z3427⟩,⟨⟨(R u68 Z1013 68),(R (R Z5365 u90 90) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),Z6238,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),(R Z7448 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z5370 u90 90) u103 103) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1928,(R Z6310 u16 16),Z1928,Z1928⟩,⟨(R u117 Z2738 117),(R Z7461 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4127 u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1197 32),Z5481,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2206,Z6820,Z2206,Z2206⟩,⟨(R Z2909 u128 128),Z7692,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4540 u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5677 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2402,(R (R Z7021 u64 64) u128 128),Z2402,Z2402⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7832 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z799 78),Z5113,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1698 65),(R (R Z5773 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,Z7255,Z2600,Z2600⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5392 u90 90),Z1088,Z1088⟩,⟨(R Z1971 u110 110),Z6494,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2756 53),(R (R Z7483 u16 16) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4256 u90 90),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1277 121),(R Z5536 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,(R (R Z6873 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2933 121),(R Z7719 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4576 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,(R (R (R Z5708 u42 42) u103 103) u106 106),Z1499,Z1499⟩,⟨Z2418,(R Z7077 u16 16),Z2418,Z2418⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z888,(R (R Z5156 u42 42) u106 106),Z888,Z888⟩,⟨Z1771,Z5789,Z1771,Z1771⟩,⟨Z2639,(R Z7298 u16 16),Z2639,Z2639⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1119,(R (R Z5415 u90 90) u124 124),Z1119,Z1119⟩,⟨Z2033,Z6654,Z2033,Z2033⟩,⟨(R u117 Z2788 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4324,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,Z5553,Z1364,Z1364⟩,⟨Z2275,Z6927,Z2275,Z2275⟩,⟨(R u57 Z2953 57),(R (R Z7758 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4620,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5730 u103 103),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2456,(R (R Z7166 u64 64) u128 128),Z2456,Z2456⟩,Z3321⟩,⟨⟨(R u87 Z944 87),(R Z5319 u90 90),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u4 Z1822 4),Z5858,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,(R (R Z7369 u64 64) u128 128),Z2675,Z2675⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1164 87),(R Z5457 u103 103),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2080 u103 103),Z6734,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2878,(R (R Z7631 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4384 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R Z5655 u103 103),Z1390,Z1390⟩,⟨Z2332,(R (R Z6970 u64 64) u128 128),Z2332,Z2332⟩,⟨(R u121 Z3037 121),Z7805,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4728 u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5757 u42 42) u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7198 u16 16) u110 110),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3380⟩,⟨⟨(R u4 Z986 4),(R (R Z5352 u90 90) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z6114,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2716 u124 124),(R Z7423 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3749,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1941,(R (R Z6334 u16 16) u110 110),Z1941,Z1941⟩,⟨(R u117 Z2742 117),(R (R (R Z7467 u16 16) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4148 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1211 87),(R Z5506 u124 124),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2215,Z6831,Z2215,Z2215⟩,⟨(R u57 Z2916 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4554 u42 42) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1469,Z5687,Z1469,Z1469⟩,⟨Z2406,(R (R Z7026 u64 64) u128 128),Z2406,Z2406⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5138 u42 42) u103 103) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u42 42),(R (R Z5777 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2607,Z7275,Z2607,Z2607⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3791,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,(R Z5397 u90 90),Z1100,Z1100⟩,⟨(R Z1975 u110 110),(R (R Z6531 u64 64) u128 128),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2760 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z296 15),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1299,(R Z5541 u103 103),Z1299,Z1299⟩,⟨Z2237,(R (R Z6883 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u121 Z2938 121),(R Z7727 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4582 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1504 32),(R (R (R Z5712 u42 42) u103 103) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2428,(R (R Z7117 u64 64) u128 128),Z2428,Z2428⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z911 u90 90),Z5170,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1787,Z5810,Z1787,Z1787⟩,⟨Z2658,(R Z7304 u16 16),Z2658,Z2658⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1124,(R Z5420 u103 103),Z1124,Z1124⟩,⟨Z2052,Z6682,Z2052,Z2052⟩,⟨(R u53 Z2808 53),(R (R Z7565 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4336,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1373,(R Z5563 u124 124),Z1373,Z1373⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6936 u16 16),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z2999,Z7766,Z2999,Z2999⟩⟩,⟨⟨(R Z651 u79 79),Z4644,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1557 32),(R Z5737 u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7173 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3339⟩,⟨⟨Z952,(R Z5326 u90 90),Z952,Z952⟩,⟨(R u4 Z1831 4),(R Z5866 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,(R (R Z7387 u64 64) u128 128),Z2681,Z2681⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3879,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1172 87),(R (R Z5464 u42 42) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u57 Z2100 57),(R Z6749 u16 16),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2884 u64 64),(R (R Z7651 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4416,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,(R (R Z5660 u103 103) u124 124),Z1394,Z1394⟩,⟨(R Z2344 u110 110),Z6986,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z3041 121),(R (R Z7816 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5077 u90 90) u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1617 32),(R (R Z5761 u42 42) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7220,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3412⟩,⟨⟨(R u68 Z999 68),(R Z5357 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨(R u53 Z2722 53),(R Z7438 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R (R Z5379 u42 42) u90 90) u106 106) u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1949,Z6362,Z1949,Z1949⟩,⟨(R u117 Z2748 117),(R (R (R Z7473 u16 16) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4156,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1221,(R (R Z5522 u42 42) u106 106),Z1221,Z1221⟩,⟨Z2221,(R (R Z6838 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u57 Z2920 57),Z7706,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4562 u42 42) u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1473,Z5694,Z1473,Z1473⟩,⟨(R u15 Z2410 15),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3180 u64 64),(R (R (R Z7845 u64 64) u110 110) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5148 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,(R (R Z5781 u42 42) u106 106),Z1750,Z1750⟩,⟨Z2611,(R Z7283 u110 110),Z2611,Z2611⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3809,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,(R Z5403 u90 90),Z1108,Z1108⟩,⟨Z1984,(R (R Z6568 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u117 Z2780 117),Z7514,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4296 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,(R (R Z5545 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2241,Z6904,Z2241,Z2241⟩,⟨(R u121 Z2943 121),(R (R Z7732 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4587 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1511 32),(R (R (R Z5716 u42 42) u103 103) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2448 u103 103),(R (R Z7127 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3256⟩,⟨⟨(R Z916 u90 90),(R Z5184 u124 124),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1799,Z5823,Z1799,Z1799⟩,⟨Z2662,Z7347,Z2662,Z2662⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3861,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1128,Z5429,Z1128,Z1128⟩,⟨Z2067,(R (R Z6708 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u53 Z2820 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,Z4352,Z387,Z387⟩,⟨Z1377,Z5570,Z1377,Z1377⟩,⟨Z2296,(R (R Z6942 u16 16) u110 110),Z2296,Z2296⟩,⟨(R u57 Z3003 57),(R (R Z7781 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4676,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u15 Z1565 15),(R (R Z5744 u103 103) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2485,(R Z7184 u110 110),Z2485,Z2485⟩,Z3353⟩,⟨⟨Z967,(R Z5331 u90 90),Z967,Z967⟩,⟨(R u4 Z1837 4),(R (R Z6026 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2696,(R (R Z7396 u64 64) u128 128),Z2696,Z2696⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3883,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1177 87),(R (R Z5468 u42 42) u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2125 121),(R Z6782 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,(R (R Z7677 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4496,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1403,(R (R Z5664 u42 42) u106 106),Z1403,Z1403⟩,⟨Z2350,(R (R Z6991 u64 64) u128 128),Z2350,Z2350⟩,⟨(R Z3074 u64 64),(R (R Z7822 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z5084 u90 90),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R (R Z5765 u42 42) u106 106) u124 124),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7242,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3420⟩,⟨⟨(R u68 Z1008 68),(R Z5361 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z6206,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R Z7442 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z5387 u90 90) u124 124),Z1076,Z1076⟩,⟨Z1962,(R (R Z6448 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u117 Z2752 117),(R (R (R Z7478 u16 16) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4180 u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1242 57),Z5530,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,Z6860,Z2226,Z2226⟩,⟨(R u57 Z2928 57),(R Z7714 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4569 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,Z5703,Z1485,Z1485⟩,⟨(R u15 Z2414 15),Z7042,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3202,(R (R (R Z7851 u64 64) u110 110) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z873,(R (R Z5152 u42 42) u106 106),Z873,Z873⟩,⟨(R Z1763 u106 106),(R (R Z5785 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2621,(R (R (R Z7289 u64 64) u110 110) u128 128),Z2621,Z2621⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨Z1115,(R Z5408 u90 90),Z1115,Z1115⟩,⟨Z2001,Z6634,Z2001,Z2001⟩,⟨(R u117 Z2784 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4308 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1341,(R (R Z5549 u42 42) u106 106),Z1341,Z1341⟩,⟨(R Z2266 u42 42),(R Z6913 u110 110),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2947 57),Z7749,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4604,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u78 Z1534 78),(R Z5723 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z7136 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z938 u23 23),(R Z5315 u90 90),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1815,Z5838,Z1815,Z1815⟩,⟨Z2668,(R (R Z7352 u64 64) u128 128),Z2668,Z2668⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1160 87),(R Z5451 u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2076,Z6719,Z2076,Z2076⟩,⟨(R u117 Z2843 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4363,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,Z5583,Z1386,Z1386⟩,⟨Z2318,(R (R Z6958 u64 64) u128 128),Z2318,Z2318⟩,⟨(R u57 Z3013 57),(R (R (R Z7793 u64 64) u110 110) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4700 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u87 Z1590 87),(R Z5752 u103 103),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7193 u16 16),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3372⟩,⟨⟨(R u4 Z978 4),(R Z5336 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z6094,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2705,(R Z7409 u16 16),Z2705,Z2705⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3914,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1181 87),(R (R Z5472 u42 42) u106 106),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2193,Z6795,Z2193,Z2193⟩,⟨Z2904,(R (R Z7687 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z493,(R Z4524 u103 103),Z493,Z493⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5668 u42 42) u106 106),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R (R Z2370 u14 14) u42 42),(R (R Z7008 u64 64) u128 128),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R Z3078 u64 64),(R (R Z7826 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R Z5104 u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1680,(R (R Z5769 u42 42) u106 106),Z1680,Z1680⟩,⟨Z2581,Z7248,Z2581,Z2581⟩,Z3462⟩,⟨⟨(R u68 Z1015 68),(R (R Z5366 u90 90) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),Z6254,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),(R Z7450 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1041 53),(R (R Z5371 u90 90) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1935,(R Z6322 u16 16),Z1935,Z1935⟩,⟨(R u117 Z2739 117),(R Z7462 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4128 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1200 32),(R Z5485 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2207,(R (R Z6828 u64 64) u128 128),Z2207,Z2207⟩,⟨(R Z2910 u128 128),(R Z7693 u110 110),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z517,(R (R Z4544 u103 103) u124 124),Z517,Z517⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z5684 u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2403,(R Z7023 u110 110),Z2403,Z2403⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7834,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5128 u42 42) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),(R (R Z5774 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,(R (R Z7256 u64 64) u128 128),Z2601,Z2601⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,(R Z5393 u90 90),Z1090,Z1090⟩,⟨(R Z1972 u110 110),Z6510,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2757 53),(R (R (R (R Z7485 u16 16) u64 64) u110 110) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z277,(R Z4258 u90 90),Z277,Z277⟩,⟨(R u121 Z1279 121),(R Z5538 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R (R Z6877 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u121 Z2934 121),Z7720,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1500,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1500,Z1500⟩,⟨(R u15 Z2419 15),(R (R (R Z7081 u16 16) u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R Z3209 u110 110)⟩,⟨⟨Z891,Z5157,Z891,Z891⟩,⟨Z1776,Z5795,Z1776,Z1776⟩,⟨Z2645,(R Z7299 u16 16),Z2645,Z2645⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,(R (R Z5416 u90 90) u124 124),Z1121,Z1121⟩,⟨Z2038,Z6662,Z2038,Z2038⟩,⟨(R u117 Z2789 117),(R (R Z7551 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4328 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1367,Z5555,Z1367,Z1367⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6928 u110 110),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2955 57),Z7760,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4632,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1553,(R Z5731 u103 103),Z1553,Z1553⟩,⟨Z2459,(R (R (R Z7169 u64 64) u110 110) u128 128),Z2459,Z2459⟩,Z3323⟩,⟨⟨Z945,(R Z5320 u90 90),Z945,Z945⟩,⟨(R u4 Z1825 4),(R Z5860 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,(R (R Z7382 u64 64) u128 128),Z2677,Z2677⟩,Z3621⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1165 87),(R Z5459 u103 103),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2081 u103 103),Z6737,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2880 u64 64),Z7641,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4388,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R Z5656 u103 103),Z1391,Z1391⟩,⟨Z2334,(R (R Z6981 u64 64) u128 128),Z2334,Z2334⟩,⟨(R u121 Z3038 121),(R (R Z7807 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4732,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1607 32),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7199 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3382⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z6126,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2717 u124 124),(R (R (R Z7433 u16 16) u64 64) u128 128),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,(R Z6338 u16 16),Z1942,Z1942⟩,⟨(R u117 Z2744 117),(R (R Z7470 u16 16) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4150 u42 42) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1212 87),(R Z5507 u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2216,Z6833,Z2216,Z2216⟩,⟨(R u57 Z2917 57),Z7699,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4556 u42 42) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1470,Z5691,Z1470,Z1470⟩,⟨Z2407,Z7028,Z2407,Z2407⟩,⟨Z3158,(R (R Z7841 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z833,(R Z5142 u103 103),Z833,Z833⟩,⟨(R Z1736 u42 42),(R (R Z5778 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2608,(R (R Z7277 u64 64) u128 128),Z2608,Z2608⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1103,(R Z5399 u90 90),Z1103,Z1103⟩,⟨(R Z1976 u110 110),Z6542,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2761 53),Z7503,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z304 u23 23),(R (R (R Z4275 u42 42) u90 90) u106 106),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1300,(R (R Z5542 u42 42) u106 106),Z1300,Z1300⟩,⟨Z2238,Z6890,Z2238,Z2238⟩,⟨(R u121 Z2940 121),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4584 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1505,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1505,Z1505⟩,⟨Z2430,Z7118,Z2430,Z2430⟩,(R Z3234 u64 64)⟩,⟨⟨Z913,Z5176,Z913,Z913⟩,⟨Z1788,(R Z5814 u124 124),Z1788,Z1788⟩,⟨Z2659,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2659,Z2659⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3858,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1125,(R (R Z5421 u42 42) u106 106),Z1125,Z1125⟩,⟨Z2053,(R (R Z6686 u64 64) u128 128),Z2053,Z2053⟩,⟨(R u53 Z2809 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4340,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1374,Z5564,Z1374,Z1374⟩,⟨(R Z2293 u124 124),(R Z6937 u16 16),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3000 57),(R (R Z7767 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4648,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5740 u103 103) u124 124),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7177,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3341⟩,⟨⟨(R u87 Z954 87),(R Z5328 u90 90),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1833 4),(R Z5869 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,Z7389,Z2683,Z2683⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3880,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1174 87),(R (R Z5465 u42 42) u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u57 Z2102 57),Z6753,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2885 u64 64),(R (R Z7659 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4472 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1395 32),(R Z5661 u103 103),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2345 u110 110),(R Z6988 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3068,(R (R Z7817 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z717 15),(R (R (R Z5078 u42 42) u90 90) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5762 u42 42) u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7226 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3413⟩,⟨⟨(R u68 Z1002 68),(R Z5358 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R Z6154 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2723 53),(R Z7439 u16 16),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z5380 u42 42) u90 90) u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1951,Z6378,Z1951,Z1951⟩,⟨(R u117 Z2749 117),(R Z7474 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4165,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1224,Z5525,Z1224,Z1224⟩,⟨Z2222,Z6839,Z2222,Z2222⟩,⟨(R u57 Z2921 57),(R Z7708 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,(R (R Z4564 u42 42) u106 106),Z546,Z546⟩,⟨Z1474,(R Z5695 u124 124),Z1474,Z1474⟩,⟨(R u15 Z2411 15),(R (R Z7035 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3181 u64 64),(R (R Z7847 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5149 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u106 106),(R (R Z5782 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z7284,Z2613,Z2613⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1110,(R Z5404 u90 90),Z1110,Z1110⟩,⟨Z1986,Z6578,Z1986,Z1986⟩,⟨(R u117 Z2781 117),Z7516,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4298 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1311,(R (R Z5546 u42 42) u106 106),Z1311,Z1311⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,⟨(R u121 Z2944 121),Z7738,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4588 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1513 32),(R Z5717 u103 103),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7131,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3257⟩,⟨⟨Z917,(R Z5190 u124 124),Z917,Z917⟩,⟨Z1805,Z5830,Z1805,Z1805⟩,⟨Z2665,(R Z7349 u110 110),Z2665,Z2665⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3862,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1156 87),Z5430,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2070,(R (R Z6710 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u117 Z2833 117),Z7586,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4354,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,Z5571,Z1379,Z1379⟩,⟨Z2299,(R Z6943 u16 16),Z2299,Z2299⟩,⟨(R u57 Z3010 57),Z7782,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4684 u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1566,(R Z5745 u103 103),Z1566,Z1566⟩,⟨Z2487,(R (R Z7187 u64 64) u128 128),Z2487,Z2487⟩,Z3355⟩,⟨⟨Z970,(R Z5332 u90 90),Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z6042 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2698,(R (R Z7397 u64 64) u128 128),Z2698,Z2698⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3884,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1178 87),(R (R Z5469 u42 42) u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2126 121),(R Z6787 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2897,(R (R Z7681 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4514 u42 42) u103 103) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1404,(R (R Z5665 u42 42) u106 106),Z1404,Z1404⟩,⟨Z2351,Z6992,Z2351,Z2351⟩,⟨(R Z3075 u64 64),(R Z7823 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),(R Z5086 u90 90),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5766 u42 42) u106 106),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2560,(R Z7244 u110 110),Z2560,Z2560⟩,Z3422⟩,⟨⟨(R u68 Z1010 68),(R Z5362 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z6210,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2728 53),(R (R (R Z7443 u16 16) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z5388 u90 90),Z1077,Z1077⟩,⟨Z1963,Z6470,Z1963,Z1963⟩,⟨Z2753,(R (R Z7479 u16 16) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z263 78),Z4184,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1248 57),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,(R (R Z6862 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u57 Z2929 57),Z7715,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4570 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1495,Z5704,Z1495,Z1495⟩,⟨Z2415,Z7043,Z2415,Z2415⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7852 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z882,(R (R Z5153 u42 42) u106 106),Z882,Z882⟩,⟨(R Z1764 u106 106),(R (R (R Z5786 u42 42) u106 106) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,(R (R Z7291 u64 64) u128 128),Z2623,Z2623⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1116,(R (R Z5409 u90 90) u124 124),Z1116,Z1116⟩,⟨Z2003,Z6642,Z2003,Z2003⟩,⟨(R u117 Z2785 117),Z7522,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4309 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1346,(R (R Z5550 u42 42) u106 106),Z1346,Z1346⟩,⟨Z2267,(R (R Z6916 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u57 Z2948 57),Z7751,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,Z4608,Z618,Z618⟩,⟨Z1535,(R Z5724 u103 103),Z1535,Z1535⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z7144 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z940 u23 23),(R (R Z5316 u90 90) u103 103),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1816 u103 103),Z5848,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2670,Z7353,Z2670,Z2670⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1161 87),Z5452,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2077 u103 103),Z6720,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7617 u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4364,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,(R Z5584 u124 124),Z1387,Z1387⟩,⟨Z2319,Z6960,Z2319,Z2319⟩,⟨(R u57 Z3014 57),(R (R Z7795 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4704,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1592,(R (R Z5753 u42 42) u106 106),Z1592,Z1592⟩,⟨(R Z2502 u110 110),(R Z7194 u16 16),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3373⟩,⟨⟨(R u4 Z980 4),(R (R Z5337 u90 90) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R (R Z6098 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2713 u124 124),(R Z7412 u16 16),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z3935 u42 42) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,Z5476,Z1182,Z1182⟩,⟨Z2194,Z6797,Z2194,Z2194⟩,⟨(R Z2906 u128 128),Z7688,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4528 u103 103),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z5669 u42 42) u106 106) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R (R Z2371 u14 14) u42 42),Z7010,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7827 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5105 u42 42) u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1689 65),(R (R Z5770 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z7250,Z2582,Z2582⟩,Z3465⟩,⟨⟨(R u68 Z1016 68),(R (R Z5367 u90 90) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1919 u103 103),Z6266,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2735 53),(R (R (R Z7452 u16 16) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1043 53),(R (R (R Z5373 u42 42) u90 90) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1937,(R Z6326 u16 16),Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R Z7465 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4133,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1202 32),Z5486,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2210,Z6829,Z2210,Z2210⟩,⟨(R Z2911 u128 128),Z7694,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z529,(R Z4548 u103 103),Z529,Z529⟩,⟨Z1447,Z5685,Z1447,Z1447⟩,⟨Z2404,Z7024,Z2404,Z2404⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7835,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5135 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z5775 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2602,(R (R Z7264 u64 64) u128 128),Z2602,Z2602⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,(R (R Z5394 u90 90) u124 124),Z1093,Z1093⟩,⟨Z1973,(R (R Z6529 u64 64) u128 128),Z1973,Z1973⟩,⟨(R u53 Z2758 53),(R (R (R Z7487 u16 16) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,(R Z4266 u90 90),Z281,Z281⟩,⟨(R u121 Z1280 121),(R (R Z5539 u103 103) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2235,Z2235⟩,⟨(R u121 Z2936 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1501 32),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u15 Z2420 15),Z7089,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3211⟩,⟨⟨Z894,Z5160,Z894,Z894⟩,⟨Z1777,Z5801,Z1777,Z1777⟩,⟨Z2648,(R Z7301 u16 16),Z2648,Z2648⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1122,(R Z5417 u90 90),Z1122,Z1122⟩,⟨Z2044,Z6666,Z2044,Z2044⟩,⟨Z2806,(R (R Z7556 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4330 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1368,(R Z5556 u124 124),Z1368,Z1368⟩,⟨(R Z2290 u106 106),(R (R Z6931 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2977 121),(R (R Z7762 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4636,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1554 32),(R Z5734 u103 103),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2465,(R (R Z7171 u64 64) u128 128),Z2465,Z2465⟩,Z3331⟩,⟨⟨(R u87 Z948 87),(R Z5323 u90 90),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1827 4),Z5862,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,Z7383,Z2678,Z2678⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3877,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1166 87),(R (R Z5461 u103 103) u124 124),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2082,Z6740,Z2082,Z2082⟩,⟨(R Z2881 u64 64),(R (R Z7642 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4408,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R Z5657 u103 103),Z1392,Z1392⟩,⟨Z2336,Z6982,Z2336,Z2336⟩,⟨(R u121 Z3039 121),(R (R Z7811 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5074 u90 90),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1608 32),(R (R Z5759 u42 42) u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7201 u16 16) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3384⟩,⟨⟨(R u4 Z989 4),(R Z5355 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z6130,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2718 u124 124),(R Z7434 u16 16),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5377 u42 42) u90 90) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1945,(R (R (R Z6346 u16 16) u64 64) u128 128),Z1945,Z1945⟩,⟨(R u117 Z2745 117),(R Z7471 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4151 u42 42) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1215 87),Z5508,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2219,(R Z6835 u110 110),Z2219,Z2219⟩,⟨(R u57 Z2918 57),(R Z7701 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z543,(R (R Z4558 u42 42) u106 106),Z543,Z543⟩,⟨Z1471,Z5692,Z1471,Z1471⟩,⟨(R u15 Z2408 15),(R (R Z7030 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3175,(R (R Z7842 u64 64) u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z840 65),(R Z5143 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),(R (R Z5779 u42 42) u106 106),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2609,Z7281,Z2609,Z2609⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1104,(R Z5401 u90 90),Z1104,Z1104⟩,⟨Z1981,(R Z6554 u110 110),Z1981,Z1981⟩,⟨(R u53 Z2762 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z4276 u42 42) u90 90) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1302,(R (R Z5543 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2239,(R (R Z6900 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z2941 121),Z7730,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4585 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1507,(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),Z1507,Z1507⟩,⟨Z2433,Z7122,Z2433,Z2433⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z914 u90 90),Z5179,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1789,Z5816,Z1789,Z1789⟩,⟨Z2660,(R (R Z7342 u64 64) u128 128),Z2660,Z2660⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3859,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1126,Z5422,Z1126,Z1126⟩,⟨Z2055,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2055,Z2055⟩,⟨(R u53 Z2817 53),Z7567,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4344,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1375,Z5566,Z1375,Z1375⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6938 u16 16),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3001 57),(R (R Z7768 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4656,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1560 32),(R Z5741 u103 103),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7178,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3351⟩,⟨⟨Z958,(R (R Z5329 u90 90) u103 103),Z958,Z958⟩,⟨(R u4 Z1834 4),(R Z5872 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,(R Z7392 u110 110),Z2684,Z2684⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3881,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1175 87),(R (R Z5466 u42 42) u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u121 Z2121 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2891,(R (R Z7666 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z436,(R (R Z4476 u42 42) u106 106),Z436,Z436⟩,⟨Z1398,(R Z5662 u103 103),Z1398,Z1398⟩,⟨(R Z2346 u110 110),Z6989,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3072,Z7818,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z718 15),(R Z5080 u90 90),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5763 u42 42) u106 106),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7237 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3415⟩,⟨⟨(R u68 Z1004 68),(R Z5359 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z6162,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),(R (R Z7440 u16 16) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5381 u42 42) u90 90) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R Z6386 u110 110),Z1954,Z1954⟩,⟨(R u117 Z2750 117),(R (R Z7475 u16 16) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z251,Z4172,Z251,Z251⟩,⟨(R Z1234 u96 96),Z5528,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2224,(R (R Z6847 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z2922 57),(R (R Z7711 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4566 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1475,Z5698,Z1475,Z1475⟩,⟨Z2412,(R (R Z7036 u64 64) u128 128),Z2412,Z2412⟩,⟨(R Z3182 u64 64),(R (R Z7848 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z859,(R (R Z5150 u42 42) u106 106),Z859,Z859⟩,⟨Z1761,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1761,Z1761⟩,⟨Z2618,(R (R Z7286 u64 64) u128 128),Z2618,Z2618⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1113,(R (R Z5405 u90 90) u124 124),Z1113,Z1113⟩,⟨Z1995,(R (R Z6626 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u117 Z2782 117),(R Z7518 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4302 u90 90) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1312,(R (R Z5547 u42 42) u106 106),Z1312,Z1312⟩,⟨Z2248,Z6910,Z2248,Z2248⟩,⟨(R u121 Z2945 121),(R (R Z7740 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z599,Z4592,Z599,Z599⟩,⟨(R u32 Z1515 32),(R Z5718 u103 103),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2450 u79 79),Z7132,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R Z3258 u128 128)⟩,⟨⟨Z926,Z5192,Z926,Z926⟩,⟨(R Z1813 u103 103),(R Z5835 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2666,Z7350,Z2666,Z2666⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3863,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1157 87),(R Z5443 u103 103),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2071,(R (R Z6712 u64 64) u128 128),Z2071,Z2071⟩,⟨(R u117 Z2834 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4356,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,(R Z5574 u124 124),Z1381,Z1381⟩,⟨Z2308,(R (R (R Z6945 u16 16) u64 64) u128 128),Z2308,Z2308⟩,⟨(R u57 Z3011 57),(R (R Z7786 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4688,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u15 Z1569 15),(R Z5746 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2489,(R Z7191 u16 16),Z2489,Z2489⟩,Z3357⟩,⟨⟨(R u4 Z973 4),(R Z5333 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z6077,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,(R Z7398 u16 16),Z2699,Z2699⟩,Z3651⟩⟩,⟨⟨⟨Z175,Z3885,Z175,Z175⟩,⟨(R u87 Z1179 87),(R (R (R Z5470 u42 42) u106 106) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u121 Z2128 121),(R Z6790 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2898,(R (R (R Z7684 u64 64) u110 110) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z4516 u42 42) u103 103) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1406 32),(R (R Z5666 u42 42) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2356,Z6999,Z2356,Z2356⟩,⟨Z3076,Z7824,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5092 u42 42) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1659,(R (R Z5767 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2573,Z7245,Z2573,Z2573⟩,Z3424⟩,⟨⟨(R u68 Z1012 68),(R (R (R (R Z5363 u42 42) u90 90) u103 103) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),Z6226,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),(R Z7444 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1081,(R Z5390 u90 90),Z1081,Z1081⟩,⟨Z1966,(R (R Z6490 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u53 Z2754 53),(R Z7480 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4188,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1274 121),(R Z5534 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,(R (R Z6868 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 Z2930 121),(R (R Z7717 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4572 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1497,(R Z5705 u124 124),Z1497,Z1497⟩,⟨(R u15 Z2416 15),(R (R Z7052 u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R Z3206 u128 128)⟩,⟨⟨Z885,(R (R (R Z5154 u42 42) u106 106) u124 124),Z885,Z885⟩,⟨Z1765,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1765,Z1765⟩,⟨Z2634,(R (R Z7292 u64 64) u128 128),Z2634,Z2634⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1117,(R Z5410 u90 90),Z1117,Z1117⟩,⟨Z2030,Z6646,Z2030,Z2030⟩,⟨(R u117 Z2786 117),Z7525,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4311 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,Z5551,Z1349,Z1349⟩,⟨(R Z2268 u42 42),(R Z6917 u16 16),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2950 57),(R (R Z7753 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z619,(R Z4612 u124 124),Z619,Z619⟩,⟨(R u78 Z1536 78),(R Z5725 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2454,(R (R Z7157 u64 64) u128 128),Z2454,Z2454⟩,Z3263⟩,⟨⟨(R Z942 u23 23),(R (R (R Z5317 u42 42) u90 90) u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1817 u103 103),Z5852,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2671,(R Z7358 u110 110),Z2671,Z2671⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1162 87),(R (R (R Z5454 u42 42) u103 103) u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2078 u103 103),(R (R Z6730 u64 64) u128 128),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7622 u64 64) u128 128),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4380 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R Z5585 u124 124),Z1388,Z1388⟩,⟨Z2320,Z6964,Z2320,Z2320⟩,⟨(R u57 Z3015 57),Z7801,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4716,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u87 Z1594 87),(R (R Z5754 u42 42) u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7196 u16 16),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3375⟩,⟨⟨(R u4 Z982 4),(R Z5338 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R (R Z6100 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2714 u124 124),(R Z7421 u16 16),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3966,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1193 32),(R Z5478 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2196,(R (R Z6805 u64 64) u128 128),Z2196,Z2196⟩,⟨(R Z2907 u128 128),Z7690,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4536 u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5670 u42 42) u106 106),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R Z2374 u14 14) u42 42),(R (R Z7015 u64 64) u128 128),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7829 u64 64) u110 110) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z5106,(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u65 Z1692 65),(R (R (R Z5771 u42 42) u106 106) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z7252,Z2585,Z2585⟩,Z3477⟩,⟨⟨Z1018,(R (R Z5368 u90 90) u103 103),Z1018,Z1018⟩,⟨Z1924,Z6274,Z1924,Z1924⟩,⟨(R u53 Z2736 53),(R Z7458 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28610 ok28610)
