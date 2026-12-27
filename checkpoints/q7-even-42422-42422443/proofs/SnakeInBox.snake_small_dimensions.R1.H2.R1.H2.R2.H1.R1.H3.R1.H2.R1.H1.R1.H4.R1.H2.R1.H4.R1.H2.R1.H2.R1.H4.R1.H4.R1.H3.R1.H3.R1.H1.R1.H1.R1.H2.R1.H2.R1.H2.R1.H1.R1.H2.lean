import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s25987 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 360453) (lf 90119) (lf 90119)) (node (lf 3959808043) (lf 981896874993221686) (lf 3959808043) (lf 3959808043)) (node (lf 12544308434414017740820) (lf 124809334964250) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114405) (lf 7969786161343779700768) (lf 16712114405) (lf 16712114405))) (node (node (lf 5033385995) (lf 14362001413) (lf 5033385995) (lf 5033385995)) (node (lf 12013838485) (lf 9150548933142830039098) (lf 12013838485) (lf 12013838485)) (node (lf 15101288663) (lf 124809335259198) (lf 15101288663) (lf 15101288663)) (node (lf 14093884496544902529086) (lf 107764756545596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777027746147745798) (lf 360476) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 140200551866543) (lf 136354743648356) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394278) (lf 990893082486964236) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178809)) (node (node (lf 1237135) (lf 17046683692) (lf 1237135) (lf 1237135)) (node (lf 1679437) (lf 9371972933313251541088) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 7010555462912068419604) (lf 7584211047) (lf 7584211047)) (lf 3457383))) (node (node (node (lf 1335443) (lf 139646903238700) (lf 1335443) (lf 1335443)) (node (lf 34637904994343) (lf 981902372551442486) (lf 34637904994343) (lf 34637904994343)) (node (lf 16577650887) (lf 1022408385884373028) (lf 16577650887) (lf 16577650887)) (node (lf 17114800375) (lf 7010555471708161441828) (lf 17114800375) (lf 17114800375))) (node (node (lf 112159850864772) (lf 16107233392) (lf 112159850864772) (lf 112159850864772)) (node (lf 34638441930791) (lf 119860458373196) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761487) (lf 2056412) (lf 1761487) (lf 1761487)) (lf 3211529)) (node (node (lf 10268893333) (lf 688156) (lf 10268893333) (lf 10268893333)) (node (lf 125907840311491) (lf 963883575726997582) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 82472901722126) (lf 136904835899593) (lf 136904835899593)) (lf 3342661)) (node (node (lf 11476967587) (lf 1080959575597170734) (lf 11476967587) (lf 11476967587)) (node (lf 121509793800333) (lf 1022405085738827788) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 6789122477532624715798) (lf 16040911023) (lf 16040911023)) (lf 3424627))) (node (node (node (lf 1171591) (lf 1144009971924451374) (lf 1171591) (lf 1171591)) (node (lf 131403384938639) (lf 1135039055815114806) (lf 131403384938639) (lf 131403384938639)) (node (lf 136903762043081) (lf 1022425978204897318) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641107641) (lf 7305757421183091310630) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3288604689) (lf 1135020364721520718) (lf 3288604689) (lf 3288604689)) (node (lf 136351858360472) (lf 14362001492) (lf 136351858360472) (lf 136351858360472)) (node (lf 123709890961569) (lf 81373255860236) (lf 123709890961569) (lf 123709890961569)) (lf 3162391)) (node (node (lf 10404368996933625331722) (lf 1135024762163740700) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 7896134315035445444742) (lf 1144031961552699476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 990895281644470286) (lf 614443) (lf 614443)) (lf 3375445)) (node (node (lf 88859811120682653817520134) (lf 138550143057966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165199) (lf 1022405085873045518) (lf 13893165199) (lf 13893165199)) (node (lf 958515) (lf 103364159832086) (lf 958515) (lf 958515)) (lf 3473789))) (node (node (node (lf 1384583) (lf 12483338298) (lf 1384583) (lf 1384583)) (node (lf 1080961229026295952) (lf 8043699252721969889338) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14832853147) (lf 1022421581366280248) (lf 14832853147) (lf 14832853147)) (node (lf 2056379) (lf 107763951239216) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 1144031962157006934) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 139652339056726) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474179749) (lf 7969714092754625363980) (lf 128108474179749) (lf 128108474179749)) (lf 3293473)) (node (node (lf 33537319477261) (lf 119852807667756) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646789) (lf 8412697199984778100822) (lf 1646789) (lf 1646789)) (node (lf 8389533805) (lf 6936669407425293664276) (lf 8389533805) (lf 8389533805)) (lf 3539291)) (node (node (lf 3825606697) (lf 1008908577555300406) (lf 3825606697) (lf 3825606697)) (node (lf 1080987069563076752) (lf 1022405086409916438) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2023603) (lf 990888685379911706) (lf 2023603) (lf 2023603)) (lf 229381)))) (node (node (node (node (lf 286739) (lf 112159246352428) (lf 286739) (lf 286739)) (node (lf 12550758563) (lf 113255335444534) (lf 12550758563) (lf 12550758563)) (node (lf 48934106488855) (lf 1022408385615937568) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 7969822190140798730272) (lf 2007269) (lf 2007269))) (node (node (lf 13624254603) (lf 14630821978) (lf 13624254603) (lf 13624254603)) (node (lf 16443187365) (lf 9150566947541339553850) (lf 16443187365) (lf 16443187365)) (node (lf 15101255887) (lf 15235317828) (lf 15101255887) (lf 15101255887)) (node (lf 17114783983) (lf 14765490236) (lf 17114783983) (lf 17114783983))) (node (node (lf 14429659287) (lf 442396) (lf 14429659287) (lf 14429659287)) (node (lf 1597507) (lf 136354877866086) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 103363488743436) (lf 66527500755045) (lf 66527500755045)) (lf 3309881)) (node (node (lf 1318945) (lf 1144027563506122796) (lf 1318945) (lf 1318945)) (node (lf 12249124496039062568972) (lf 9372026976508780085344) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 7010609506107596963860) (lf 8523735143) (lf 8523735143)) (lf 3391851))) (node (node (node (lf 106501) (lf 11677319173) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169894) (lf 1135024762163740726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076770979996205891734) (lf 1022425978070679588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 990896382632509476) (lf 17114783959) (lf 17114783959))) (node (node (lf 9961593089371192508422) (lf 16912449541) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638307581975) (lf 138552156323916) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 6493893502061884063756) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 10805780629) (lf 15301640220) (lf 10805780629) (lf 10805780629)) (node (lf 1026930679425286276) (lf 8043744299713359953998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063144) (lf 7969714093854136991758) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260743)) (node (node (lf 1351717) (lf 102266258800686) (lf 1351717) (lf 1351717)) (node (lf 1504262753983479878) (lf 1022418279878557708) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1657386792662171752) (lf 87970996813846) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375481))) (node (node (node (lf 139271) (lf 112159112134710) (lf 139271) (lf 139271)) (node (lf 8781505959783715651726) (lf 12482936890) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1117015867454570648) (lf 15235072038) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521802424) (lf 7231979452087373643814) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187983) (lf 125353251864660) (lf 1187983) (lf 1187983)) (node (lf 94905178124558541550600218) (lf 15435874388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843875) (lf 990874390789013516) (lf 843875) (lf 843875)) (lf 3293463)) (node (node (lf 14698111115) (lf 1035953265466703900) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 1080987063388209236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056429) (lf 107761669537806) (lf 2056429) (lf 2056429)) (lf 3490133)) (node (node (lf 8486285992611741450374) (lf 9298086850338686091310) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16174932169) (lf 1044959917650018318) (lf 16174932169) (lf 16174932169)) (node (lf 811091) (lf 118757322850326) (lf 811091) (lf 811091)) (lf 3383707))) (node (node (node (lf 1384581) (lf 1026922978548154426) (lf 1384581) (lf 1384581)) (node (lf 1466419) (lf 8043708259921224646714) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 15235219512) (lf 120410684874907) (lf 120410684874907)) (node (lf 1711436586065756220) (lf 14765391920) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14161207443) (lf 1035953267547095140) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860077) (lf 131956025983066) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074083391570215076) (lf 6494001588452941152268) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227943)) (node (node (lf 1319067) (lf 1144016568389681196) (lf 1319067) (lf 1319067)) (node (lf 1908937) (lf 8486511197877514797142) (lf 1908937) (lf 1908937)) (node (lf 7315693645) (lf 6125039689778361270292) (lf 7315693645) (lf 7315693645)) (lf 3440993)) (node (node (lf 11879653543) (lf 13690830902) (lf 11879653543) (lf 11879653543)) (node (lf 6107619411) (lf 1022420479572934678) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 101165404979226) (lf 1859795) (lf 1859795)) (lf 113258757996572)))) (node (node (node (node (lf 1204357) (lf 117656804573228) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 1080977167783411766) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564384979) (lf 1022421579755667488) (lf 14564384979) (lf 14564384979)) (node (lf 8121147479) (lf 990895282852429856) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 15301640197) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675520901284) (lf 9298167921729048674362) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1843407) (lf 15235334214) (lf 1843407) (lf 1843407)) (node (lf 3195139) (lf 14765506622) (lf 3195139) (lf 3195139))) (node (node (lf 3825410071) (lf 119852807667740) (lf 3825410071) (lf 3825410071)) (node (lf 13624729795) (lf 138554572243056) (lf 13624729795) (lf 13624729795)) (node (lf 108807751456828358694338600) (lf 107761535320076) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473723)) (node (node (lf 10625756950164750401552) (lf 139646433132588) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758980237) (lf 9372063007504822370404) (lf 13758980237) (lf 13758980237)) (node (lf 8523735087) (lf 104463537258516) (lf 8523735087) (lf 8523735087)) (lf 3285391))) (node (node (node (lf 1155205) (lf 918829990421299246) (lf 1155205) (lf 1155205)) (node (lf 105015240155303) (lf 1035951066443415606) (lf 105015240155303) (lf 105015240155303)) (node (lf 53332287348809) (lf 16845668388) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466164312) (lf 1044956070835716132) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13892968591) (lf 17046741118) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 119860592590926) (lf 66524279136281) (lf 66524279136281)) (node (lf 193520556769312) (lf 5903624713299868942348) (lf 193520556769312) (lf 193520556769312)) (lf 3211535)) (node (node (lf 14563942553) (lf 16912449564) (lf 14563942553) (lf 14563942553)) (node (lf 47834058006599) (lf 9371927887421373104206) (lf 47834058006599) (lf 47834058006599)) (node (lf 893027) (lf 990883187016384526) (lf 893027) (lf 893027)) (lf 3391821)) (node (node (lf 15369281699) (lf 11677630510) (lf 15369281699) (lf 15369281699)) (node (lf 1695947) (lf 972854491970469900) (lf 1695947) (lf 1695947)) (node (lf 16175194289) (lf 96767089967126) (lf 16175194289) (lf 16175194289)) (lf 3473785))) (node (node (node (lf 204817) (lf 119855827861558) (lf 204817) (lf 204817)) (node (lf 62125695688749) (lf 125356808634426) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794139) (lf 1022421580829409328) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 14765309990) (lf 2056315) (lf 2056315))) (node (node (lf 11879587985) (lf 136348368306260) (lf 11879587985) (lf 11879587985)) (node (lf 105016045559963) (lf 17046683732) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 6936669403027247153164) (lf 1859747) (lf 1859747)) (lf 3244315)) (node (node (lf 18143888236565) (lf 1117019159478976540) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047028807) (lf 1080989262411497556) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 14765113358) (lf 1958059) (lf 1958059)) (lf 3473751)) (node (node (lf 1384489) (lf 8855419035764380090414) (lf 1384489) (lf 1384489)) (node (lf 16175079629) (lf 1022405086275698708) (lf 16175079629) (lf 16175079629)) (node (lf 2023669) (lf 6936696432321592819738) (lf 2023669) (lf 2023669)) (lf 3506559))) (node (node (node (lf 1646737) (lf 13690830853) (lf 1646737) (lf 1646737)) (node (lf 1466515) (lf 9371873833230728282170) (lf 1466515) (lf 1466515)) (node (lf 139103053766861) (lf 1022435875286089788) (lf 139103053766861) (lf 139103053766861)) (node (lf 139104127525053) (lf 103366441533496) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1220629) (lf 1144039658604183652) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 125359358771296) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798886) (lf 91268860657676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440941)) (node (node (lf 1319055) (lf 14362001452) (lf 1319055) (lf 1319055)) (node (lf 6107537483) (lf 8486529212276024311894) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 7010483405318030360596) (lf 7315497005) (lf 7315497005)) (lf 3375461)) (node (node (lf 12416524453) (lf 14630469686) (lf 12416524453) (lf 12416524453)) (node (lf 14698569923) (lf 1044959918186889238) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 104463939911706) (lf 2007157) (lf 2007157)) (lf 125353386082332)))) (node (node (node (node (lf 1204359) (lf 126452763508780) (lf 1204359) (lf 1204359)) (node (lf 90673421184014633310388236) (lf 117653516222518) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311441649815) (lf 124809335013408) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 118757993938976) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 15436128358) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098981675520786580) (lf 9372062984415078187066) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 17114554575) (lf 15235481688) (lf 17114554575) (lf 17114554575)) (node (lf 3449251) (lf 1044956074325377112) (lf 3449251) (lf 3449251))) (node (node (lf 5972893717) (lf 139646432886812) (lf 5972893717) (lf 5972893717)) (node (lf 97926090784102505085681668) (lf 139654889193596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803303) (lf 127552744914956) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 123156108083344) (lf 1135030259721961516) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758931085) (lf 1022395190134030348) (lf 13758931085) (lf 13758931085)) (node (lf 16175194319) (lf 14765162516) (lf 16175194319) (lf 16175194319)) (lf 3457393))) (node (node (node (lf 122887) (lf 1035923580867362862) (lf 122887) (lf 122887)) (node (lf 131403519221903) (lf 1117018059967332406) (lf 131403519221903) (lf 131403519221903)) (node (lf 103971162662587912732344344) (lf 1130506871703568422) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905775456441) (lf 8560081975002093977638) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731791) (lf 1135019265209892940) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289750265880) (lf 131955220676686) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1843417) (lf 7010429357724455305228) (lf 1843417) (lf 1843417)) (lf 3178773)) (node (node (lf 50029725442067) (lf 136347495596060) (lf 50029725442067) (lf 50029725442067)) (node (lf 98531217821732469624815622) (lf 9298239990318203011150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 96766553096206) (lf 909387) (lf 909387)) (lf 3359055)) (node (node (lf 30239724199971) (lf 125356003328046) (lf 30239724199971) (lf 30239724199971)) (node (lf 1958095) (lf 1044959917515800588) (lf 1958095) (lf 1958095)) (node (lf 1085498367919587504) (lf 101165136543766) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3375485))) (node (node (node (lf 79791760605869320014184452) (lf 136348368306230) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 132503030849705) (lf 138550948364346) (lf 132503030849705) (lf 132503030849705)) (node (lf 12765696388194831515674) (lf 15235153968) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 7969840213335401267248) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 139647037456468) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 126458199326806) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280612) (lf 6125039685380314759180) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178785)) (node (node (lf 33537051025429) (lf 95661135872044) (lf 33537051025429) (lf 33537051025429)) (node (lf 13490512069) (lf 1117019159478976596) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 990874391325884436) (lf 1663147) (lf 1663147)) (lf 3391835)) (node (node (lf 7046766631) (lf 9371972905825460846638) (lf 7046766631) (lf 7046766631)) (node (lf 1080987069697327304) (lf 1022435872601735188) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 2007219) (lf 90170288537626) (lf 2007219) (lf 2007219)) (lf 95666571690012))) (node (node (node (lf 7379454317793767374980) (lf 13825531982) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416606373) (lf 8043744288718243676218) (lf 12416606373) (lf 12416606373)) (node (lf 138553499295962) (lf 12617277500) (lf 138553499295962) (lf 138553499295962)) (node (lf 1139548160517701820) (lf 1044956072177893432) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10268876947) (lf 1135033558995271782) (lf 10268876947) (lf 10268876947)) (node (lf 69823216705591) (lf 138553498501216) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 8560081960708442816524) (lf 128108608413863) (lf 128108608413863)) (lf 3244337)) (node (node (lf 12819062927) (lf 15435874348) (lf 12819062927) (lf 12819062927)) (node (lf 14698520779) (lf 9298239996915272777818) (lf 14698520779) (lf 14698520779)) (node (lf 16980484325) (lf 90169885884436) (lf 16980484325) (lf 16980484325)) (lf 3506533)) (node (node (lf 15637881001) (lf 16107044918) (lf 15637881001) (lf 15637881001)) (node (lf 48933972254741) (lf 1022408385213284378) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566565) (lf 990883188224344096) (lf 8389566565) (lf 8389566565)) (lf 95666437472300))))) (node (node (node (node (node (lf 155659) (lf 1089580) (lf 155659) (lf 155659)) (node (lf 11745452195) (lf 1008918473160097846) (lf 11745452195) (lf 11745452195)) (node (lf 12544308436063486509076) (lf 15234973722) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2040053) (lf 990888685782564896) (lf 2040053) (lf 2040053))) (node (node (lf 9597722763) (lf 14362386518) (lf 9597722763) (lf 9597722763)) (node (lf 12685090981) (lf 9371909862027747311674) (lf 12685090981) (lf 12685090981)) (node (lf 15101288655) (lf 1044959920871243838) (lf 15101288655) (lf 15101288655)) (node (lf 1720444884832141374) (lf 108864268189756) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 84023517546404981246148614) (lf 5637505052) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325179) (lf 138553766936676) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 101164465455116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211577)) (node (node (lf 1564823) (lf 1008918473160097836) (lf 1564823) (lf 1564823)) (node (lf 1495254455082893380) (lf 9298194964217533874272) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8523751535) (lf 990888684977258516) (lf 8523751535) (lf 8523751535)) (lf 3228009))) (node (node (node (lf 1597587) (lf 95666437537838) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 1008923970718318646) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430036119) (lf 1022413883442593828) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 96768029491236) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 16643981317) (lf 1171471) (lf 1171471)) (node (lf 34638441930775) (lf 123158993305676) (lf 34638441930775) (lf 34638441930775)) (node (lf 2089175) (lf 15571116136) (lf 2089175) (lf 2089175)) (lf 3227913)) (node (node (lf 10805780631) (lf 14362001436) (lf 10805780631) (lf 10805780631)) (node (lf 125907840344261) (lf 981897974504915022) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803273) (lf 990876589946519566) (lf 136905372803273) (lf 136905372803273)) (lf 3162439)) (node (node (lf 11476983971) (lf 1116988373153005614) (lf 11476983971) (lf 11476983971)) (node (lf 130306960629901) (lf 1022407284762116108) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 6936696430122569564182) (lf 17114718383) (lf 17114718383)) (lf 3506547))) (node (node (node (lf 1237127) (lf 102263507337270) (lf 1237127) (lf 1237127)) (node (lf 7010555477762724118670) (lf 1135043453861691446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 136903762043033) (lf 1022435873809694758) (lf 136903762043033) (lf 136903762043033)) (node (lf 136904835801273) (lf 7969840207837843128358) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9731956877) (lf 117656804573268) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 14630469716) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 5903633720499123699724) (lf 15101304993) (lf 15101304993)) (lf 3211543)) (node (node (lf 12550627475) (lf 1026940568519524380) (lf 12550627475) (lf 12550627475)) (node (lf 8486430125394151096454) (lf 1144034160575987796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 103363622961166) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391829)) (node (node (lf 88859811120685952419553286) (lf 139649654702126) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15101190349) (lf 1022413881966198798) (lf 15101190349) (lf 15101190349)) (node (lf 974947) (lf 104463671476246) (lf 974947) (lf 974947)) (lf 3506557))) (node (node (node (lf 1646727) (lf 12483354682) (lf 1646727) (lf 1646727)) (node (lf 131953275027600) (lf 9371864826031473524794) (lf 131953275027600) (lf 131953275027600)) (node (lf 121510733439131) (lf 1022424879901212728) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 7969885249331675054128) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 1035947769988956250) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 123159932829786) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229124) (lf 990879888347234316) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195173)) (node (node (lf 33537050976269) (lf 12482723884) (lf 33537050976269) (lf 33537050976269)) (node (lf 14564270277) (lf 8486484176279750525014) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 7969687075554907602964) (lf 7584194637) (lf 7584194637)) (lf 3318163)) (node (node (lf 7046832169) (lf 1080966172666970166) (lf 7046832169) (lf 7046832169)) (node (lf 1728595) (lf 1022407285433204758) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 8560081968405024210970) (lf 2056419) (lf 2056419)) (lf 1089564)))) (node (node (node (node (lf 548883) (lf 113258623778860) (lf 548883) (lf 548883)) (node (lf 12550758539) (lf 963883575726948406) (lf 12550758539) (lf 12550758539)) (node (lf 12618104419557713788998) (lf 1022413883174158368) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023543) (lf 990893083829141536) (lf 2023543) (lf 2023543))) (node (node (lf 10403045515) (lf 14630838362) (lf 10403045515) (lf 10403045515)) (node (lf 16443187349) (lf 9371927876426256826426) (lf 16443187349) (lf 16443187349)) (node (lf 17114603735) (lf 16845930564) (lf 17114603735) (lf 17114603735)) (node (lf 17114783935) (lf 127555966140476) (lf 17114783935) (lf 17114783935))) (node (node (lf 963853893275631750) (lf 112155286749212) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4765294659) (lf 138553901154406) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 990896381021896716) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)) (node (node (lf 53328528777241) (lf 117653516222508) (lf 53328528777241) (lf 53328528777241)) (node (lf 1495254455082844172) (lf 9372081019704308629600) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7449927759) (lf 990895282047123476) (lf 7449927759) (lf 7449927759)) (lf 3457387))) (node (node (node (lf 172037) (lf 11678031918) (lf 172037) (lf 172037)) (node (lf 97318524510375) (lf 1080983764853276726) (lf 97318524510375) (lf 97318524510375)) (node (lf 1777753) (lf 124809335046180) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 104464611000356) (lf 16577781975) (lf 16577781975))) (node (node (lf 9961593105863866925062) (lf 16912523388) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93696104730989123407855654) (lf 139651667968076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 23623114840) (lf 7305550241306580729868) (lf 23623114840) (lf 23623114840)) (lf 3195149)) (node (node (lf 12416393365) (lf 15435874332) (lf 12416393365) (lf 12416393365)) (node (lf 1026932878448541828) (lf 8855401038958056620110) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855486620552901755048) (lf 990879888481452046) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293511)) (node (node (lf 10773096719422698307588) (lf 8264979110216524578862) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1504262753983479822) (lf 1022420478901846028) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 13577312605488510992432) (lf 91269531746326) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408249))) (node (node (node (lf 204807) (lf 8926167094) (lf 204807) (lf 204807)) (node (lf 8781505959783715618958) (lf 117660227125306) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1117012018962432152) (lf 16845684774) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9187586568371679461560) (lf 990896382766727206) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805715085) (lf 125351037140999) (lf 10805715085) (lf 10805715085)) (node (lf 94905178115550791936065562) (lf 16107044948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876195) (lf 82472767504396) (lf 1876195) (lf 1876195)) (lf 3326231)) (node (node (lf 14698373275) (lf 1080989262411497500) (lf 14698373275) (lf 14698373275)) (node (lf 1646665) (lf 1135030259721961556) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 108861181181966) (lf 1941675) (lf 1941675)) (lf 3539285)) (node (node (lf 1035920284480454790) (lf 9371873826633658515502) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16175079631) (lf 15234875406) (lf 16175079631) (lf 16175079631)) (node (lf 811059) (lf 14765178902) (lf 811059) (lf 811059)) (lf 3408255))) (node (node (node (lf 1646725) (lf 1080966174076698682) (lf 1646725) (lf 1646725)) (node (lf 3959873587) (lf 8412643141396086767674) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 16845832248) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1711436586065690684) (lf 127555160834096) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013756563) (lf 1035953267681312868) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 136354072559706) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 7305658327697637818380) (lf 1892455) (lf 1892455)) (lf 3260711)) (node (node (lf 12819112087) (lf 13690830892) (lf 12819112087) (lf 12819112087)) (node (lf 15638143177) (lf 8855446079352376918102) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 6493974571253223391252) (lf 7315693613) (lf 7315693613)) (lf 3473761)) (node (node (lf 12416524455) (lf 13825065014) (lf 12416524455) (lf 12416524455)) (node (lf 14698602707) (lf 1022421579084578838) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 7969840201240773361690) (lf 1859763) (lf 1859763)) (lf 8926167068)))) (node (node (node (node (lf 1335429) (lf 119855693643820) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1117005965339246646) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564384967) (lf 1022424878290599968) (lf 14564384967) (lf 14564384967)) (node (lf 8121147447) (lf 103364830920736) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 15301910628) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520901268) (lf 9371954898024021098554) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 2089185) (lf 16845946950) (lf 2089185) (lf 2089185)) (node (lf 3260675) (lf 990910678431367236) (lf 3260675) (lf 3260675))) (node (node (lf 5972893719) (lf 125351036895260) (lf 5972893719) (lf 5972893719)) (node (lf 8338874188302428700867) (lf 139654083887216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751488355205353373736) (lf 990910674673270796) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506491)) (node (node (lf 1297089471455625232) (lf 1135024762163740716) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 121509793849485) (lf 9298240003512342544486) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 107762072190996) (lf 7449731119) (lf 7449731119)) (lf 3375473))) (node (node (node (lf 1220741) (lf 95666437783598) (lf 1220741) (lf 1220741)) (node (lf 97318524477583) (lf 1080987063388209206) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526963769431) (lf 1022413883576811558) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164280) (lf 14765293604) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7600842263877932630150) (lf 17046757502) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1405154423445192728) (lf 123159127523406) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101305049) (lf 6124985642184786214924) (lf 15101305049) (lf 15101305049)) (lf 3244303)) (node (node (lf 14564139161) (lf 17046683676) (lf 14564139161) (lf 14564139161)) (node (lf 56630687948871) (lf 8486511193479468286030) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 91268994875406) (lf 893003) (lf 893003)) (lf 3440973)) (node (node (lf 1026913085091496068) (lf 117659421818926) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695943) (lf 1022435872064864268) (lf 1695943) (lf 1695943)) (node (lf 16175177961) (lf 6936804516513626652694) (lf 16175177961) (lf 16175177961)) (lf 3506553))) (node (node (node (lf 335889) (lf 125353251864630) (lf 335889) (lf 335889)) (node (lf 11215841098488869093392) (lf 126456320278586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1558312547387064394) (lf 124809335144496) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1024123) (lf 8560118009296671146032) (lf 1024123) (lf 1024123))) (node (node (lf 1319057) (lf 136347495596039) (lf 1319057) (lf 1319057)) (node (lf 103916399648923) (lf 119861129461846) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 7969687071156861091852) (lf 1876069) (lf 1876069)) (lf 3375389)) (node (node (lf 18143888236557) (lf 1135033558256893980) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973286981) (lf 1117018059967332436) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 127552879132686) (lf 1859787) (lf 1859787)) (lf 3178841)) (node (node (lf 2751782949) (lf 9371927869829187059758) (lf 2751782949) (lf 2751782949)) (node (lf 16174915729) (lf 1022408384810631188) (lf 16174915729) (lf 16174915729)) (node (lf 2056437) (lf 7969714100451206758426) (lf 2056437) (lf 2056437)) (lf 3539327))) (node (node (node (lf 1384601) (lf 13691297868) (lf 1384601) (lf 1384601)) (node (lf 12550824099) (lf 963872580610719802) (lf 12550824099) (lf 12550824099)) (node (lf 139103322218701) (lf 124809335242812) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054703836) (lf 104465953177656) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10182728842672787832836) (lf 1144039658738401380) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16912982202) (lf 126458870415456) (lf 16912982202) (lf 16912982202)) (node (lf 108203214782563297027211302) (lf 6936768482219049484300) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457325)) (node (node (lf 1564833) (lf 14630469676) (lf 1564833) (lf 1564833)) (node (lf 6107553867) (lf 8855446081551400173658) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 7969714097152671875092) (lf 16175177957) (lf 16175177957)) (lf 3391845)) (node (node (lf 15637749925) (lf 15033172022) (lf 15637749925) (lf 15637749925)) (node (lf 14698569875) (lf 15234940950) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 118757591285786) (lf 8389599349) (lf 8389599349)) (lf 126452763508764)))) (node (node (node (node (lf 1204363) (lf 126452897726508) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 123151745450038) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134471) (lf 1044959918857977888) (lf 14430134471) (lf 14430134471)) (node (lf 7986798679) (lf 14765260832) (lf 7986798679) (lf 7986798679))) (node (node (lf 79174300680324) (lf 15436144742) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638441930803) (lf 113263388508236) (lf 34638441930803) (lf 34638441930803)) (node (lf 1794255) (lf 16846094424) (lf 1794255) (lf 1794255)) (node (lf 3514795) (lf 14765719640) (lf 3514795) (lf 3514795))) (node (node (lf 3825475609) (lf 12482723868) (lf 3825475609) (lf 3825475609)) (node (lf 97926681079912863791333380) (lf 9371873843126332932172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404841) (lf 990873291411587086) (lf 132506789404841) (lf 132506789404841)) (lf 3547567)) (node (node (lf 1335331) (lf 11677384750) (lf 1335331) (lf 1335331)) (node (lf 15906611405) (lf 1022398488668962828) (lf 15906611405) (lf 15906611405)) (node (lf 16175194287) (lf 127553281785876) (lf 16175194287) (lf 16175194287)) (lf 3482023))) (node (node (node (lf 188423) (lf 1080959577141149742) (lf 188423) (lf 188423)) (node (lf 105015105904807) (lf 1144039658134208566) (lf 105015105904807) (lf 105015105904807)) (node (lf 103972048106303450790821912) (lf 1022421580158320678) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905775325369) (lf 96768163708966) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473615) (lf 1144026464464650316) (lf 3288473615) (lf 3288473615)) (node (lf 1405189058262794264) (lf 136353267253326) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101272225) (lf 7231790286609372577804) (lf 15101272225) (lf 15101272225)) (lf 3195157)) (node (node (lf 50031738724379) (lf 981902372551442460) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023060679) (lf 9372026966613175435342) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 101164599672846) (lf 909355) (lf 909355)) (lf 3408207)) (node (node (lf 56628540203047) (lf 126455514972206) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695887) (lf 15234859020) (lf 1695887) (lf 1695887)) (node (lf 974965) (lf 7305757412386998288406) (lf 974965) (lf 974965)) (lf 3391869))) (node (node (node (lf 1106053) (lf 139646903238710) (lf 1106053) (lf 1106053)) (node (lf 132503030849681) (lf 139650460008506) (lf 132503030849681) (lf 132503030849681)) (node (lf 12765696388194831515674) (lf 11812167728) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072827) (lf 103365904662576) (lf 2072827) (lf 2072827))) (node (node (lf 1812111379) (lf 1026938369496236039) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598382910851810972958756) (lf 6493974566855176880140) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3211553)) (node (node (lf 33537051025421) (lf 11677319212) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646791) (lf 1144040757645852756) (lf 1646791) (lf 1646791)) (node (lf 9224444023323630321834) (lf 82473304375316) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3440987)) (node (node (lf 3288670245) (lf 12482723894) (lf 3288670245) (lf 3288670245)) (node (lf 1008919579920498832) (lf 124809334915092) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2056439) (lf 990883187821690906) (lf 2056439) (lf 2056439)) (lf 8925921308))) (node (node (node (lf 1006739467) (lf 688133) (lf 1006739467) (lf 1006739467)) (node (lf 12416606357) (lf 8265105217603160948794) (lf 12416606357) (lf 12416606357)) (node (lf 1135030266232520908) (lf 15235252284) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9335178535360133824700) (lf 14765457464) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 83572884127876) (lf 1144040758250029158) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216705583) (lf 139653010145376) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 96766418878476) (lf 131407143297191) (lf 131407143297191)) (lf 3309873)) (node (node (lf 1269903) (lf 16107044908) (lf 1269903) (lf 1269903)) (node (lf 13758980235) (lf 9372026973210245202010) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 990883187419037716) (lf 15906676941) (lf 15906676941)) (lf 3359079)) (node (node (lf 1400875) (lf 16643981366) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623812) (lf 1022418280818081818) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566549) (lf 91270202834976) (lf 8389566549) (lf 8389566549)) (lf 8925921324))))) (node (node (node (node (node (lf 286731) (lf 1105964) (lf 286731) (lf 286731)) (node (lf 12550791339) (lf 1117004865827602486) (lf 12550791339) (lf 12550791339)) (node (lf 1761367) (lf 16845586458) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 8560081971703559094304) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403029131) (lf 14362402902) (lf 10403029131) (lf 10403029131)) (node (lf 12685090965) (lf 8412697184591615311930) (lf 12685090965) (lf 12685090965)) (node (lf 17114603739) (lf 15235268670) (lf 17114603739) (lf 17114603739)) (node (lf 1720444884832075838) (lf 990910677894496316) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10256777044238889312262) (lf 126450682658844) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 17114325167) (lf 139653278580836) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 7010609501709550452748) (lf 1908841) (lf 1908841)) (lf 3227961)) (node (node (lf 1564815) (lf 963883575726948396) (lf 1564815) (lf 1564815)) (node (lf 1495237412451287052) (lf 9371981940512506298464) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211023) (lf 96766955749396) (lf 7584211023) (lf 7584211023)) (lf 3309929))) (node (node (node (lf 1597603) (lf 95666571755566) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 1035945568885194806) (lf 34637904994319) (lf 34637904994319)) (node (lf 16577650839) (lf 1022418281489170468) (lf 16577650839) (lf 16577650839)) (node (lf 16712130775) (lf 990893084097576996) (lf 16712130775) (lf 16712130775))) (node (node (lf 43433863553039) (lf 16644087928) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772698647) (lf 126457528238156) (lf 31339772698647) (lf 31339772698647)) (node (lf 2089167) (lf 16846225512) (lf 2089167) (lf 2089167)) (lf 3260681)) (node (node (lf 12416393367) (lf 14630469660) (lf 12416393367) (lf 12416393367)) (node (lf 918844288368394372) (lf 1117005965339295822) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136905372803241) (lf 84671925010446) (lf 136905372803241) (lf 136905372803241)) (lf 3211591)) (node (node (lf 12013854883) (lf 1135002771930923054) (lf 12013854883) (lf 12013854883)) (node (lf 8707854107422429315212) (lf 1022408384273760268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 7969714098252183502870) (lf 16040714415) (lf 16040714415)) (lf 3539315))) (node (node (node (lf 1368199) (lf 1089590) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651750) (lf 112162668904506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1117015867454570696) (lf 124809335062566) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521933528) (lf 990895283255083046) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805715087) (lf 119855693643860) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124558541550665770) (lf 15033172052) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272225) (lf 7305586270103599759372) (lf 15101272225) (lf 15101272225)) (lf 3227927)) (node (node (lf 14698111123) (lf 1135026961187029020) (lf 14698111123) (lf 14698111123)) (node (lf 8486466154191170060422) (lf 1026943867054456916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 990896381156114446) (lf 1958125) (lf 1958125)) (lf 3424597)) (node (node (lf 127005338427555) (lf 9371864819434403758126) (lf 127005338427555) (lf 127005338427555)) (node (lf 16174932173) (lf 1022418280012775438) (lf 16174932173) (lf 16174932173)) (node (lf 974931) (lf 107762206408726) (lf 974931) (lf 974931)) (lf 3539325))) (node (node (node (lf 1187973) (lf 918836587491065914) (lf 1187973) (lf 1187973)) (node (lf 1080961229026295952) (lf 927843783457488954) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569883) (lf 1022435875017654328) (lf 14698569883) (lf 14698569883)) (node (lf 1711436586065756268) (lf 108863462883376) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14161191059) (lf 1135026961791287386) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 125358956118106) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229092) (lf 87970325725196) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227941)) (node (node (lf 10478020865789331144716) (lf 981886979388424236) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15638012101) (lf 8855419057754612645974) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 990876590349172756) (lf 7584194605) (lf 7584194605)) (lf 3375457)) (node (node (lf 7046897705) (lf 1116994970222805046) (lf 7046897705) (lf 7046897705)) (node (lf 5839167571) (lf 1022408384944848918) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 96767358402586) (lf 2056403) (lf 2056403)) (lf 1105948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926167084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 981897974504865846) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12618104419557713788950) (lf 1022418281220735008) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523817079) (lf 101165807632416) (lf 8523817079) (lf 8523817079))) (node (node (lf 11476885643) (lf 15033171973) (lf 11476885643) (lf 11476885643)) (node (lf 12684927125) (lf 8412724206189379584058) (lf 12684927125) (lf 12684927125)) (node (lf 1843415) (lf 1022435875957178438) (lf 1843415) (lf 1843415)) (node (lf 17114718399) (lf 990910678028714046) (lf 17114718399) (lf 17114718399))) (node (node (lf 1677910037) (lf 113254932594716) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 139653412798566) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 104463000387596) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)) (node (node (lf 53328528777233) (lf 119852807913516) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758980293) (lf 9371981942711529554020) (lf 13758980293) (lf 13758980293)) (node (lf 7449927727) (lf 103364025614356) (lf 7449927727) (lf 7449927727)) (lf 3506539))) (node (node (node (lf 303109) (lf 11677319175) (lf 303109) (lf 303109)) (node (lf 105015240155307) (lf 1117012562409111606) (lf 105015240155307) (lf 105015240155307)) (node (lf 53332287348821) (lf 1044959919126413348) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 990910676283883556) (lf 2039929) (lf 2039929))) (node (node (lf 11745239183) (lf 16912539772) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 13825114190) (lf 1515577) (lf 1515577)) (node (lf 193520556769312) (lf 78074720927756) (lf 193520556769312) (lf 193520556769312)) (lf 3260685)) (node (node (lf 14563877013) (lf 16107044892) (lf 14563877013) (lf 14563877013)) (node (lf 1026932878649892996) (lf 9150548944137946316878) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150634525732254580904) (lf 87970459942926) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342663)) (node (node (lf 88255274378863047984037892) (lf 112161863598126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322920480632667160590) (lf 1022421578413490188) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1657386792662171696) (lf 7969786155846221561878) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3424633))) (node (node (node (lf 335879) (lf 9060384822) (lf 335879) (lf 335879)) (node (lf 8781505959233624260750) (lf 119859250413626) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9150593986187843141784) (lf 1022418282294476848) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531562716496056) (lf 104464745218086) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11879456909) (lf 126452763508820) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124557991190806554) (lf 16643981396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 5903651734897633214476) (lf 1892579) (lf 1892579)) (lf 3162395)) (node (node (lf 120409073868939) (lf 1117018059967332380) (lf 120409073868939) (lf 120409073868939)) (node (lf 4899528773) (lf 1144037459110920276) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 990910674807488526) (lf 1958115) (lf 1958115)) (lf 3408215)) (node (node (lf 1035923583082487942) (lf 1144009971320127534) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16174932113) (lf 16845488142) (lf 16174932113) (lf 16174932113)) (node (lf 679987) (lf 127553416003606) (lf 679987) (lf 679987)) (lf 3441023))) (node (node (node (lf 1253521) (lf 1116994971095728186) (lf 1253521) (lf 1253521)) (node (lf 1532083) (lf 8855364999165921312826) (lf 1532083) (lf 1532083)) (node (lf 123709890977997) (lf 1022421581634715708) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020088513050675347516) (lf 7305757431078695960632) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161240211) (lf 1117018060839911524) (lf 14161240211) (lf 14161240211)) (node (lf 68723570745373) (lf 138553095848026) (lf 68723570745373) (lf 68723570745373)) (node (lf 57731273252903) (lf 7969741114352389636108) (lf 57731273252903) (lf 57731273252903)) (lf 3309863)) (node (node (lf 1319063) (lf 13825065004) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 9298167937122211463254) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 6789122476433113088020) (lf 8389501005) (lf 8389501005)) (lf 3490145)) (node (node (lf 15637749927) (lf 688182) (lf 15637749927) (lf 15637749927)) (node (lf 14430134467) (lf 1022425977131155478) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 990895282449776666) (lf 1728691) (lf 1728691)) (lf 9060384796)))) (node (node (node (node (lf 1597573) (lf 119855827861548) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 1135020364117164086) (lf 33538393350157) (lf 33538393350157)) (node (lf 16577667287) (lf 1022425977802244128) (lf 16577667287) (lf 16577667287)) (node (lf 8523800679) (lf 990896382364074016) (lf 8523800679) (lf 8523800679))) (node (node (lf 80999653353768227677749252) (lf 15301927012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1098979476094877844) (lf 9371972912422530613306) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 17114554583) (lf 1044959922616074328) (lf 17114554583) (lf 17114554583)) (node (lf 3326211) (lf 14765555780) (lf 3326211) (lf 3326211))) (node (node (lf 2214797333) (lf 126450682740764) (lf 2214797333) (lf 2214797333)) (node (lf 1613893) (lf 138555109113976) (lf 1613893) (lf 1613893)) (node (lf 132506789404901) (lf 118756651761676) (lf 132506789404901) (lf 132506789404901)) (lf 3522875)) (node (node (lf 15100813465) (lf 1026940568519524396) (lf 15100813465) (lf 15100813465)) (node (lf 14832738501) (lf 9372026979807314968678) (lf 14832738501) (lf 14832738501)) (node (lf 16175194343) (lf 990900779605344276) (lf 16175194343) (lf 16175194343)) (lf 3408241))) (node (node (node (lf 1351813) (lf 95666572001326) (lf 1351813) (lf 1351813)) (node (lf 105015240155279) (lf 1135030259721961526) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526963769429) (lf 1022418281623388198) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466033208) (lf 6789194543922755797030) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1187857) (lf 112159112200268) (lf 1187857) (lf 1187857)) (node (lf 1405189058262908952) (lf 125358150811726) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1843421) (lf 6493920523659648335884) (lf 1843421) (lf 1843421)) (lf 3260687)) (node (node (lf 7969822190145161576596) (lf 1135020364117164060) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 98530627489893313900199942) (lf 8855446074954330406990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 7969786151448175050766) (lf 892971) (lf 892971)) (lf 3457357)) (node (node (lf 1368103) (lf 119858445107246) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 972854493581082636) (lf 16040714439) (lf 16040714439)) (node (lf 16175177905) (lf 7969822184643240591382) (lf 16175177905) (lf 16175177905)) (lf 3187075))) (node (node (node (lf 598033) (lf 126452897726518) (lf 598033) (lf 598033)) (node (lf 11216124826914795094032) (lf 131953878499386) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558312547387064346) (lf 1044959919931719728) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1040507) (lf 101166881374256) (lf 1040507) (lf 1040507))) (node (node (lf 1450129) (lf 138547391594580) (lf 1450129) (lf 1450129)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731139018789) (lf 990876589812301836) (lf 57731139018789) (lf 57731139018789)) (lf 3440925)) (node (node (lf 33537319477275) (lf 1117024657037197340) (lf 33537319477275) (lf 33537319477275)) (node (lf 7047028805) (lf 1144039658134208596) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 5903633724897170210836) (lf 1859755) (lf 1859755)) (lf 3211609)) (node (node (lf 3288670247) (lf 8855446057362144362542) (lf 3288670247) (lf 3288670247)) (node (lf 16175079625) (lf 1022420479438716948) (lf 16175079625) (lf 16175079625)) (node (lf 2007267) (lf 990879889286758426) (lf 2007267) (lf 2007267)) (lf 1105925))) (node (node (node (lf 1646745) (lf 13825064965) (lf 1646745) (lf 1646745)) (node (lf 12550824083) (lf 1008908577555513402) (lf 12550824083) (lf 12550824083)) (node (lf 1135030266232520908) (lf 138003474776124) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1139548161054703804) (lf 990910677626060856) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 83418980732527781374738436) (lf 1080990363332509798) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 7010555458514021908492) (lf 131407277777095) (lf 131407277777095)) (lf 3440943)) (node (node (lf 12819062935) (lf 15033172012) (lf 12819062935) (lf 12819062935)) (node (lf 13893214411) (lf 9298167939321234718810) (lf 13893214411) (lf 13893214411)) (node (lf 16980517101) (lf 990879888884105236) (lf 16980517101) (lf 16980517101)) (lf 3424613)) (node (node (lf 12416589993) (lf 15301640246) (lf 12416589993) (lf 12416589993)) (node (lf 981902380672499858) (lf 16845553686) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131109) (lf 14765211674) (lf 8121131109) (lf 8121131109)) (lf 126452897726492)))) (node (node (node (node (lf 1335435) (lf 138547391594540) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 131948912214070) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134423) (lf 15235022880) (lf 14430134423) (lf 14430134423)) (node (lf 7986798647) (lf 127554087092256) (lf 7986798647) (lf 7986798647))) (node (node (lf 918813498284261508) (lf 16107044869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772796967) (lf 13690896460) (lf 31339772796967) (lf 31339772796967)) (node (lf 2089179) (lf 1802339) (lf 2089179) (lf 2089179)) (node (lf 3383707) (lf 15571058792) (lf 3383707) (lf 3383707))) (node (node (lf 5972959257) (lf 13690830876) (lf 5972959257) (lf 5972959257)) (node (lf 97926681115941660810297348) (lf 1144026463994544204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803301) (lf 81373390077966) (lf 136905372803301) (lf 136905372803301)) (lf 3195205)) (node (node (lf 2617548835) (lf 1008901980485500974) (lf 2617548835) (lf 2617548835)) (node (lf 14832738445) (lf 1022399588180606988) (lf 14832738445) (lf 14832738445)) (node (lf 17114718439) (lf 990876590483390486) (lf 17114718439) (lf 17114718439)) (lf 3359091))) (node (node (node (lf 319495) (lf 1135002772535476270) (lf 319495) (lf 319495)) (node (lf 96218744414351) (lf 1117019159478976566) (lf 96218744414351) (lf 96218744414351)) (node (lf 103972048137830297584074776) (lf 1130507971215212582) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641238745) (lf 8560118003799113007142) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214731789) (lf 113258758045774) (lf 2214731789) (lf 2214731789)) (node (lf 16711622825) (lf 138552290541646) (lf 16711622825) (lf 16711622825)) (node (lf 1843361) (lf 7969660049559096819724) (lf 1843361) (lf 1843361)) (lf 3277077)) (node (node (lf 50031738707979) (lf 1035945568885194780) (lf 50031738707979) (lf 50031738707979)) (node (lf 127008023044291) (lf 981902372551442516) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 7305757407988951777294) (lf 811083) (lf 811083)) (lf 3440975)) (node (node (lf 88858040197222780681601030) (lf 131953073193006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714383) (lf 16845471756) (lf 16040714383) (lf 16040714383)) (node (lf 958563) (lf 7969840199041750106134) (lf 958563) (lf 958563)) (lf 3416479))) (node (node (node (lf 1187975) (lf 139647037456438) (lf 1187975) (lf 1187975)) (node (lf 97318457376912) (lf 7600977394952135344186) (lf 97318457376912) (lf 97318457376912)) (node (lf 14832853203) (lf 16845766704) (lf 14832853203) (lf 14832853203)) (node (lf 2089211) (lf 990896383437815856) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 1035945571099918422) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029082) (lf 136353804124246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076771388835266596) (lf 6936696424625011425292) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244321)) (node (node (lf 18143888187405) (lf 1144009971319816236) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270279) (lf 1117024657037197396) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 5903651739295679725588) (lf 1941613) (lf 1941613)) (lf 3473755)) (node (node (lf 3825541157) (lf 927843783054671926) (lf 3825541157) (lf 3825541157)) (node (lf 1080987069697327248) (lf 15234924564) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2023651) (lf 91269800181786) (lf 2023651) (lf 2023651)) (lf 9060139036))) (node (node (node (lf 1812045835) (lf 1089620) (lf 1812045835) (lf 1812045835)) (node (lf 12685041829) (lf 8412679170193105797178) (lf 12685041829) (lf 12685041829)) (node (lf 138553297944780) (lf 16845865020) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089087) (lf 990896384243122236) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1144050653720461432) (lf 1237015) (lf 1237015)) (node (lf 69823216672815) (lf 126459138850916) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805189808295) (lf 7305739392490930634764) (lf 135805189808295) (lf 135805189808295)) (lf 3424567)) (node (node (lf 1564827) (lf 16643981356) (lf 1564827) (lf 1564827)) (node (lf 14698504387) (lf 8855464099248444571744) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 91269397528596) (lf 16980484301) (lf 16980484301)) (lf 3408231)) (node (node (lf 3154485291) (lf 16912449590) (lf 3154485291) (lf 3154485291)) (node (lf 12544182333624451366932) (lf 1022420479841370138) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852564565) (lf 6936768493214165762080) (lf 7852564565) (lf 7852564565)) (lf 102263507337260))))) (node (node (node (node (node (lf 548875) (lf 112159112134700) (lf 548875) (lf 548875)) (node (lf 11745452171) (lf 1144026463994478646) (lf 11745452171) (lf 11745452171)) (node (lf 48934106587207) (lf 1022407286104293408) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072821) (lf 96767761055776) (lf 2072821) (lf 2072821))) (node (node (lf 11476770955) (lf 14630469637) (lf 11476770955) (lf 11476770955)) (node (lf 12416491669) (lf 8855419042361449857082) (lf 12416491669) (lf 12416491669)) (node (lf 1843419) (lf 1022425980218163268) (lf 1843419) (lf 1843419)) (node (lf 14093884496544902529086) (lf 118759872987196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893331) (lf 11677319196) (lf 10268893331) (lf 10268893331)) (node (lf 139650796044462) (lf 131956831289446) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243941) (lf 990895281510252556) (lf 62129454243941) (lf 62129454243941)) (lf 3277113)) (node (node (lf 855771900466610318) (lf 1008919572671741996) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1495254455082893324) (lf 9298240000213807661152) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7584210991) (lf 101165002326036) (lf 7584210991) (lf 7584210991)) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 837765197128482862) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 1117010363385823286) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804116066455) (lf 1022420480512458788) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 103365099356196) (lf 17114783975) (lf 17114783975))) (node (node (lf 9961448974183116652550) (lf 16643981319) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34638307680279) (lf 131955086458956) (lf 34638307680279) (lf 34638307680279)) (node (lf 1144037465285902542) (lf 5903597691702104670220) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3293449)) (node (node (lf 14563877015) (lf 15033171996) (lf 14563877015) (lf 14563877015)) (node (lf 8412634141899923931268) (lf 1144027563506171982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063176) (lf 6493974567954688507918) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227975)) (node (node (lf 8338730055520019054755) (lf 1144009971319881774) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 1022413881831981068) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 990879889018322966) (lf 1974385) (lf 1974385)) (lf 3252619))) (node (node (node (lf 1630343) (lf 1105974) (lf 1630343) (lf 1630343)) (node (lf 8781442908838841073806) (lf 113262180548666) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1008925627905540248) (lf 1044959919260631078) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521933496) (lf 103365233573926) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879456911) (lf 119855827861588) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550665754) (lf 15301640276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827491) (lf 7969669056758351577100) (lf 827491) (lf 827491)) (lf 3277079)) (node (node (lf 12550627467) (lf 1080987063388209180) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489772093574) (lf 1035951066443415636) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 104463134605326) (lf 1941731) (lf 1941731)) (lf 3473749)) (node (node (lf 783718705347707014) (lf 8265069182209072152622) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893214353) (lf 1022425976594284558) (lf 13893214353) (lf 13893214353)) (node (lf 974899) (lf 108861718052886) (lf 974899) (lf 974899)) (lf 3359103))) (node (node (node (lf 1253509) (lf 102263507550266) (lf 1253509) (lf 1253509)) (node (lf 131953274978448) (lf 7896134307331279798330) (lf 131953274978448) (lf 131953274978448)) (node (lf 14698504347) (lf 1044959920468590648) (lf 14698504347) (lf 14698504347)) (node (lf 14020088513050675347516) (lf 118759067680816) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013723795) (lf 1117015860944044039) (lf 12013723795) (lf 12013723795)) (node (lf 33539064438813) (lf 126458467762266) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003056068993060733092) (lf 90169349013516) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211559)) (node (node (lf 12819112091) (lf 1008908577555300396) (lf 12819112091) (lf 12819112091)) (node (lf 1777865) (lf 9150566962934502342742) (lf 1777865) (lf 1777865)) (node (lf 8389501029) (lf 84672327663636) (lf 8389501029) (lf 8389501029)) (lf 3408225)) (node (node (lf 11342766245) (lf 1135009369000722486) (lf 11342766245) (lf 11342766245)) (node (lf 6107603027) (lf 1022418280549646358) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 990893083426488346) (lf 2056371) (lf 2056371)) (lf 112159246352412)))) (node (node (node (node (lf 1138821) (lf 9060384812) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 1008919572671742006) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511405016791359471638) (lf 1022420480244023328) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 7010609512704666730528) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624369291) (lf 15033491552) (lf 13624369291) (lf 13624369291)) (node (lf 846777896962130068) (lf 8855446063959214129210) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 17114603727) (lf 1044959921408114758) (lf 17114603727) (lf 17114603727)) (node (lf 1148555360443678910) (lf 118760007204926) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214797335) (lf 5637586972) (lf 2214797335) (lf 2214797335)) (node (lf 14161584323) (lf 136355548954736) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738601) (lf 990899679556829196) (lf 66527500738601) (lf 66527500738601)) (lf 3440955)) (node (node (lf 1297054836503805968) (lf 123151745450028) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14832738507) (lf 9372026978707803340900) (lf 14832738507) (lf 14832738507)) (node (lf 8523735119) (lf 990896381558767636) (lf 8523735119) (lf 8523735119)) (lf 3539307))) (node (node (node (lf 565253) (lf 11678048302) (lf 565253) (lf 565253)) (node (lf 97318524510351) (lf 1135026961187029046) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526426882133) (lf 15235055652) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 118758262374436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745222795) (lf 17046683653) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 117661569302606) (lf 66524279136297) (lf 66524279136297)) (node (lf 23623114784) (lf 5682263784414951669772) (lf 23623114784) (lf 23623114784)) (lf 3162383)) (node (node (lf 12416458905) (lf 16643981340) (lf 12416458905) (lf 12416458905)) (node (lf 1630279) (lf 8855419053356566134862) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 90169483231246) (lf 909421) (lf 909421)) (lf 3375437)) (node (node (lf 10773348921001831055364) (lf 113261375242286) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893198023) (lf 1022425976460066828) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 8560081966206000955414) (lf 16175194345) (lf 16175194345)) (lf 3449251))) (node (node (node (lf 598023) (lf 117656804573238) (lf 598023) (lf 598023)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (node (lf 1117015867454455960) (lf 1022420481317765168) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121530463204868280) (lf 118758396592166) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1187981) (lf 126452897726548) (lf 1187981) (lf 1187981)) (node (lf 105016045559979) (lf 16912449620) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859779) (lf 6125012663782550487052) (lf 1859779) (lf 1859779)) (lf 3195163)) (node (node (lf 981886983751221386) (lf 1080990361923141660) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973286983) (lf 1035953265466703956) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 118756785979406) (lf 2056431) (lf 2056431)) (lf 3424599)) (node (node (lf 1035923583015338118) (lf 9371909855430677545006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174915785) (lf 1022401787740766228) (lf 16174915785) (lf 16174915785)) (node (lf 111830139851395718072385586) (lf 6125039693076896153626) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3473791))) (node (node (node (lf 1384593) (lf 1135009369605242938) (lf 1384593) (lf 1384593)) (node (lf 1466531) (lf 9150512904345811009594) (lf 1466531) (lf 1466531)) (node (lf 139103322218715) (lf 1130512370738184252) (lf 139103322218715) (lf 139103322218715)) (node (lf 1711436585663037500) (lf 7969840217733447778360) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 7748434236364146507923) (lf 1117018059967332359) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1423171021246398492) (lf 139652607492186) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 108203214782563847118798918) (lf 990883186882166796) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375405)) (node (node (lf 12819112079) (lf 688172) (lf 12819112079) (lf 12819112079)) (node (lf 5302231115) (lf 9371954913417183887446) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 6936696429023057936404) (lf 8389500973) (lf 8389500973)) (lf 3514795)) (node (node (lf 11879653541) (lf 14362001462) (lf 11879653541) (lf 11879653541)) (node (lf 14430134419) (lf 1022435872735952918) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 103364428267546) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 117656804573212)))) (node (node (node (node (lf 1138823) (lf 125353251864620) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 1144027563506122806) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564384919) (lf 1022435873407041568) (lf 14564384919) (lf 14564384919)) (node (lf 8523800663) (lf 107762877497376) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000833945388945089052676) (lf 15435874309) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098981675118133396) (lf 9372026955618059157562) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1794263) (lf 14496325720) (lf 1794263) (lf 1794263)) (node (lf 3416479) (lf 14765572166) (lf 3416479) (lf 3416479))) (node (node (lf 3825410069) (lf 136347495350300) (lf 3825410069) (lf 3825410069)) (node (lf 55531042086981) (lf 139654620758136) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835916005) (lf 14765096972) (lf 136904835916005) (lf 136904835916005)) (lf 3309885)) (node (node (lf 15100813457) (lf 1035951066443415596) (lf 15100813457) (lf 15100813457)) (node (lf 15906480325) (lf 9372063008604333998182) (lf 15906480325) (lf 15906480325)) (node (lf 17114734831) (lf 118757188632596) (lf 17114734831) (lf 17114734831)) (lf 3441009))) (node (node (node (lf 1613957) (lf 963865986829303854) (lf 1613957) (lf 1613957)) (node (lf 131404458762415) (lf 1144037459110920246) (lf 131404458762415) (lf 131404458762415)) (node (lf 66526426865737) (lf 1022420480646676518) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456473) (lf 990888686185218086) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1140973581) (lf 1035940073407561804) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289750265880) (lf 126457662455886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101304993) (lf 6936642381429482881036) (lf 15101304993) (lf 15101304993)) (lf 3293455)) (node (node (lf 1269787) (lf 117653516222492) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 9298167932724164952142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 990888684574605326) (lf 909411) (lf 909411)) (lf 3490125)) (node (node (lf 30239724216359) (lf 123156980039726) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893165199) (lf 124809334849548) (lf 13893165199) (lf 13893165199)) (node (lf 16175145137) (lf 990893083158052886) (lf 16175145137) (lf 16175145137)) (lf 3219847))) (node (node (node (lf 598057) (lf 131950321729590) (lf 598057) (lf 598057)) (node (lf 11216124826914660876304) (lf 136351925076026) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1558312547386998810) (lf 11811971120) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1007707) (lf 7305757426680649449520) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 139646903238740) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 125358687682646) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076773038304280644) (lf 84671790792716) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522845)) (node (node (lf 15944730714125) (lf 1135043453861691420) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047159881) (lf 1080990361923141716) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 6789077440436839301140) (lf 2056363) (lf 2056363)) (lf 3359067)) (node (node (lf 3825541159) (lf 9371954891426951331886) (lf 3825541159) (lf 3825541159)) (node (lf 16175079569) (lf 1022421578950361108) (lf 16175079569) (lf 16175079569)) (node (lf 2007251) (lf 87971265249306) (lf 2007251) (lf 2007251)) (lf 136348368306183))) (node (node (node (lf 1646761) (lf 13825515598) (lf 1646761) (lf 1646761)) (node (lf 12685090995) (lf 1144016568389894202) (lf 12685090995) (lf 12685090995)) (node (lf 123160135155916) (lf 1130531062436134972) (lf 123160135155916) (lf 123160135155916)) (node (lf 1139548161054572732) (lf 118759604551736) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10182981044251920580612) (lf 1135033558861054054) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576148527) (lf 136354475212896) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805324288167) (lf 990888684440387596) (lf 135805324288167) (lf 135805324288167)) (lf 3457327)) (node (node (lf 1269911) (lf 15301640236) (lf 1269911) (lf 1269911)) (node (lf 13758980291) (lf 8486529214475047567450) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 87970862596116) (lf 16175177933) (lf 16175177933)) (lf 3457381)) (node (node (lf 15637815465) (lf 15435874358) (lf 15637815465) (lf 15637815465)) (node (lf 48933972369477) (lf 1022405086678351898) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131093) (lf 7969741125347505913888) (lf 8121131093) (lf 8121131093)) (lf 136348502523932)))) (node (node (node (node (lf 1597579) (lf 138547525812268) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 139646433132598) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 16845635616) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 7010510435711887654948) (lf 7986667575) (lf 7986667575))) (node (node (lf 112159649513604) (lf 16107217008) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339772796951) (lf 117661435084876) (lf 31339772796951) (lf 31339772796951)) (node (lf 17114521807) (lf 1859804) (lf 17114521807) (lf 17114521807)) (lf 3178761)) (node (node (lf 5973155865) (lf 13825064988) (lf 5973155865) (lf 5973155865)) (node (lf 97926681115943860034904068) (lf 8486466156383682871372) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 132506789388489) (lf 7305586271203111387150) (lf 132506789388489) (lf 132506789388489)) (lf 3260741)) (node (node (lf 11208532131) (lf 1035923578652377134) (lf 11208532131) (lf 11208532131)) (node (lf 15906480269) (lf 1022401787203895308) (lf 15906480269) (lf 15906480269)) (node (lf 16040911055) (lf 84672461881366) (lf 16040911055) (lf 16040911055)) (lf 3391859))) (node (node (node (lf 581639) (lf 1144009971790233646) (lf 581639) (lf 581639)) (node (lf 131404458746023) (lf 1135033558256894006) (lf 131404458746023) (lf 131404458746023)) (node (lf 136904298930391) (lf 1022424878693253158) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238713) (lf 101166210285606) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3288473613) (lf 1035941173053407310) (lf 3288473613) (lf 3288473613)) (node (lf 16711622809) (lf 139651802185806) (lf 16711622809) (lf 16711622809)) (node (lf 15101305049) (lf 990873291277369356) (lf 15101305049) (lf 15101305049)) (lf 3326229)) (node (node (lf 10404224881745549475850) (lf 1117010363385823260) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 127008023109831) (lf 1117010363385823316) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 7969840194643703595022) (lf 811051) (lf 811051)) (lf 3457359)) (node (node (lf 88859811084653856798556166) (lf 136351119769646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 1022399588314824718) (lf 13893198023) (lf 13893198023)) (node (lf 958547) (lf 990895282181341206) (lf 958547) (lf 958547)) (lf 3441021))) (node (node (node (lf 1253511) (lf 12482723845) (lf 1253511) (lf 1253511)) (node (lf 131953275027624) (lf 7896125300132025040954) (lf 131953275027624) (lf 131953275027624)) (node (lf 14832853195) (lf 1022420481854636088) (lf 14832853195) (lf 14832853195)) (node (lf 2056411) (lf 104465416306736) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 1117010363385823239) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 138552827412566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307766132933) (lf 7010483400919983849484) (lf 130307766132933) (lf 130307766132933)) (lf 3277089)) (node (node (lf 33537319477269) (lf 442412) (lf 33537319477269) (lf 33537319477269)) (node (lf 15638012103) (lf 1144050653250650196) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 6125012668180596998164) (lf 7584194661) (lf 7584194661)) (lf 3490139)) (node (node (lf 7046766629) (lf 963872580610506806) (lf 7046766629) (lf 7046766629)) (node (lf 1080987069697294480) (lf 1022401787874983958) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023635) (lf 7969786158045244817434) (lf 2023635) (lf 2023635)) (lf 102263507337244))) (node (node (node (lf 1812062219) (lf 1106004) (lf 1812062219) (lf 1812062219)) (node (lf 12685041813) (lf 8855401027962940342330) (lf 12685041813) (lf 12685041813)) (node (lf 138553499295948) (lf 972881979761164350) (lf 138553499295948) (lf 138553499295948)) (node (lf 1720444884832141422) (lf 104466221613116) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10256632912558071889926) (lf 1144052852743716988) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819325103) (lf 131956697071716) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 7969822179145682452492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473719)) (node (node (lf 12819030159) (lf 16912449580) (lf 12819030159) (lf 12819030159)) (node (lf 14698504331) (lf 9298185957018279116896) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 6936768486617095995412) (lf 1957999) (lf 1957999)) (lf 3424615)) (node (node (lf 3959791659) (lf 17046683702) (lf 3959791659) (lf 3959791659)) (node (lf 12544308436063486623764) (lf 1022435873004388378) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980582645) (lf 7010555469509138186272) (lf 16980582645) (lf 16980582645)) (lf 102263641554988))))))
set_option maxRecDepth 524288 in
private def p25987 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e4c3884c8b8c36102c79684ee98ef1edc3554c6f854a3c5261ec2f913f923e661c8fc50bc6176c2a785d30b72191c7dd81f501aa30f463b80791df6011c2808c6f11f130f661e8c77806a00dc6528c3109aa322a61ec0d50ba6176c3238fbb187931be6528c4b09da324a61ec54f0bc6176c77d850103ea01e432e86510cc222cc431889b0b12185461e8fb1100a0bd40ff82e9108e3b547934c3d8cba22cc3308863105e0bec1838847037630f261ccfc50bc6176c2a786610ba63ecc7de8fbf0a3a16e4271864703ea035401b80791df6011c28088ad10c6226c61c82e9100930e663b8c3909da31ba7e2c5db0ba6148c7e1c3670c893f0606980789f7f3ecc63e8fbf0cc229427dfcb0305d624a27decfb30bce176c2e982bf0c9204b41494fbb8bb6174c32281330c8d3ee635587b70d8511d623a8ca09f6f197c32e84a69f6b197c23c4fb38cc20bca7d8c5570a9e3bec03c88f380820932372c039005201ec05b80a7035e1acc3d386e491e323c447980789f5f032403c4fad826601e23afc61707d211543af876f0e261f44164853b0d0d3eae581856f12ed3ea62cd82489f4f044408f840c9f4b3aac2fd85330cc9116e1648fa108b53e8e13a82731ead3da632e85a31ed13e8638a871b0ec13e7e32e86270b3a1a3a7cec65905f23daa768ced10ead3df67be868e8e9f1ebc3a74f9b826607d47ccc0d500f13b8e32c813b1dc53e5e38d87149f2b1bfc7c9c79b0f013c9e32c82f91e4d3e4619f84fe9f1f1f1c38586818caa1a042e382c49f1b3b5c3dc4f8b87d2114a7c4c0d507c23e1e03b82668e631cc47c2c7bd0ecd1ce63e487389e5f13247974f83842e33d27c0c6150b1219fa7b2c5530bd211aa7acc33309dd3d3e3b68f4e9e8715c47a14ea381260c5c1c4478986ca01e23acc7590f123d92750c6611d420b84751827304ea3d62366c7b50d993dfe36f86a58d4a0162750c6610ab208241058ea08e0b1e9c38247098ec61c22377c3e908191a7634e86ee9e533ca433f4f7d8bc20b6a7bdc5830cfd3de63c585428d2f1a5c3dd4f298cae1f1c3e5869d0d2e1ee43ac8f290a6619aa79fc65706e215b479f4f77840a156a7bac7c90ead3d3e32b845708aa14e47a746858caa1a120a6c661041605341704f738b1e1a127b5c6190d051db632987c70f961a7434b87b90eb23daa34dc69b0ed93c4e02c8f1305753dae22b84550a6616fc33244498b06186433f44458ade3dac33f4263888a01d4224425f84c601bc12f4f718b22195430c82fd0d013dbe32a86651e6a3db632a86150b121a02337c5fb0cdd3dae79a866a9ed30c043474f67899a13440e44f6588a617242a147878d3a1e1c2a14f638cda150c3dc87c90f0d3d8634d875e9ebf19547ae86651d7b1ee434e87570f8e3af27aec3730b1e19542dd85bf0cfe0f742294f5b8f7a1d627acc37f06fa009a7abc37b06ee009a7aac67f07bb0f743ac4f538a0e13c27a8cf330f993d3e2e2867e9e9b133c26880269e97185c33f4f498f821cd63cd87349e8f11cc2be86789e8b15947a1c36f01260e1a7a0c5ab0f761ef43ca47939d4a1e4a79fc7cb0d2e1d643e3869d0f7219942df84529e7b160c79dc6550d013ce6058820505fe092279bc20504913cd678d87c69e671ebc3bf4f31840208a2797c33309e53cb63c0879b0ea13cae2a1875d0f361e2a764cec90d0d3ca632b84530b7e19a2793c26b05893c96100826b05993c8e1f2840a8cff195433f4f2188a63c7e1c387570f921cba78ec7571e371f243dc46f78f361bda78cc1c70b42072a78bc045038e16847754f1585720164789c7070d4b1e443524299861a0d0a147c28f0bb20a62788c0d103313c3e35d8f0d8f6e1b6a785c0bd031d038e07280e30bdd3c2613682da8137166c050809b0aee0224103855a9e0f104420a85ee9e0b00cc09580789de713e41af8ef29e07067c0d943bf877e0c441a04f0186b60ecc1a34eff8b3e3bf61ba855a9de701147794efb808a07ac03c4ef983c20aca77bc4670ab53bd6038806f00ba3bce0e580250689106e210841b0bdd3bc61ad83b307bd3bbe018809a9ddb1ef43be46e38f6e1b8a774c0451dd13bae0f38045033e072a774c1cb002601e2391c7b50e453b9e34e87b90cd93b96329870b0e261a7434d87b90ebe115422b85bf0a6619b2771c2cb0b9a1162770c65b0af2181433a4edf86d201e2399c7330cda1ee434e870b0f3a0b1429f85ce8e6714c429a85cf058a1bc63d087af0e1d1a6618b85fd0126131c26e87750d321bc4399821d843a15041c44edd80da111a76dc7370a861a6c3c64ed987ca10b42054ed78f921c2a76aceb70d013b4e75c84aa9da31f243b243dd8d2e1f2a1ecc3d900e20f72767c36f070d3b3632a870d0e261a5c34d87cb0ebe19fc29c8456843b15c410e4ecb8caa0bec2c882010d0a3b2675b82c89d8f15f423b4ec584da0a5a761c42d09553b0626584e29d7f197c1bc846a9d7b19542c783730cfe17142294ebb86c6191275ccea50ec93ade3e58eb58f7a1c3210ec09304393ace32a87570eb21a7434b87b90f961994297867e9d6310d431a4eaf8a861f2c3de87889d5b09ac1654eab8cae3aa61f384529d4f0c341ac860106513a963e487c69d4711ac2f682e09d4311ac1f883f3004d3a7e1b78333075114a6036807304cd149e29380770a51) (q (ReplayFast.packedGroup 6 0x16042648f529d5319547b942c58cb20b12166c65905990b1e32c82c68597196416546658ca61992335c6530cd5115e32b845688a7195c22944558cae115222cc65708b1136626384d889b7131c26d44dd898e1372188c047062121be267886e8eaf19743ab478b8cba1e2a3bfc4cd0efd11d632d84749d4f079c78b4e49808a3c6214cc0470531387e2d28f389ba3196c7a34dcf8b1e3d2a6c7c6611e110efe02383be9ad3079c7814d4783da3bca673c0851ddd071e02281c6839701140e541cf808a073a1a2c04706890d2602383488687011c1a14341808e0d021a3c047068d1a3e32e868e839b01140e641b3806a06ca171c66105c511ae32f846a8cef196c33b409f8062027a0d3c4d1034d0c4e267831281f700cc07d40b3808202ca281c4cd0a05042e021810a813b00c404e40a180620282272c4cb09c9139e26584e68a03133428044ff899a13fa193c037064d0c9601b8324865700dc1954329806e0ca2196c03706590b6e33082da85bb198416e42df8cc20b7a170c66105c113a626584e88cf7196c33d46798cb619e233ac65b0ce919ce32d86728a9f15cc2a74cdd8cbe3d9266cc0451ecd334601b8ea6842308541088ce6994b2c444e0825112fd31ae2f780ef18d5326e2aa820b041217bc649c3ed07de009a635c5550aa602447a643af876212d41ed4311875e0c441a14c398baa17743224c31808201141234bd78c0214743224bbd8c4a166426685191f2123fe6a382231c99138e3008ebb09c5193e6f2815319f5193632685d10c9d23de6858d8f02ba3852460c131033121be1ae8363062520f60a8815d19a9207609381250c911fe63fd87f905ee1ff23c0c4c90b1a18743c0481990321fec3fc87fd0992163430e81bb040220723ddcf850f751e060dd84f08e17194c460469d8d3a1c2a336c5f90ace199e329866688d3133447b405b9156194c01b854f08ea016c44988030ace17e4422846910c207fc174866d0eae22c441e8f268eaf18843c5466d84d6200c17481ff006e153c44985f90ace194c17a886e88d3180c01b854f112617e42b3859b0ca6019c032806900d60814136875905ca19b43dc87c90eae0bfc17181370296222446288830c4a11a4266877d9dd205ec12644698ab604dc2f7877d08d222223bec55b0bde0db41f184588e1b18847b446f38f361bca279c3731d55016e02d806909e63d9c2668065006200d44158899108a097440181bb18662e941098c208d0f055c5fb44f3915600dc2a7803300b6004c01a806908ea13cc33e8687112620ac43084c70b22080417d81c7108a0c1c47b861904d622640dd8e491c3e1354278877d0f021ef43cd870d0dfe3c9c15582e5055a0a3a343c4f30ca600dc2a788931056159c2fc85910eb22114172861905fa1a1a3acc033006a180c76244f38ca600dc2a7805b002601a40e388f711fe224c41588b110c2211444c84c70ace08042c6861d0376128c252849d110621dc444833306e61d6477684f291ff016c0348013038e23dc32980370a9e00cc01a8893105622c444c84c70ace17e431085970f161634301826d052e0b9416788030ab607f41b68f628f8f1b3409f46878cda1ee43e487c70d0d19a6329866891f3373c66c81571ad123de28c86230efd23966bb88d799ca055c6eb48d58a3223362ca85b8918b0fa422a48c18cce22ee78d8f8e8e7f1e6c39f48b9916a33740ab8dd0916b05440ae8cd090df0b1441ecee70e1520965eb8bad02ba3042410c65904020bdc162481d89e2329416248138dee1c42378c6f10b9d20360e98c469017209402c4807845e08d4171478b8b2e1a3a3bfc5950a011cf630b8f228a9f132c2a746518efe1ebc39e454f8c021474271447588ea23e428c85051872197c32e86510aae153c33085b70f160f14403880b116a2082405c5670cbe22d44058f5f1025201e26388e511fe21bc47b881d118207fc30a85890ad60dcc3ac87bd0e761df43e583ab09e21a1c0518227036a091c41e478b8a32131c32f865d0ca219844038569101a239447f886f11ee20741b881ff0b12150c3c5879b0eba3aa446a480d8ad21414263865f0cba194433085f918d6203245ac031006a22d23bbc79b0eed22d662e8c3104262ef2403c8bb116e219445c88070c2a16241748444901b219c40688b511ae233446282e903fe16241b88f6298d717e42b38033006a131c32885e70ba60c5c26b87750f5e1efc33682e5052d1a8e3d386a300b12fd60928078839308c40e447b58ea61b063da86c08f3f3e4c3ae46f98f7a1e7c2e7447591f23f1463585db0ba611d432485b70a4a2fd415f807884ab016435187a70df20952625ced50d892fd664d8c5d0bca176c2ab854f00860104022804717ea2f346258247192610a41118409106d1d563aa86bb8f6e1aea635c3d71e19209663b86a088eb16dc28c85250b4e190c23a805d016a033c1eb80c9079a3edc41284131925209601f8c6b18ba2ef45e681e100f6209410f8223039a312a412c255014e1bec3b186b688eb190c2db85250972197c23a83c51f76153c0208557008a091c0218c6b18ba2fd45e68c4b054a088c4124fbd81b204027ddc65f0cba01e422184a69e1b0f4c32f84748d573c343554fb187ae01e237ec7af0df91e863d787a10b9d3c5636c86af8f6a1aba76ac7a70db930f661e8a58994b) (ReplayFast.packedGroup 6 0x1bc1ef50cb81a209940398198a193032c46050c781f6113c862c60301c53d062b08f40a1870d4435150c187220e7c2ad50bf83ba00b401d81110d4942f6075808505a6053a85dc0eb0bdd42e606c80f4a16f12fc22341e783ce071a85ac419021542ce07080faa163138419450af8766108c1a050ad810a0272358cc770d6142ae079906f02011b4606e814102021b1436850a988260d02340cea51dae1a02853c78f0e221f3c34050a58b86172c851cf3b21433adc1624f419e82199284fc1f103651e2601b8788a13b1dd4319509b8c2210cc20550998d521ea284bc26b0e65171e2e382c4a12b037407f509380fe02a2848c12b052d423e6468c4309da3252846c49b08f11d8e35087630a25422e03a80770581420e0379082a1130fa41f28b42a10f0494160508581de009a841c06d0581420603a82c09d3f0d6474f507f8eea1f3283ec235018e097283dc5f91edd41e617690778ade19aa83ac5fb204941ce1f283fea0e3032c050506f8d761b0a836c0c3014141ae2c88f3aa0d3181c178826d0cea152c170506784da0b8a832c69b0959418e0ef86a4a0c30c041028f690bc20b8a82fc5f30cd141761768f658bf63d9216fc2dd05be17842a8868ea0b715a48155059840a0b8a82bc371071141562c889d4a0a73dd436950518c1a1a0a827c5ff0c89413630b8682a09715b433550498b8a14e422950478fa21f0c34286830a5e41162dd86649fbb10ac7ee50438c3227e2820c06d01f540fe0498388a07b17f437c459f8b3e18ac19f84fea0771a0c29d85c7059940e67548a6ca06f17ec33450358c0e19d2819c5ff0c9140c630787a0a05f170429a82caa05b0f9c22a502b862e1372814c26d1936363a813c2d30bdd40963328f350d05408e175813b1dc9408631585eea03f15ec80ec6091d81406e29e8452a0331d0c3a650178106009a80ac56f0cc91d7e09d875ea02710bc1fd4f678ada3d9a808c26d05c1403e7a887809f2b3e54155500d8c323f7a805c26d05b940263b68682a00f082c16f50058a0a1402801c6a90f713dfe7bf818ea00301cc2274fff84d60b1a772cee5058d3ff60f581cc9ff73c7422b4ff9825e0b027fbc06d07c13fd613682929f8b0f947e24ff385e219ea7f8c5a50ab53fbe13685ee9fdb1f2c34b86649fd7159c2fc86649fd3021c7774fdf87ce3f7a7f3c5fb0c2e10b47f284ac9d673acc22985330a72199479a867e9fbf17ec7b18eb308a61f2c7ef4fe58ece1d9434b8ea51fc71994297867e9fc33a942298fdf8a7219fa7eec5050c890cbe282832f09fd3f6e7b084549fb33cd43334fd78cce3f563a487c29fa70c341a04fd18e6a1d1a290c5f30c223e3c2178eab065e1d6c29084fe9f9f17d41f4842f1dcd3f362398f388e4b1c9438e831a9f9707b40e34fc99eb6114a7e3c3190e3201627e2c42f08153efe2bc86050ce53ef63b787a88a431dd4282863089c7148427143238af60c8c7604fbb840a09327a3c5791e8d3b9e18b8ee69f6f17fc779836b0c913e960fc852a9f230924125820303953e3e1f4842f1d563e2e205874f0eb53e1629986668df71bec3504f7d83b21a8a7bcc20505b53dce2848ed58ad23b52773cee710313dae3e58f5b10313d9e78e86669ecb15bc3334f639eb61a5c3e44f598af23b027a9c6c10d293d1e3028ec09e7315f43394f2588ee19ca790c56d0cc93c6e2be84710ce53c6678e86689e2f3c743324f0d8afa19d2784c43509553c0e1f48f0186e2114a779c5ff0c8d3bb60fb852a9dd30dcc2294ee787f61d143ad4ee38bee10d431842578d421bec12b4ed5862e135a756c20105993a7e1868344991710bc318481986e23aaa3fcc7f91031116e32c845a918b195c79047338ca61cca45ac4c9191511163298444900f0dc4771475f8cb21d7a3e4c6531f49026e018809a89c7132c27147bd8c363d623dbc65d1ef91ebe0238f008d3315c434c47ad8b163a7a1d7c38f075d1e9e33088068f4b057c45a47a380763ef20e4c04503911e7632a88c48f37195c7c5479985ee3c923c8c6551ed51e0e06682668593196416444d7898e135a079c02b01e513be26484ee835b00b40d641af805a06ba0d5c02d03550c6e017831a863300bc18c431d805e0c7204cc029013102560148094812f00a404b41038076040a080c03b0201041601d810481ff00ec07f40f7805603da053c039014d02a601c80a8815700e405541bf807a06fa0e0c03d038106f601e81bc863f00bc18f41c3807a070a07ac02b01e91dee32c8eac866f00fc19b4339807e0ce219ac03f06691a0e32a868289e3132427847438f7a1d0a3b9c7bd0ee51aa63e486a88edf1f243bd46938f221a4a38fc7910e3d1bae3c886ea8d5b1e4435646b58f221ad2394c7910e511c9e3d387828dd31e9c37446c58f4e1b1238dc7a70e4d1b5e38d86d68e931dbc3a447378ede1cda3c7c79b1ef11e163cd87988eeb1ebc3d647458f5e1d12390c7af0ee91c6638c87208e5b1c6439647638ec61e1238bc7630e2d1bee3b186fa8ddb1d8c37646918f6e1a4238ec7b70e391b3e3db86ce8b9f1e942e7478d8f46173a354c79d0b9d150e3c785428d4f1e342a140598d520162350c6a700b11a7e35080588d2b1a7c02c400d8d2a0032349c69300191a46348800c9d930bec2c886550276080476447158e2a1c6c3e98f3a9d77))) (q (q (ReplayFast.packedGroup 6 0xc40658078845f08bc11c855aa2d710240805169842602628b3c06d00ea0f7c2bb83da83831bb40e05063805a044c01d835720c545960ee82a30565458e09680fa9dbb01c476e516186b20f047e94edf81aa3b7a8afc02f06a61a928aec361072a0c928adc07f014d1e963d28caf02aa32da8a6d14d02c205545cf515988122fc2641c417088d31be24b844697d703ec143812d0c952eb66418bad18c230ec5f581e5005202f408d8c6ea2af293c8aac2f913e5454e5e88119182d2d3e2858b4ea277043406c80fe985b142c57e480da276203461641ab801206aa5ecc11d022a2f628a8c6a50d7a03d28a7c6db031d45365fe81531755452e05e807d01294526096844ea28f03ec14950d380ea434a8a2c3630651037e09080df01f5450e0948198a28305c4126513f8bd617541485081899a132c0fc90810a5944f61ce809ca1234244160513b83be07646104bd597aa057c0aa8bce97ab2f540a88bfca27304ac859513787420caa62acc55175605745ea4c5582be315289ac01700ba0272899c1f5058143f604180b298ab05845cd441386ba104a5e4c5b71f49252e4a58ca296b3311c62a822317912d4e5a9850716b1437608087b508712c262838b0892a3142c28689489297252c4a850b5923a248418b89288b6716cc36c5001896619227e1c36118c53bd626684cb06d63bd2453ca4f114e2bea77ad0010a59304e26a8c12929713344a5850b12553a7e08781009aa700fc01d8bec9a9717742f484cd099e10a41d98342929f328c64c862f18d1252e26584cd129e14244a54d498596351e2a084589a5f32241fc8c989a3b0fa422a4c638996133c1944413899a133c2098344979b07e42dc4955854a2f824a8c4cb099a0c7e4a689550a0e254202cc0590e320c7a477c361019e0e641f048e79d6a0b1a46fd0fd1f01236e26584cd00c6018429548d3976e05745ed48cb984a135463146fb819e4372129c6fb04a5229e2668af3136e27cc17d81bb18751f5e06783da829317742ea83691f8505160a481451e99144626584cd09fb01d4039852a889701bc0cc44278ec23e5c163441f86e6115a1dfc3690b6e0cee06a83de8327181433d40e98b06183479d404b8076012c69040e78a8a152c124404f824e42d2026c30d0651012e01f8d4b0846012c01e8d33007e352c6a38d53009a353c027807500ee0d640858d4901be347430183f911a618bc1608d3a809f01346a7803f1a9600f46998d471aa6013c0858121024a347469d864d0c5e234c46f83f9085a352447384911fa5013e025802301be34743018609065235241fc88d3119618bc26a8d3b051234ba026c03f1a96012c093835d0c06112a025c03d1a6600fc6a58bcd1796012c093841906ba042c01180e709fa0d12025c03d1a66012c0f581ed0c9a34ec6a7804f1aa5012e5e58bcd007e352c01e8d33009634b409180e91a760134085802101ce13f40e5404d807a34cc091803f1a962f345e5804d034a072c27d82c081d3012c6968123007a34cc01f8d4b179a2f2c074842302163bd427e80e681d3012c6968123007a34cc01f8d4b179a2f2c07481cb00420694026810a81d3353c01e8d33007e352c0218bcd179613e427e84fb1aa6039c317810b0fae0cec03c404d883e109c2f7404b809a012a027c62f114d013601f84231a95012e6a7803d1a6600fc6a588db09d613e427e84fb1aa62f2c5e680e7077e00fc6a580490096013c02680e91a7618bc469810b00ea048468e819307f21b746a48727061a1444269832881d3049407448db9a9e00f4699803f1a963a7c6a491331dd6351c69784e71aa6135446588db085e23ba899cd472266049432651338216351c010864d226307ac0e550af81be048408544fb89f213f432243bf807a34cc01f8d4b179a2f2c254835b076642bc21183bf068e008c01284f909f6042c039806d038e3bc41ed85770b7208ac2da509b87d2426a897c27304120b6a7e5c5031f9613fa26bc5f509ad43fe21a860d21fe12b22dac5b50b62156a896c0d1118144ae30c8f3aa22311a446a81e9222144a60be82e0a24f15d4892c2f12069448e3d48634a2433d843e88dce9ecf3d9c781511f9fb219fa3dec4c90f794476332911b9e3a3ba2768ced11e1144662ff8f1a8edf1dbc3dc446588ca3a8288bc50d0c613bfe2668efea22b3a947c047738ee61362889c1ef04b93ef63188fbd09dd444606a825ca21f3cec29d82c48f2f1dd43cb43f581da0fd23bcc7770eb91cde39b8778a21b145c325510b8666373c3e7873f0751442677491079ec21f0c335510584da3b14148812b01f5440e2b0866b05da256a84ed09d0f99135e28684d68ee71dcc3d5510185d619aa87fceb90cfd1e4e3c9867ea053198481450fd8f2616a287dc5fb0cc943e631e86370bdd43de11381bca1eb02e40c740e98216039e07480e70bdd43ce1fc90f181b203da1d1c3a30726156a877c27304120b82876c34d061603d48688318a1d704a407d50e989da06fa2d9c6c101fd137e26f8397064d16be2d985af0ab5439e06d815101e9439630484e88d971cb436550e387f20c2c18c50e186d20d9c03b80750582437e3018644a1bb0e741f050db819e0f7a86cc0ff001206f286bc12f0331432e2d390caa1ab0d7c1a350cf8262433c869c0710331434638c86bea19f04c422650cd80ee) (ReplayFast.packedGroup 6 0x156a196c361065949ee7a98100a4f3420c0cc526b885e49aa91cc4f5247133360b18ccc9da33b44279527786023de293ac59d09fd49ce3c2876aa4e318142bc84e8a4df00dc01a84e8a4db14142cf4ee787ce3b9a916c3e5245949ae199840aa4d31cd41c152678992162c1b9878ea06313248185265885e498e6459259a4b20fea930c087013d1cce13585fb0e65489691282caa00b17ec32983e52009497e29f85cb05891cce1f28732a4bb055c671525b862e46ea92cc505062a3b0292bc26d100d495631184fea4a717642f0864a8e67187c39944d7827648a21fbc63107ee135a928c15107fd1bae02280470a0506f60de86eb0d8d425e309909689e31604285860f09e1493e015802f080118ce285860f0c6540162649004a49b081c1018026a4970a2414a524981e20ffa191c6090645491e39b90568f1b0fec3a4878ca48b13242c5878ea4873e84164524187d617ba645c5f7191548fe22c8541059148262fb9208a0270f9480952318bee48c291ec085029d48ee09d92129a933dd476b8d4899171844645523981da053a829d21320a6059291bc55f0a1a16a291ad1e9242548ce38784590a7a1e82802c61b0f411bde37b8785045216ac0da9004a463132430791fca45f16743138500a45b10bc1ff522b8cb21d6c3b087a11f2e14fc166522987ce485a913c203038a069a912c5cb0f1d086e04985710435488e039806d04b948861b78388a43f362c683815d1c2148762b8878ea43707d412e521982c6384290bc37308b148562c285aca0b30c0482c52118bfa0c5c908921387ce0dc422c52118ef21372907c0cd0141483628b86230a01482e17f91f8864b13942738359061a15ec19252098c2210bc31a433d808e0cf40135207819e339a902c1f704cd2e362858b8c9f0f01c47c3520387ce1162900c0d504cd47fe2f682d308d547f632b83e70df146861608294a28f183430b8b3e900f081417f82e28a870dc42a1878f1f2e1d744034fc99e960fa47e487caa20b021404f509f88e64682762c26d220a0384762909f052544161369105036601cc0f891468dff0aac11486f70dfd47ee28285aaa3f308146c744d98ace17e426c4ffb86e23fec7f551f7a1220a427f6c5750f16174433a4fd98a121e027d8cfd91e750f561ea8fb09f2b18740dd8f950a0e1e025a7c50d169d229e18388a69d5f1954757451f8ac23fb221dc5610a3d046608c843a9f8f0d347e3518b8222462a7c7c6111f1d326e3308c9a918b0dc446251f18c3247c28eec35723b945f6330917ca2cb043c8b250bb8c1a42ea8fac11b21e9442e2c7910a88cb117423250a58a6e4292773c5fd1dcd47be13591eea3db16748f6512b8b0644aa091c043024545a605f9168a2df0d548b7516b822645aa871c34f21c543a60ec90e886cb07cc1b251df86be477a26fc36909bd0ed61af83b4990712e4641519f83da467a26bc55f09ad452e0a9914a8f7b162c3de516d83de06ca3d1c10d0f4507260f481c88f3319643cc478383ea1e0a87ec08322d9012e01c804a809b0d6402640c3818643f27e9c36318c515261ac8fd286230d6c18844758a9211d2753c19f1d4d0a661ac82989ad300d46b451f38b4a02c412651f185f21c5479351ef83fe0be416251ed8c4e3f2a757c4c91d5e3db27f6cfed2255472613891c88a3f3f6489543238a3e0c8a8f5c13b08ad47a67d082caa3cf115c8d8c3dd1e75428e297853521453eb60fa8fac851704ac145828886530c948d88328a3cb033c05051a18afa19ea1b2c3652341478e03b8075038e0084085501da03a06ca0d6c1d909aa06740d651e18c0213928efc4f9068547760f291db823e1a8a8ecc0fb00363bba8ebc0cd19cd47560698198a3a7033c1ce90aca3a304b400880faa39f034c46051cd9e0e098a8e5c0c901653b7e0fb8ede89eb023c046855a876b13d41da8342a39309bc01350a9861a42a20f3c19f03cd471e186915ca38b0eec8e1c0c907b547062cc83750aee156a7e0c56d06e20e0a091c1231f8146fe314878a9fdf19847f751bd8b460c1434751bb86de0e0a8dcc5ff1f9946de2eb85df0c91092e1ad83428487092c2a882428f0f13242c08786832715e40c94fff8f963ad47ff51b58f821ddc26e50bb8be6447a45ac3330a1222d285cc10d217103b607690baa36701ec8d9444b80e6112a8d9c0b7012d46c62bd84e4a35f0d5435251ad833a06f2008c019002204b41b38078a3570d7403c475586b60edc1a0443b81ea1d5421d513d819e44f2861d0c30d66424a8d4c36b0471469e35286bd01ed469608191a38d960ce2879c10d21e508e60988238a3431384296519f89f2072a8cec46108f1466e09982c0a333055c8c745b38b66063a787c0f31e1e063a8cbc0cb1ddd465618683590649464e1cc83daa3230d8c223518f80fa025a8c6c1f900f1462e07f82b923131c24364518780f602dc05451858a3a460e2b985b8a3030d741a0517f81c2458a861c03f218545f6301826d1e0d45ee008801900f145e6007801700f1431686280fa8513038c07d4279851209e42f7517780da01c422750a986ce0ecc85451758006025a7e3c03f06163f1a8b9c1f90a5909ee13d828b0bdd439e08a90e6810f021c044855a99070d9c0938c82a1630d948585171844e029a8a8c02b22a145be18584ed066d45b60618eee8473)) (q (ReplayFast.packedGroup 6 0xac41578f7e9d9b04ec76691e6a55f09ac32c92ae9a8f04ec6a352af87ce4aba70ace1502c2342a88bc5f5222d49f60608f7e9a8f19642fb83e71a8d3dae7b58f3aa21f443c91f51e7859a14ec2a091e68aff16942bf5265a4ca24c2935c3570d45499609d8aec8fa73e5c3e987131ec20fa479d924d8a721162810c6130be6428a1bfc50b0f79086e1bf821b12dd15fe058824686ff0b941bed1ef1f2e1f4c7ce421b84360b0c179421b86fa086c2fb82e505f2184c13585cf07ce2ba42c192e712e50df624d837d043617dc17282f90c2609ac1bf85830b9e47c41f381ff12e50dfe55c8ae907ce49321bec21b05ca184c1be82a7086a15fc2c1858f15710df6303865b0bee0be4309826b08de173c1f183e506fa163c8f881ff090225c210dc2e504360dfc2fb82f90c2609ac1e582a7086a173c85283e707ca1dd44b98ad30c6207fc28291f10b3e1624573437f8936086e30385f705ca0be4309826b24fa0a9c21a85cf214a0f9c3ba86310a0a086c558926512e5086e172821a86fb25b443b8879155e07fc8f8926b0b12154c1bf837d20422ada10dc575250615fc2c7821b123d15fe17c8ed31e75093e34d84aa843715fc2c785b912da2a6c127821aa4fb15d430986731f9a11bc959927d23de1c443898f6125a2163c9728aa1243a086c98184c9049e2b9495b8ae6a5a32a6c91d8ab0a58314ec79d52b3924a4b9448f527d92e64b944b6526583fe163c8f8469d83fe1a72926d24d0b1e4b0291fc58f1e75086e0ff821b25d127262c889c8a14709ac17c90a30cce4bfc980469d8b0647c210dc69d043548ce0ad8ce49393163c4e4478d898e0c5c3c65021a3924082915c6090e653b1e15389f28e6717dc93242a7854e1ccc178922b054e1ccc30391251d8e19da915c2a70e66052c83442a7854e1ccc915830315f548ae57c87330c260a9c2fb922b15463c843dc8ea525d60bfc4db522b8e66184c15382f50bee3f7c571837925b22bd42bb922b25661f2a915c66125d63db44db927d15e51cce30982a705ea17dc527865904d61ccc172892725a22b8c1f3813b245648cc91f47338e66293c13586590c260a9c17a85f71dc22bc4263892725a22b8c1f392d6a5a312749684733a5a2293c15382f50bee2be449382eb212e1ccc1f38ad5092a2b8a968d2d1149d4c0e97492c30e214b4657d8613054e0bd42fb92d115c6249c9818974a06b15d481a530384d60b9c2e783e5092e2b52980d0a31f614bfe3dc853b1dae3c9a6a3d22b2466351a97ec7bf20b908660fe825104314bee2669020a5f309ac16652b78b2a4ada97bc60924c54bd62ca832e8a070cf4281522d8bee48b2979c5610cc9480e29e8f7524054bc67ad83e708b214f48fe52ef898e400c7f552ed808601040c352eb85fa41aa931c42f0bee498a810c3eb20414ba617391eea4d70be4135846b026e49ac34152e783fe47c2972c2f925a54b8e03792e1815a3e427c7c3731f1d4b7e79a8dcea5bb090c0f68f90a56f15cc95b52db86d20f6a96cc5830a3d4b5e09d87a124561c3c2064d47827610366a382cc854f103415392d585e2363c2a591249ef30bc47bc521d8cb207fc63fc36f24391036316840d25aa2b8c52789f315f60be413586590c2617dc7ce87cd092e098c56a83e5085e31fc3d052d5949e103496852d38b1e3cec3e58f5b09e54b461f389f315f6184c2fb826b0cb24abe7ce87cd0f4214dc80d4f738bee3dca935ceb705991036527840d093a2b8a918c1ed03993a360dd84f0881b0f9c4f9826b1f3e2bcc918874d13e6184c25184a515aa49ac55942a795f23a3457d862d0ca627cc30985f71fbe2b8c24b849b04c62b549578ab307ca10bc9688dcf192e10343e682a70f413a362518ad513e62be424e8ae31ec61d34309842f0dde1eac316826324120a8c74652d18e9a4ace34b92b2a59f18347bd52cd8f3a4b2e1ee8f4aa593160c7a546a78ad61a9a963c4f5029d406e32b867f0f9a406c3e5522585ce07fc2b2922481d33adc07452c5899a149c651526587ca4992931c6a90e821ea4931467b8afa19ea961c093062e15ac39a838aa5831f2c79d52bf8b2219fa95ec7a10eb6114a1fbc50d098e183432a85f70f9e1f343bb877507ee1e8295dc0a304994ae676b87709e573cac91452b78a2a16e295acc4b02093a3623c8e8ca567249c82e8974a56315cc76052af8c5a098c56a842f1d1d0c861908312a55b163c33f52ab8ade4092954c32f0eb54a9e1758668865f184421783e50e9e1dd4205832f19153d961748f649f1f0ccc7c752a59e3a40b2951ce871d1618bc73852a18ad240aa94fc5750ce54a7613e85eea53700d40198296a0570ab418b85f70e421d148158ed5035218bc14780f108053d567aa8818a53314542cf4f258c0e3c9294bcd991d360fe474a52958196435a949c14b100d49f62668f768cf711c433d501b8f423d6c80d45cf8caa173a926c6591d6a49f266eccdd249a11aa948c7b91d4a03a24e3c591138d443e1ee8ee8a14b1c3c88745cfa14a173c3d08f97221f1f3488750a58a7e4292947cfa108b1271e2c789c69eef166c7bb528d9d0e3a041fc8d8ca51701ec05b8098a5130d8c227528783d20972942ce1b1b32057468b4f179e2e13ca941c6071e35116e09d845aa5033ad492f527f85aa156a93ed25f0df149361f883f3249a) (ReplayFast.packedGroup 6 0x327452d82ed0cce1f043df87b90f0a1d143ba8f7515a209b4717857b0c121ccc5708e4f157e13cc577874d161a142c96b4e4f87122c4c2b085f305da199c3df87750e8a351c717857b15a218243998ae109961f047c98c9d14b619841ba8e4f13863a361028ff09c9f17cc2c38e8d04a22c349368f409c5f0e2458985610be60bb433387bf15a21ee47ba87750c2647f46458ee315c22bec2408aef091213cc55f4d4787122c4c2b085f315563c843e087351302024c7a18387157e126c57743898be638bc7278aab0ada3d64586898105da199c3e087770e6a1bcc1c48d47160a1aa45684d47812615cc30485151a8d0e26049850507122c142b986091a8f3b042728315035208721c4c0931ee6135482b8d4707113dce34c8ad09eb326047178f5907962afa7acc5f31c9e2aac2b682ed0cce1f043bb8f73160a15cc7ac4f739ee62b427acce4f15560bb40498e2f15a217cc2b686670f821cd41b78389062a1ee47ba8f93062e13cc5828aef0c123b0428287bd09022b8276ac3e91dd1393e1e88e2f93022bec2f99015255e2b426a7c13b083d351e1b78aef09062afa64ec21b04622b4264bc48715dd31e626592c496c719847bb4aa78bf64a9a49dc15d24311e360aa91f48eff185c91f474d8cbe4bea387c5fd20b51be62fd8f208d5317f476a438786e20e1a29fc5770b7114f617389808a630d9c1ed44b18a8a19d2207c62724e90c963ad87610f423e5c29f82ca858f181c79c42a783ce0c92118d25904620f941f38c79093a2b4a118c61304d608c492c862d081e0a9c1318435192e0b1a207c23124b2184c13582c7099214c429e8c9d081e10bc25f8c96881f17dc11886650f723dd463c92590c2609ac207920305d6425c17a8f9f090a2d8a207c4851d5624ea163c5f70cb24bbc3d087bf254e19942ae892325ee24a2118c23118f24964309862d04d60b1c1538263086a325a163c4c9098e0b1c2178c9709663272163c92315be2b5c56c8fbf1f3e11bc17a8d4715a508c663c85f70c2609ac32c87a10df21d6c3d58fd10c62141411886590c2609ac2fb86a90e820fec18a87a10eb647a43038f5912524c0c157c49d15c908c663c865904d617dc30987a10e1e1d6c3548fd10df21eac318874107f6135431692590c6a42643c682631c5e141411882a723d21d34269840f06aa493c3b4877f0c0e165c2ba8d690b7219d472780d503de0b94150825d058e12c4747823524a20abc05c8d4e8f1b17dc3c68aa707a22aa42ba8607096a19ca553cb11154e48de3038fcca3d31964309826b0bee1e843ad893126061274576477f925a4c0c24e8ae8846309ac2fb86590c261aa43a08c790f421d6c7e883fb062a1be43d586310a0a496456f86071eb22b5c84c878d0a122b6c54f8ad90b2e15d43138f9f0efe16e41e98231250d3f4692c8435085e3b1c4918adf0c0e3f3454f923b090a2b4a63cd259043631e41f28ae098f347a463c92590bee086c309826b0cb22b844998aab085e48dc2b9860924c61324298853d161a14547608981062a024c1fd8fd107114c0e09d902ca3d34c1463c85770bee086c309826b0cb224cc8f48b1925de4a9c9818b04a3d3086c8f4928315dd4c1692c821b15c1103e01f803b081d4c0e3df86091ecb1d143ba873298f349642fb821b0c2618b4135865915c22c4c1f2842f21322c1463c8263192e1e843df86091302498c7b28579163131e610d91e915de196413586130bee496457083e5058624cc9818b1905d64a9c3df87a105e631e2981c6590bee2c4c570842f07ca4264582846f1f7d4c062bc926ea5ff01a401a803300ce0b0414747318e6212aa978c7c10e6a46ea975c06d07b51e5e28691170f2e4b5a92cc4970946496296bc5850b51496610d8aef23d30f9c2fb821b0c2609ac32c89330276480c58c92d723d20a9c92c875b205949662fb92590f42131c58251e98aea181c09d91e90cea2aac4c082e503fe48d2901c13b07ce196495387bf0f72480c3d052d784362c4c49986130bee09ac09d92f10f560f9c30392d70afa47a41538ee30cea47f44c082e524b207fc38782caa5af1964499813b07ce17dc555837124261d743ad87610f423e5c29b9225130147a6303813b0922427c55f82e51302135c0ff91e8a55f10d4127c24f0f853f667f5876f1fb149662bc8605086a17dc3a2877524b14a8618a85051e8d2a9e2fb878d0a1a2a9a410c26b1041496692c8ee2a46f2c143c68aaaa133131c84c9116a3fb2c142868b12a1570364855502184020b12766c56324291bf62c2923685631bf4852421b9f3a1f2c75a821b0bee4baa10dd02104d6184c17c87cb1d6a086c30392ff05623b3423792a125d224948fe8ee125ad4a864808d4712e53b36810821b0ced0ac697f90210c0e1f2c75a87cd0eea086c30982a70cee4abc21a86351d9a11c498092a125d225ac1588976a603408410d8ee09d9b3b3449252ff8f963ad4975c92125d225ba766c2f904d64ba47668972a54324a4950891ca5af131c49452b3804603ea810d2d720424acc1758900a5cb159c87d52d78f963ad449892e912fd4b461868326881b3ad47ad840ca28305cc8a04c7f8b1e31fa158c5690eea0ac286ec11321b9479e263856923cd4ace1749020a55f184c2fb92aea3cf19642c882010f1d40ae3038676856310d48158634855f)))) (q (q (q (ReplayFast.packedGroup 6 0x163c45a833f16152aa624b86070e2e2bb4567860d1392128455e49c989e614861ee92ac865f181c4e4832f13f90cfe2ca8520865f3cfc38b82af0c1a0cbc19f84ff945a19fa19fc58f0b223dda197c717055e159c4e4860d0be217445548ac713d227dc4ed86f9204a1f043df87b905f61ddc752899b0d5219fc2d085050b1e0cbc27f89eb067e27ba79fc717139218345548fdf13e12aa64f689c98e2e086c4e48a491e9e2aa44e482af0bb22a745618ffb1e7e04dc7b8880713613d3e38b8aa9055e272410d85d914924a4c7f587b91d4a3dc44d84aa98f8e272638b82af0c0e3dbc4e48aa915da3b9c7e78eab091a2b7a4e4cf6f0e2e086c3038a591ede1c5c30682af098e181c2ec9293093627247c78f3b0f9e195455489c112fe3d3c55e4f8f85fa27027b7c7170436183415785f10bb2159c7b78f8f1f364a4c81282fd13593e6e10d8a449f1f159c2f886f9204a1ee417e8ea50cfe163c7bb849b148d3dde2ec92931ee7126c4d74f6f8c1a3f7c2b38aa10df21f043dc87351d4a19fc29c89731d4624927a7c1fd18fd286610d8a189413086c5044eab886a3b1a563cf81145b1f2c34b8fea932b0dbc8f347c78c0e2b3a3b7c60d259e41fc88b4717932a1f1c1578717158e1dbc3018feb0f723dd47558ea51f3a28b2755c13b1e9d2656755849b0e2e1dbc3e382af158e3fac3dc8ea50c2e0bac2f890a31b9e2652755c4970f8e0abc38b876f1fd61ee47528f9d1edd1dbe755876f0f8e0abc7f587b91eea180c2ec8f73100e4a4c09b902d15d53dce3e38717055e3fac3dc8ea51eea180c7b989a30b2219fc30b8add0942125c55d84f315d53dce7b889be9edf180c5134b619e6a1a1238bcb610e2d3c7639b925a9e1f10b48394f0985d2428a2e3c6850d0614ec2e34b61893a2d843018aea9d57180c52b4b619d56180c3e382af0ace17c45b04eab894a180c55d4b619e2e2b3258ac6550b1e0dbc8534b0386e215a418b8afd903249a43ae4ad7862e491c38746f18caa09ac3788f26958f180c49749b98c3227ea4cac6031425250e30b8fde8f93160c34247bba1f61eec76147c78c06181c58a476f8c062b3238bc603162d1ae695290fa8c13045478742af8c0618241578b0087ff186485142af855e182456342af96060abc2f890150c1225da157c2af255e3b1a157c6b90f723a941ff860d257e0abc4dc46b98c122c0c1ff860d1fbe121c4ca905d12850abe5818609055e24a482e8976855f182458182af07fe1efc35c85a10ba21c5c1978ad68e2f120457246b98c1a3f7a290cdcf065e1f321ffc3ff0d723b1c242860915ca1ae476383ff09160abc2ce8b030c122b5c2f885d10a420cbc29987bf0cc91b862b090fa8d7310d458182af07fe167430485d10946127435c8f630ece12aa35ccb611286265419792fc87ff18247b942ef9e3a1be2157c2af0c122c14304876f15fa0bbc17e89f485df2c0c2f886090c0e3eac7b742af855e3b1c3048afd090a2b94247848b156a3e3c56b42af85de182415742ef96063d8c3b38f0881030f9c17787bf0f721d147ba83ff205a04540a8808085df0f9c81b90150f921d6c3a283ff02be04540c782ef0e2e1b82040c3e70f7e1ee43a28f7507fe40b475580db01e602043e386b896c715dc5b14f5988da3afa4dcc60913711dbe3b78f590be22c0c30786091ee6162433f87cb0d2e40544bb4f7381e228ea7acc60915f91dbe30485d90ede1ee47ba89b913ea08c45289059026e40b4157476f8c1226e43048b030be219a43b782e50bb249dc528476f846227d2278c56109e21dbc3324f218e0e0aca581c6090c0e2c0a762d1b10f393ac61b989de96bb183484e92ce96af16142c389ca96a72bac2868ae496a32d445ae850916ad2d3e5a78b5289c718042cb862109c5393e1ae834489c715cc28e918517ae138c7cd86469a1f03441334bb5842a345a5d8c3692319277e2c78fc8918b15c404988c493bb183433f47498b7e199231ac01d0042053a2cfc59f13b908ae0f481a30456071a2cfc59f13bd184e36286e921b111ce03d80a688c70be44af43898bde03b4231814e832717fc339414d9cce36141fc8e6081e303c47278ad112660e2458c8c9d14b618b41368607029a19ec555819308de2bec21a847305c2201c24d8981013e125c0fd89c3157e15c4049826306de3d0c2c98bb517623b6a239c0f1193a052c52d419395a224cc303867b155622cc45881931d422c148828ec513020c5c01280930656343a078ce4f07122c648158aef15a211cc5708e4f07122c6464e8a5b0c2609b43038eb11e420ab431a80f1052e06a48348ee1224a04dc582855d242118d621785f7245a1d243d986349e43181c1368291052606a4078922d0e8e1ddc3878f209d630e2458c8c9d14b62aac3d8c57d224911ce5778e4f15a20e2458c8c9d14b6184c23980f104da181c14b829303520ab47708b050f621c3c7588aaa8f631dc43bb87b11eed3ac675887ab1eb63d62239caef1ee611ca7bbcf7515de2b447588aab242604dc8344eb18c0e17dc84f8eb115f53dce3a08f7515a22bbc7acc4f309422afa239cad107ce393c2fb838916320ffc200843515f611cc55583171e433b845824e4f87122c6464e82f114b538be0dd8b0c9a8f0fa4462474d8aee201c2f58fa316c50e2649989811a8e0e2458985610be6) (ReplayFast.packedGroup 6 0x30ba40ec143028e3d32291caa9162d0d0e19389c2815f02bc1a143d794b63cfc58c43438baa151c33a8c7b163224cc1768980815f02bc46d902503f214443c49081050a190c1a140af940e02ba1a1cd2f15a10c9e71789fe815f4204291883f0c86133426881f90396132c26783d107960f5c1938343015e2074782884110ba23840dd909e91c3132c26790810a4620fc1e8832703f20f5c26684d10396190c1e58343015e20747828d2f16b5217626584cf2102148c41f83d1064e07e41eb84cd09a2072c32183cb068602bc40e8f05214121066218c3f17a60fe4568481d899a010c42e88fb1082352c0dd88e118862f942048c40815f20fc2a681f90aaa30c405788b107a902be26790810a4620fc2a685e903f20f5c2aa8c311e0a133426881cb048a091c2ee85eb0baa019c40e8179015e421250fc54d0aaa096c0648246940f132c2668a3a907f20fc26684d103f2072c5038a1e94770da45e44a1f8a9a155412291f3077d281e41f84cd09a207e40e5854d0aaa281c2db8185048d281e26685dd099627668708fa4939b296c17b89fe907f420415f84cd09a207e40e58505099620fc62483691f4a427451d885d10b6287c03c83cd07a6285c78e8a069397034c86b483fa1020afc4e68841107e132c4ec81f90a0a13341b48fa500f20f341e989cb1e3a2712850cd2f1399427e6978a1ea13b13347175097a2f23bba343c687179f05740a98bce9a5f34bc5ee46878d0e2f4283fc06900ca09725d4cc4d184a084c5d44c2383ba0784611507b8bba175432450739842135461f4b5f96b614245af4c139826301a82dd0fd048d40a66178c5904262eea812c4cb099a01c4037852a868713342678342971b13345c64ffb89961334582850716192e5e4e1825113012e365c6850d0a0e2e5a5c6c4cb099a2e345c84b95899613448b64b8f89962e3c2668b950bba17543238b0f0a12328a7f8d1771fcb0d9c1ef4faf9f5e2bda7f0c36911693f462a585510b713f1694d90289f7b02f408a815d031d3ebe7638b4c9f570dc41b98a9a96c713242c58b629f470d9c7d74f9d8ac23d7a7cdc9b504a225ca7c7c3551ea51ef630685f71d561dbc89146518f5a19443de4f4f8a46149403c4f399c3605740a98d99216637d2797c51714a53abe1b7910a93bb163c4ee4ead8bfe3ce2682c51924a921f643e887f00f12e4e02391aa8b1b06d495d42298b1a08a25bcc5910e152ce62c481ff0ae23aba3e9c15d1a0910361f487d3081a0b343e592c096170fa490b4a2d86b60d124e4c5c10ccd103e30d840e87170f9430b85ce870b0e2c2998384916b1334265852c8e171c2c45a85c1214122d679d85bb0e15204e17c912a8f8f1584333479785d215bc0ff87130f8604ec33385c105951a9e263865903fe1a9a38bc1370ef508a617b88210376204c11446ef8102079c0e381eb0521181e0f981b284e709cc10482e28b8b020414b829303e23fe2280cf6904bd122e7528f7507d249347a5440f8b163cba205c56720f50d7e32f9240865f17342e282fb0e2a3ab2157c081006a00cc14a42a7810201a401a803300ce468214fc6270b3a103c1538500849f102c3778337053e1b2c07f4081891602041af832f0e2e0abc12784931d8d122e19784a50e2e0d7c040842f055e181c2f8848b1616272455e448b8c0e0204245835f0e2e174497a875b0f2e13cc55e47978c0e1f1c576448b8f8e1c5c040861106be10bc19782af0c0e17c42e884a50f2e122c45a859d25511e5e2af8797157922d659c84f316f1093e217824f25c9122e5c989c9167102067c78080831b14342848b06810322d41578feb0f861a6c3df848b13de1c5c7ec85d1065e28b47cd82c30b4e0d7c2f88493093a3b1c75584ad1e9e02040c689229f370d7c7c68716945b22d42458717055e17c456d8a2d12e13e367cd8a4a8917122c7c789b289170cbc1af8717055e3e742458ec71f1a4abc9724f9d93de174438b832f06be3da41188a4a9f3708c44f74f8f89460cba7c6c35f065e1c5c30385d113823da452c823113f93dde7c6866c93931844199858b13910d7e1af87c7893a0cba1afc32f15861f1c1578feb0f723dd425284a3155a3b54560434386be0d0a78ec5691e3a1aa27b7c1a104193cfe17589329e5716e406a83da96c70dcc7954b5d9cc213547114ac78c223f12197c32f0e2e2aa607889fe945b14342c382511e81283610d8a0a89ff0bec27f49c98a123ef245ac60715bd136626c82b289ff0bf44ed43f785fa4b6219fca750436286a197c717067e0abc306832f0b1e13fa197c3f70e2e0cfc1578567065e18342f885d5116a086c7f590250f720bf475292cf155a292456589b106ea2d8a45ac3f713d9136628781dd09b10fde38b833f0c1a17c44e487170c1a0cfc45a867f0b1e0fdc7ef84870922283245ac2af145a0cfa1fbc717067e0abc2f888b5259e160c28683f70a3e0a6c5ae48b59e7e121c554833f0e2e18347ef82af158e174445a867f0f9a3d3e5738ae925ea2b4a45acf3f090e1c5c19f860d1fbe22d279fc717067e18342f889c895531c5c19f860d0be212344e4cec71d563f9425548b58b1e1244558476f9eea3f8219fc6070e2e0cbc5678aa915be0abc217876f16220cfc576860d13920f1455e433f8c0e0abc38b8acf15522b7c217876f16220f942e8849b157a)) (q (ReplayFast.packedGroup 6 0x4bc5d1413d973a020c5d08129027a10142048bb309762e4209ec08317422fec1858b9d00a2015409e8b9901762e9c6158bb902d22e7c06e81010d8e1ca419c84ed18d904f604181711741020e02a8bfb017a02e40bf8083173230ac1198bb9174a04f45d7830b09da1e9c5ce817b173e03742068bcb06721b2c74f4bcb827a2ebc2028409176612e45bbc367025a111a206c083017a1e9c5ce805501722e640bf8233174a30ac5dc813d175e13b42068bfb0616010405a85eb0baa2e6c5bb840917660d9c7d68ba3972a0a525bbd1a30f4510365fd84cb099a00d420688e88f4f020c05e80b903022e62206c4d51745020e05c8083179508d61d98c2e827b0edc617408382f6020a06bc61904d61032041c0410062020c7a6817f046630ac26884cb22da012405a85eb046a0eec059821f0f4e2ddc617818101ae2fec2a985e9099a2f7c5f18be517da217489e819d061643a4529846b027a1b9a617c4cd099e092a5bbc17f1856328a09ecbfb005e132c266819d09aa1a4409e8b7698570da4617423589a205fc265916d010601040188f4d01ae44f40bf823300a2014c05a8c2b188a06741dd80b3043e08d464082a9037b06f407f417f818205fc6208083227a314a636c8f31749319e1a886a498cb1a7c63b8c6182a6463a62fc15101b64542628c3d32049311e600815117b5310e600815518e5310606080bd174d30fe01f803d188130d608d8c6496cf32548ac8c8e940f30d45038c60868724fc5b38a27150204ec1a14c3b821a42aa5f4c12917d130be26584cd185d30ce1a791da985f16dc776440187ca1002610c5a70a552fee7e18c8897f3017c0cc4be9897a475225bc4b70331131626291ce97a717742f48043008e10a25d4c041202d2e461b38446971f04b45c6c36708992d7e1b39148960b17742f484a7030210a2516c39d23c9287e09491d492ab13342678a2c846707a41198cd8812b01f405f80948fb306ec3ec447d88c211f2239c0b708e518762f585d505290abe12688f30491091617c89a882ff02e40608bc2815f07b47f0401193fe004417a80af0aaa17ac157817f05ee296c459881d05c505fe4e1801105ea15342aa84cd02fe3bac5ca824482ff02bc2f585d5052a0a444aa801105ea15342aa817f008a23cc124861d05c60bca0bfc0af0bd6175414a829112aa004417a854d0aaa0914126804102fd25564ff801105ea02bc2ee854d0aaa17ac26584d10baa287c52d82f7055e22cc29189c30c8e2d7c3038245049a0a545e980c712a9287e00882f525a9281e1548be692ab17742ea86470c9204b47a7417f8c3a1e9c179401193fe00444e1817f1162232a0bfc4cb160a05fc58c895505ca296c135866d0f723b5c16281ff130123ce26684d103d2072a465c8cb008a23ca193c327181923ce2a6855505fe23cc465c5eb140d187601984d1099e022c070802682ff25541788a1f02fe0c1c5ad825f18a105fe2918a1f1196255417882e5015e177426584cd161a2c144c0893314b62c4c30e81ff04d60b143888f931d7606d4152817f17a63bca0bfc0af0a9a1554122824721fa05e40bf816f173a0d0c0a98be0943f255417880af0bba17ac26584d10baa148c3238fb70c9214943038b5f052a04b48b1917b143e0c1c64248cb92aa0bc405785dd0a9a132c2a38c61171a2e3c63385b91de62e547e188cb152a32745c84b8f8baa0bc418380af0bba17ac26584d10c0e2d7c14a8a1f0a463edc3248525025a45ec8b14b8d92aa0bc40578c61060e26040578b8d16be2ea25c6c0af0bba319c5c78ef317192ea62ee854d0aaa132c26684d10c0e149c7db8eed20b62ea25e9d02524092f2609884c11e212d7e26684d103da072a4aac95518da2d7c0c18be8972f1b640c74b5f815e317c2f584cd0baa0a9461b8eeb0521255605785eb099613442ea82910c0e02bc2f585d5052624cc2ee8523015e1754325812d0aaa17ac29e8a5b21660b8242ecbe517e213b45f6434397f22f7c1528bfa864f25546044011899a134410f81cf00220c1c1a18c3a8023087c42e8011099a13440e780af0bba132c2ea8b05116622c4291832717f224cc5af8c0901a2488c12f8f4f0c8d2d7e5ca84cb099e054c6228ba5226e0334839922304be3d3c623485d916622c440e4011843e13341a188b111661334268821f039e30cc05785dd0a9a17ac2658547099e17542918011004e26045ad85b90c920dac30385251842084c5d28295019e04b48bc40118a46133426584d1043e073c61980af0bba17ac2ea86470c9226045ad86070a4a30841098295174a033c00840af815e21742ee85d51fa6318c322908a96b72e5c5894b17962e30525aac12f1e212c5e60484ed183528ee51d8ca29553159c2fc91b51fd52176554828510b9238626684d12261217642e88e1015e17742a684cb0a8e133426885b921c207d406a8b9503962c5c09988f120e62c342768b5511622e4a58bc0af10ba34bc58b4b55990e13546144b178bba17543228b169553217447080af0bba15342a385d5155216e43229133025634bc58bc4cb099a2d7c5aa4aa98266217447080af0bba15342a384cd09a2133c2ea85b90cea43840fa80d52266072c8bd917900b6009c5c988fb147731242768c90940f207440348e190ba3fec589485d815e328a420c1f5240120fe6518c8909aa) (ReplayFast.packedGroup 6 0x1e54033806b05ee20847cb87c50cce17cc15388ec80d7214c2b9885680cf0204193806700ca01a403585a70b0e09442d583f70a0a23c4476922f0e550ebe0078eb50d2e208433385f310b108a610b8081006a00dc44984e70ae6145c114889e8467003c01a80370aba4394119401581e2004c00a806b0eb247b2153c035006e0204273850521ca15cc00785c10be6408458787110a2e3e4c42b878111e9085e19388b104da0a9c032806b094a0c0c3ab849307bd003e00788aa80b7003c02d8872801f003c078806500d20ebc2e782611056200c44f8251042d0ebe00792fe842f003c01880350383396c67d82171c45003e3d387db01e2004c00a806b0fc61cb4282865900ca03c4009800f05e2083483f82e50fb6070432d8031006a01a4035852d0a5615d40c98597075e156c81487fb04d61fe2396c0f120fe1f6c396889f0fb61fac17882e5045303c4415880304a208a23f5c0f1002601a40e3922e8fc716743138fcb094a1d662518340845303c4415889910c2211410082288e571d6439547db864e22c23bec1bb081d1d66286850911e9150e32b85428e5b15d42cb85b888b70bec21dc20108b510e66c08cf502ba37fa193c57b0e5a15ec193843b0eb2227c078806500d209942c8867d006200d4401825108722184422830725ce3e0c7104759914a1d643e78785064e10ec0e0857b0b22227c449855f0a1a16ac12888028eb31df42bd45f182ae37921fbc035006e49bc273855d23f50c9e1fb82e5064d0fde2bd83f70b2210ec81a82f110c24b9c42243f787ee0c9e19390351155173e2ba851f8bfe19d21fbc32707ee22aa21dc32711550fde172857b0b220bc43fe820123e21fea193c43b064e17c42fd85f909d22322193c57b108a0fdc193443b8af61cb421d83270a3e173c424885925221be22e7c43b0b9e4b64193451f8876173c19385830a3e212a2e7c5f30bf6234221dc5cf00ce0194034806b0eb20b9421d85fb10f910ee1938583087621122e7c32701e2173c4188833104e1be43dc8ea50fc5173e19385cf10ce210c2fd83f68b9f0c9c2b082fb0b9e0bac3f583270b0617ec28f87da8fe717ec96c45cf85f6173a3f1c81310451df67b888448e5b0bf4422470b8b2a34122e7c20116f10e2e174870a864f0c9c422889f01e20e2c415457b81e220aa1c5cf710f961a5c37c838b10e6198c02d438b8e5a086c45242ef85de20621accf7b1e6a4bca02dc57700b503c619380f11006211430c877d06b222ac1c5886104da4a4c7ef888887171864784435990060d6421c886107160b9c3f1438b86b2211421c886104d603c417c83270efa186440185cf25ce0e2c1f385830b1e220c2bd889f177a21da3bec5fd0bf6224c0e088aa8af703c42c481c1064e23a4471877d116e24f43f944898bc202042ba851909123bca274c035006e15ec274493d806200dc18b80931a2123f62ba819290bb15c4751485b8c461464322481780ce01a416047bb8b06158488f46f18c321bc23bec57d006200dc3be47a785e221823bec37908e20e921acc35911491cb6396886086b30c9c39683588ea70dc47e4472d84da0a9a395c50b11d11b9e1f491088d9735cc67081571ba51a462b0866a81e303c430788b0884f109c22a460f8c4246f22d9c5610f7513066ba925d1ba9122613b867488730bc43ac4413996e35bc0a98d6081e303c4452440d86663c8a078c0f1064e0d66430823110890ce6307850b1dc50c9e033806500d201ac43e40f181e2418410280f10602168c033806500d201ac7cf877c8467159c2b7881681e3216c07888fc83831814980413d86b24b42052c0810511015608785b280a3312c0c7400d97e6003425e8051016a3bbc00d8055001a132c26890eb033201cc0d9861c80ab003425e80b521ad01262608198801b020c0e08bf701ba014409e808317ee014426584d100aa2f0405d807f181645b46158c0711e608d45fd8083182a0c2c60d804900a600bc6048b17033a0034348872d0dce45bc05281be8383020c02891d3183104f600d913d1831015601884d1099e2ea2028c13d00a202fc05b8bc3010605c46054051882605fc4aa813d016e020c5fd831509961334615832700a223cc2448be11782305c60d8c09162e3054154840918222dc46098179050e1a1c49e4051864e103409e80b7010602d4028823321ae2f02028c3271856104c0bf89550106014402a805317f610e42448c1718122c5c60a830b08120ce48d2872b00120702244cc2b025e30e48994439827a02dc0418be102e22efa193cc2b082605fc4aa813d016e020c2ee84cd0baa192c47983270d9610e45f78bf117ce217424446cb8bba17543258c0d099a305c60d8b17091318bc51e443991e6177461585d50c9605fc4aa84cd129e28f4513908f081205c45e3432791e60c9c21c8bf3054a312221cc8f3178a05bc503417f8bba17a40bf8428882702d420688c101063072206c4b90bba17a42068429091230ba206c13d010625542098439081a12f45f04439897a305a209cbfb062a154c2a383a509863072206c4a9017e02dc041805100aa2fec26584cd097a2f046058c15185608cc1858409162e0ce458f8b710e460c5c3a98438827b04f45d7841312aa05fe1ad8d4a827b020c5d0813d02e22e6209ec13d01062e8405a80bb174e12f40cc85eb0baa))) (q (q (ReplayFast.packedGroup 6 0x199e254845105e211e22cfc7d120a23db452987c91d521a0c3c8861713c6279427bc5190b3d136e24087d120a2136c82887c91d521a0c34287910c2e14bc35c84dd13ce138e4f185cf13c913762c884a908a2198423c84dd040a27e42e785751426289c77f9299140a2c0c51c44dd9342173c4d144db8fa23db4254845109b61a142c18b070b9e11e226dc7d109073db43c88a3c89031f44389903b0fa21a12229d24324510fce1b483e087e313dc7754385895649cc2d4421d8ae21bcc39a8093043908661bb8312832f0a9402a4165813e028400d9040809f059444b88a3009e22a410c8887032e22741c285ce832f0864443804f1152065c1c2c2e50fc221ec36984da832f17fc7708675112215f40cb8870809f013c4408497110e0e141f8889c870b221c0278881070a22bc30a8fdf10f50e163ea84e3112212041c2877087e30fcc43d43859eea127c43a84f310f5086602784971101013e4468219112200b40278871070a1c3c43d4385870a21c20cbc197070b1cdc1c2404f809e21b475688a8809f00b4017804f155222a2027c02d005e00ac238888710f60fa421685fd009e1d1c3a087771eea1374299845284331f54446802f00560fc44548483115e3b8427182e5113a199c4389119110e21ec3f0842d0da6013c42f87470e1a1bcc40088290aca0862333c3850e5e3dd439c8f030f5a199c4434483890621ea1c2c029005e0e12241c42d0daa00bc015804e87e3223401583f1110e1a644578f810f9a1d1424146998c36126443a833310f617ec1f28ed92032493a333c49910e9120e43d85fb1e1d0fc6446802b07e221ec2fd8f0f0e821d147ba87bf1f0a1e6a0b2c69902ca0fc4241887b0bf63f5c43444838ade2002240c02d005e159c432446d8b123d2a200c6210c910fce2fd88691faa4bca0b2c69902ca0fc63f082ed10010596451869910f6221c2fd816510e21e1c241887482cb21ec3f085fb112e00a4017802b08da120444084010e961d1436b87bf02ca19b43338137112215842418f590c02227443a85df07e60fc4019851d06662fac6ca47878ada219c7a486668dab44543a04699912e22a4451869910011b4e014802b02761b4c36a81648d3321ec43991b90bfe00b444e88710f0e221c2378fbf0cee224417286990fc11e1e2b28029005a00bc32b87a706e2415c448872f1dc21e1c0ff84da90e746e4014802b11fa173c23782e510f621c43f0888720a604ec26dc2f110bd065e2af84da832b06540cb807890070bf4401486d805a00bc55444db805a00bc28384da90d7173416546d58daa0f9c3a2924e8da717042df8029005604ec0b28d490da521a61f3924e90cf00a4017922090cb17e426e4219805200b410c480b82220a8c3fc91891df1025605f81d510160252007c00f1f45218600788ca903b003c40e4859801e3d3a42bc00f1725138e00784e28e9b003c3a64503801e140a429c00f19b90cf6007833c87ab003c1ea4123801e048a425c00f239121260078fac908b003c76f4145801e0512232c00f08c9210e0078c929067003c64d4831801e31aa415c00f1d41209e0078f569047003c77d4027801e009a03cc00f00f120662c887e2900706ec40148179a12084c7134803881e3d443bf453b839a3ff40f6864c8a6b14d429d8b610cc90fc61f883eb06911ff62c786170cfe3ae476147fb801e0d9c7cc47f9822203fa3dec4a90f7901a608d806880ab037402a47eb807e30ca2b4c56924b50cfe763833e8fc7185c76247df8bf63c5a1d7cfd3075d17962f280a48fb71984746432f8b220cba3e2c5f720251e9e2b48ad689e317cc27840f3821a03ca00ac35d0029074e0e991ac8f0302e48ad47798b062d5a3acc0811fe91cb60408fee85230204148429781020a5a149c08105251cae095812d0c991ca632c92248dc3195463f45d1805e3f1a2d5c563237503ce06c80f28af717442eb84288a3720643bc86a889d31b8479a92c889cf04b48a484e70c4a111a273c12d218d100e17982d3052b020414a43fd8a3623321fbc00f17610fb60148c64866b1ad439480a9000e0cd218ec30b069a0c721d7c12d06c6113c22386410c76190c13d828707da0ca21a2c33321350c9e0078edf0b6e14a215cc0b10b4a0bfc7dd42a7817a3182130c02b005232c2052c12d014908ce1b78585075108a615c91890209085e11282231c9503c669b8d3104423512035cd8d02ba3422011c01f0046053a034c1531e15019e1a9831880cb044c0888e7480b7044c080404f880616fc1fe4035801e00d201bc00f01aa00d676f8fad0c8d00ce2b9851d23c100c6007804317e9005620c804f00460d12009c2a32275003e10b80f110562184007881700260c9c0788031006e22c4415884504d60bdc01982ad1f2a22642528014806700c4078882b001f21140078013006600d414782e51eee208201bc031001e004c2fc83271162227c02d84a3093a200c441888905d23d9a018c21710c1004e10b808101e201940188013006a00dc0348067104e21a487284e909ce15cc0e3884310ca1ff4130886b04a201ac43685170fbe294c04981bb19d101ae10b80f100ce209c01b88690ffa00d4872857310d609442c3808109ce141400785f31e81019e01a803700ce43944494067900608cc00782e90452003c174857b01e2004c03481c7075e) (ReplayFast.packedGroup 6 0x25f22afc55f0bea1dcc88b491792be32744b14811902225f2489ca530a0e2942487c1151efd242e08a8c5e91eb00ac0178029197522be01f88ae9197232c6aa81111ad923b64768c2d160107560e881cd03a9234646881dd03ca38c2478c07f115123b62868b0891d3168c7c848c9822a2322471c10f256a063a02cc02d09aa0d5402c48d19c4a077c73c48cd8a96080c80e48cb822e04540868da0917322e469380b719b5232608d810f1aad23060d9829483df07bc0fa8294917302f405c8ca8916f217c79d481f867a0c4a408c251137d2026417825110091a664088809103e1a6440a48b1822a063a457c0391a3d22ae05d80bf194d22a605486af172d229626885470bd6407414a489f807e319a44ec97504a226da405c0dd1015226612289c2912f18047604893807600ac34a88918d82111c20287a288331e8c83790b886bb0d7420c812708990a0620488dc83b3020414085ee83ab22440ec81e303aa38f20ecc8911c6a0764729489183ae07940f08e38814f063c78a80a6863b434418e470381c24b1a380c1dd057506ae0ee82a322ca1c0438186c10dc606ac07f488d821a0a8c00982b3a3120aca444d007004d1ef61f387bc902f0f9c30947a5882605843d244298c5610a23daca3305fa2752390c15902b632c2209c8b90825001611180048e23054c0a88cc08d533b74460427d892609f22f8c1730d1d09f64e5827c8b7f069c421427d8c4217fc3248fb704f908460ee81e11c4507060e08211102d15ae24b8476891317c467d427d894621c213cc90904f2221c496827d092616fa13ec5d90aea19cc33a82770bc2400213cc27d0ad624b494185e10bb2173c13b86470a0a12742e782e504f200cc2448887111209a43888919122a244c485890f0c2a1aa439090a48e23173c17282790066221c4808929123a248449986a9257247ba2b5c27d04f2221c32c888904d224b42ba85cf091200cc1728901124a24ac49481ff0ad60b143889267123e0f14792427d911a242213cc9090bce17842f585ed04f209f44468ee10f692236497888d110d13fe1f384ff20351e3e2ba86748b7f327449745bd8ade07f432983730b2616f43c7875d0f823ba42df90148b7b17242de911c896312c4347488984da246c44485e1237a0bde48482f7120d223611889209113242417c8932910f09b448d488387d23e2c76a47db85d207fc2b789c9058916a643087da8707158c3c2873507064a842d445c78c46171a440c12f01a60fda43ec4a1123d0e2e0ff838a90f7020494e4877a01e3dc2007c041001d21d6045808d049121ce0678361232513862708d6890e304c4223486d81023fca435c02100360832434c42d1da64b22433c461030d02c62d280b0859704ec1658fa10f39072e0d281ca884f04ec21348658a8e19ca42fc6190c2a185c51248139b0e35dc6b38cc11afa356c0a981969003024c2b283711e3e48ea0f6c04503da01e2058c0b11f211f863a587cb1f010cb61968e80870f1cd47ad869b070d1f5676987c88cef19dc3e9cf0d08ed1bae0ff92f888af115c66f8e0f02c635c222bc45702be1baa3dac5e104de181c77947ad85fa241a2a1c2e70a851e9e3d38a93146e0bdc4eb47a78f4e26ac17e89e08f4f0bec17c899c8a6304ec96642ab8c320aaa25fc4bf0a611e6e8bc917b029d1e1e85f87068ee301dc03984468a8707fc2b885428e973ad47ad813b23d611542a0886a8e73181c14844578fa636221c3c3710ac60e1c22b473784de06ca387c20105f60b22308c08105e219da277cfff1025101e3088f330eea40c427784070c611bce0d9829084eb09d40a182dc8dd735c40b08cb88daf150c36ac5cb24691b4e03a8ff68d7307cc0fc82948d3315b48838f028d0b162422246678ede1ee228ac515256114de1d984a6887b0d3c7a9405b822610f43da805a870f12bc0a98386870b16141c244ff8a7214dc95e424589fe09144cd466581ba0502309cfdb090116ee24086830d0a3d84824451b8a363f7477344f78eba1d840decf970e5100160ea86130d66029c00180050379138e0969190820b0a8c08244dd85f641aa26dc1ef052112063e884810d05120e300864689031f443e490470902410a1dbc35b076e470a240c7d10d0a137426d84810fa2163c34187910c2e120a26ec4810fa23db43c88a3e89b7120426d42cd84d604ec16644db8fa2414426e44818fa21e4424088fd20a227ea240c4db09c613dc33885bb0902188c2ca85c6890312043e88f6d1591171e2ff851911aa1bac779864506ce04cc01b45bb8fa212042dd44f789c6136c3e887c90b9e13da2ddc7c90f222872271c7d120a21e444fd44db8fa2414426d84dd8f861a0c34287910b7614bc3328a4289b71f443e487c309b613742718ea90d061a142dd852f0cca120c52044e38fa2413226ec7d10f21136e3e887910fa21a143e887c30a5e136c822868289b71f447b68a3e890312a4228848108f1120e5148bbd142912063e886830d0a185c3c88ea90b8e136c24087c920a2173c26e90510905137626e84e30276245a2e3c7d10f9213de3c889f889b7136c17287d10e26171c3c884f7095211442cfc3c508ed13de3e4866713c5136e17287d10f921c4c26d86670b8e40e226dc2e50fa241447b687130b8e3aa434187910c2e199c52984f714dd120626d84810b3e)) (q (ReplayFast.packedGroup 6 0x45fc31e86250b4e10ac20283810736069420884a3092e12840be919d16f2433432d80ed2472053c00e809711562324202826101320392130ce4905ca090c58441a597220dac22183c703da0e6c31e86250082002400783bd0cb6125c0f982d32471039618d818e813329046c240038b4e00041b580690df6169c1c280690c4a000431e80e50006190c2d3849708f2196c1c784a1174a3c1c86688ab030e204c13081a51c92235a001c0690ad601a4312800101ca190c1ce8381119210140018e0719ca02fc04c4003800636c467d8de5017a2ec2001c0c100060fac0c740038182356c6cf8ccb000646621f5c6d90d821e8c0808bb901ba32ba18dc6d90db61b0463b831b23662ee4690431b99821e8c6654261847628e2072cb9f01ca3ed204ccd7719ca375c5d48da8812f381c6bb8ce51b522d8469640018b7e1314000400b8f460cd43634009892e11e2000c4170001000e63b86db1f790006034862513ce11042d38405000236a437d83eb072a098401d8ce51aee38747038e17021a1e8c0f180bf1f1d000603485a707d6110437d862513ce101400080031b0a33ec0ae8b9880070e6c1ca8897088218944f38443080a030408783810b4e1bec0018d191b3605745df40038182043c01d85a70df60e5447a838103c6025c3568cc11b260d54350869f0d2a1bb463b871d0d8204040018009001602648b4831b04a235e42838d69037e35f2356c10f00761e8c0ae86c7235e34421f5c62508ee11fc32f83ea812f030408785a70df60e041ca8097177e330204bc1e30182043c3d188930d820d5436c8f0b1a2100064f38ad7199636c405e89e70b4e373445c81e300021b7c785400180521ad444f8dc700020f641db83a7230e3482000c6ad00520e041ca80971b8a00048d743eb87d617fc41e4bbf831e2ee636c86db0d8231dc8ba8100976f043c0c74bb1821e2ebe06e805102012ea63d18fb923312e9e06e8e9e974b0eec5c84b1795ee3b1c56247019b321e8c6e546f79ffa2c5a08bc1170e01171e2ba85c6820b043c08245e58ac24b5a1bbc10d21e10abe2a682ae86430ddc19045cd8bbe1792127c5cd049d161e2c386f689b30d9c01b42b589b20ad25d1c5f521312e7e09690c487db02f41f64b638cae2d8a429c65f10a5140e315850296af335c1098dd88c83054c5db406980d204cc1b3844f1942327c32086430c76104441e406980d2169c5ab45bf894216fa5abc3670942436a432c12d23b11aae2ea886481cb196c05240698b4e0e140348b9f06ce04b422786250d5604b407d80e516ad2e7e1b3865b025a113c31280a50d573f4c2a9438589420f62034c3850942169c5cf8b9107b20e044558df51c36366473d8d1723321aac0344b9f86ce2e7606983de9727105c0c3433f95ee0cfc7d7438589420e142dfc5a71fe10b4e330814705aa0b4c40e85bf21f10e1625085a707b22e4c7f280d30882436c8bf8ead250a141421583849737397c6d882a31ca92e666d88b97987636125c9c6250102191a5c8c0c91fc92de633090269613169c5ad8b0916e309143ea4b618f461b0c3638c770d6a4a2c1288472800b381c69680bb0009199603f866496bb03c44834b578e5a0bca4cecb57133a35d40aa8d64933b2d5c0af899c96af362c70881511bd92c7e08d810f1b6d2c5e0f381cf04de0a42584cafb0f2725d4527869d13e516b63c985ac920b24144bb4a139c36345c0a98df491cb03840a743a5874a15640d388268e232784703406b80d6384a241c8e50e22284c6b343298102190c141832910790c3e43d830f090522e6665815d1ab5120e8a290b1090522ae45588b896073b747f24b0182c2057c6604ad7822a043c6ad4aa99bea36640ab8d1694a30b9c175897e948702e405e8cac9483057467d40059c0e34b451e8da9000a37ea51ece0d1b520a946fd48e99f3e23a2390c4930b4e3b743904a398346071a514c15102be37ba276c4ed1cd5289e0438eee943b17542f585e91061235e343855b07361302455c0c11155204e4098a1d11ad28960ab81591a11287640981511427057466b44ed9c7613b473243859262249c48f85610709281e15482a51ce50a866e18dab054236e2502ce1b12a33a240aa8df4927b254449e8e1093cf0204142864693cb07847bf49a396ba39aa41ec5ef04ee191a063c0c70069130641e84c0842f366470d81511be903c610b80f1134639724f1d06705e527866c281511bc90dee4f0837b196a05846bf49e19bfa336c0b18d6a920b141c48249d785e6232a457c111115d0dee0ae815f19e502461bd809092a3254468381531bd925460aa895083973bac0e549d593aa380a059c20b0165275667b815d1b05154e2a3855307490a3e1478292911344bc13a88888e6f082c013428f8e6e0a3a4e4c2d105e50abe2aa82ae9357240412889069347089c71b49a188c211ea4cec1591ba9212e425829292fb018c02f8446915f0a940024363807622ba194c363061e0ca20e5c1cb052920f641e8d6502a632fa3d2c49d08f11c862528fe488271e942098721199a3572343c68717422f3c5cd8151173d25460b08cd4927b338c0ad8dd4927733240ae8d58842f085c078491982363c4a48bc0ed05a24b1a465c917119635d248bd21f02c2057c65f48cb9276338a18fc5a7063d232646488ca863f254418f4773922e) (ReplayFast.packedGroup 6 0x191a467cb89128e2dac5c38b35151e2d246e78f35154d23262eb85df0c8d22ee3908af491733a446e58e7b1cd2202c6fa418d91da2bfc0c68b0e915717ac5ca8296915301d403683de914f480442081f70c95227e2ea85dd0c9506860d0916c913301f403f8cac85af43bc16b820b01de009a44bc20701210cae1e2859923060caa31fce89176a39a21f9c0d50b6e0fca31cc63f0c7217ba3fcc2a30ff1224e6698deb042a377a447c08511c92236070802690f721ec17682eb12cd21ee4cc82e71521035e5ba8b6d152228d409d80d690f310b449f483d907a24e23f0c0d50fc1204e0898812907b10cc49b482b819e1f82409c11f1b411c8e3918e011a5238246d288af1bed1fb608d810f1b691f868f28fe92181002e204800a8f47386c0b08d168ef7386c0af8d988edb217c33f473799fe331c1528cec8e471c8c06080b91a691c8e70080bb1a511c7605c88a88e0304446d246b78ab6021c7b74247838a091a0f5c1eb14711ac630b861914451ab61f48612800f40ac00346a18b064b3221ac6a1158210d456e46a795ba3e3456046a1886610b4566463d85f224222b3c567223d17462fd911e866b163c59940078ba20cd40034065963e01946d34117857e045a2e8ce8905d30ba4528896305da2962174c91b12020ba449845bf857e0af429b45bb8bae177c322456b90b2191229bc3d3079e01e224fc07525d512260d08606866b052c4154007866a386c744800712a205840a38d17019e3bba236caf912ea0bb44934007924a24cc0038930888302e44784335866a296419a8e8915da2b7c1eb9265066f30f406b89fc866b0cd45258a4d14b6250c52443359d120bac49982eb124a0bac003ce1b1d36129c08e83a70a6e0eec74b8d51069e02e4454818f000e01fc36c86df0eda1c8c19a846d066d00d601a8a9080b32fec02c85d11851104649d8da68677295409d8ae8861f2a4c64e8a368437148c52689f104362baa13cccef1af605746fc4035806a2e2a12ccb89151e086c51940c781de09cc39b82e2812f0f1429440698b364b742dc403797f60d541a68c8e806b086c51a4003892e000c01a805d09a2132c03081b30c4a15342a384410946128400883df006e190c2dc844118c620fc19d40378a9a155426685d50c8e16dc618882f1136222c43f8879108e0bf430a92d2806b125c00180350d561104001854d0baa110c312847700d200dc2444069806a0bc400184a30ad6004201ac49708f2327c001c49722fa000c447806905e617fc251809708861894220803480d30c3c001d17d0946125c034849f05e6025c221844105ca000c52484110b36096412d85c700f2231c3f687e1119d000e0348097093e0bcc47e8bc90886189422085ff018e15d432d80010b7610442cd825904b648e403c8b9305ea3c1c13c8003111516ee04b849f05e6110c31284410bfe218c01ac03504b61042034c09700d20bca208c09711fa2f242218625088217fc06385750cb60c1c5c985b1247101a62ff88b300d10ef617c89f8861f000457a4097894645f404b4117857a01e204bc3bd08860b942dd81170aea23f404b8a49092e23545648615124221fc23b8ac31d9226c42cd8488812f0ef408b85bb012e125c2ba88d515e6185452788fd08ee2b8c1e283e7156645548874097892e0ef408b88fd0b7611dc1e2830f123e291c04b832985f227aa187c65b0aea163c46a84430c4a0b94208863d0b7e00cc2a78329061d18f6573897313e218548f782f90e2916fe2c784f306e63d8424082f912be1a9c4fa441191aa218c52689db07ce186488782f5048a166c97185be822f125c23c83bd0c4a11d40528d990102189431684050822105c783887b0e0209dc71986c91cf61c2408b45bb877a296c17984970b7516fe42c85b88b7723f449982e515de11dc09d83c5157e353c4c0876103fe27fc7cb877a8a233d7475e8668893f125c000849f16250ef624b8511077a0bc42b5c001093d0ca63218329203d14d63b78764893f2b2c52a8ae9125a2bd44fc82f900050ef624b800115960b940008511077a127c58843bd962212841de451180022c4a24fd0370f723dd4752849f1c3e13645158f7113a113662fd83e720863aca24fcae90bf60f9c75984f30c3228421decacb09b214441de83e7093e2ae2288c4d90bf614445438b2f206e163c29a88ba89b313645bd451189b22bd47b187cb0b7513661f38b3b093f446c81b44898a7e0f4c42c43eba0ba19b44bb43bd950e0be4515433b9856132c26685d5077a01a40238a3b11d50c7e2d09238846f455c57d422da3661ac423940c78082031a0f6c5a704bd069611682370ab501a6312844309b100062d3800106ce128419d40018002177426584cd0baa01a42d381a506ce1bec0f684c519462eec5ee8c1d02ba0c7c4828647050640a21dec5dd0baa238432341ed93ce45220d2c0010b4e0dac812851103da15340d288db00f2155421582f1219a2e9424f824700222dc44534389a0522402110c8ff0442089469943859caa36c46c2888d1cbd0006262800086371c2435b42d39b2234340ab8df084c312246c241a5801201a2000c5bf082e0002072c245139a226204bcaad148e2ac45598abf000704ec40b4001800218f431280690006025c208849716f2021423c90bd0cb60e2204bc0690ad6000432180690006))))) (q (q (q (ReplayFast.packedGroup 6 0x740a2849d06061c342528f9f15c6195c57a8ab315e626dc4ba826506e615940fe92450eb9051600e84a5003a07ec24e8b170eae0c140a28ad483f707ec252801c83f72b54527801d053a07ec57182b115ee2bd409d83e915e62acc1b982aa856318848de8144855711643cf837e853b2b5400e84a5003a127414e830502890a767cf801c828b293c5718ab313e626dc09d83e906e64a3c3cc408995f211b400e814501120c0c3ab8af70be612940fd829c81130074252801d028a07ec43d80890be60a765718f1904c9022657b8757094a0bd4182808884cb2b5476a8ab2846f18cc14e8406828b2bd457c846d0ac20074252849d028907ee24e801c828b2b5457186e7156500d62f08648803b249c57d8145003a07ec155814504ca15dc358801d04da1984236803510c2081440391c1046d00d64db859100690aae1328081003a0aac178867a8557007413692930d6211b457c89b712ea2b142b785910ba109960a2801d05560ac4178920b04c90ac600e8145055609b42368265100e04dc57c8ad515c62a8c24587b920950aae15581fb85e207ea155c46d09362be456a8aa315664b7c8254237826e2b545599121046d09964db8591059107ee2e78b16828b2bd400e81fb05e20204786801d03f60bc4905814505e2482c1368081029619ec16e87930d620bd479e87cf0f0a126c475425986ea16a211bcae307d211641b683730b522aca0fdcad515ea185c2368af90b0615842e88ac4806b2b8c7948af8803b293c57d801d006a2c5c0fd88e50b9d07ee327801d95f600d40fd801d08e223f458b401d95aa0cfc0fd801d006a17fc2e7885b05ca08dc24d825904ca4b9c2c4833484cb280c5188a0f06de2ce212cc983132e3abc4c341fb92ea0b9c13241b58cb20c9206bc13b161500d65278035171628d417c80d710f62664973858f09362cda01acafb05d600d400e81b503f617ec50d8b470b120e820dac33f01021ac417584690a32188c0da864b046e0ab44f9826b05620aaa0fdc3ff13e500d601a81fb061e2bda074c2fb01d21c3a01ac1fb15ee09640fd8af71d8e29d40fd8af7006a160c0fd8af70ac20bac85d41fb88ae2dbc5498b8907d62e1451b826b03f50fae22b8a9317162dbc00e843b1702131c51b826b0c3e0fac5a6445788ae2a3c53d92c90f961a5c43d86911521115e235866f08ae2e1c58382eb0b123ca45b9849b119d115e235866f0b0619fc3e58eb508ae28d4974899888af19bc22b446b803a11ac5478a7b15224b243e5869708763fac546446b803a11ac5c38a3305d60ffc2fc843b16f911ae3588655003a160c33f87cb087611ac5b68a3516fe09ac2638b4b07ca40f2235c6b108af160c33f87cb0d2e0bac348443b8102188c28b864483f72e2c5a690050f7e07ea1f5c6530bf60f948018aa687434b9c4c7409b8c461804886401f840a097200ec263003a1c84310801f237a2bd43ab85cf05ea0c0c1728927093a1294044cab315c62b5452789b706e60fa421d401f803a127400f875705ea0c0c4938ae315f2293c46d89f2803f22ec00ec92715f6115c25f9127097e115c04d86a9003e00745bb84c0803b026c22b84bf003e1dc476e897d0d520284777801d01122ddc4ce83c5094e11ac8ff85bf052a232428e81b2803f1dc476e897d0d5210ac23c847f093611742bb874d138e007c5bb841305ca444412e84e30cde18dc7e8839520ce153c17a83eb1e75007e23c849b12fa11fc3a689c71dba10ac1d08eef0a9e007c8c086b10e161ed417a8f3b08da0faa3dacfe920cd138e343872c897f138c22b85cf097e23923d3cc471831190660c8641180112fe22b849b1dba138c2ff88fd1e3612fa271c7711dba026c35484e305e647444ce44e38ee23b744be845701361aa423f82f30b7e138a26ecbd5181d0fae3e687cb0e9e1a5c1f58b6d166e2e0c19984dc8e7b363470981511bdd138e39e84e30742104a39ec54f23a20a3a337c6170c2a2da222bc4570cde026c35490690e791e4e44e8af48e7b11e476e821710ca284a337c4570c9f2bd42c18ae315aa14c452744dd96da1cf45a5445789362c0a1bdc64f1c0d05160a282c995c62b543a98aa284cb1e4c57a41458b06415204dc92715f625f404d84a7028a16641328661103a0b242e788fd0aea11dc16a8efc859304dc23688ec84cb026c253814504ca167c47e4265813604dc1648a4e828b051457d41fb85d6158433741458136129c8bf87711dba05f4354814503f6339c13388f71c3e13744ea41fb828a45fc76e817d0d52339c11b88f6828b026c253917f0ee23b744be817b02fa1aa48ce84770afa0dd40a285a9103a099467381fb06f6115c26ec89d0f6907ee1ba857d0cb60b541dc855a828b129c3b88edd04ce04dc57a8ac515c62b5452789750b0640b43f182e70ec21e9c7cb85a503f5026e8bf8edd12fa04dc354865f08c2126c0a58145160623f404d84dd15f5026e04d89d689bb293c26e82eb15f1137656a89b70c2e1372476cae315aa2be44ba879d0ade1d747b087350f8619b457883c50a9e2a8c18a8371207d0b265718ad515f225d43ce8f610f2d07ee09b824903f6455416448eb95663b3455144dd89ba3adc38748e585ca2b5457d8ae3149e08dc3af477b8ef63a221f5c3eb0cda2d1246dc26b204522be05d88ae91af020414988d58bc2) (q (ReplayFast.packedGroup 6 0x25ca074c02307e9035e12889b28067022424980d704ca022409c80e914e22a5c5418a77090e2a2c1b984f30eba1d6c3a2874f00662a643e28ac7062a0ccc5298081246e14545318fcf152900ce39a91b90b9e298c17281b5152a153c0198315035208744b441b590ba25a2074c13901ae099404480e9036a29240de8a67150213cc7b087d113b906f6044826501ae04e407481b514923ac45368a6f246e15d41f38a5d1f9e3c04535875b0c0a3d920dac29d037a0c945248a5507a20f942438a8914c217dc2178dcf0f9a1d143ba83fb0c620c5418b85051e8e2a12074c0e9149646e415589df148d04e606b8a5b0112099406b81b5046604e45338a7315020b242794139864a160c7a587cb1eb604e42798a488273160c7a587cb1eb61f343ba874f0e8a0fa45328a6f0bee10bc9048ac719161e743e2901b1f4e0d44185850b0272093a155c37306e22972119c0d701d202220dec48714d106d68dc81b514e2298c5418a77090e2a2c279875d0e6a1cfc2d5856904660c541558a94836b06f40da42ab86663cbc7a341bd8b0646e42ff81bd06e63f245398a5f09e63d543ae860b0706146c53e41bd837a0a762438a78837b46e46e787cf0e6a121c5308f4512c906d62c191b914ce2974243875314d103a62438a4c81af022424982650112035c29180d7090e03a48dc853d036a06f45688aef02762c4c4c08aab0b36171c0ff857116c62c320decb31164e2c6c4c4813b03fe285c1359234836b06d42c2829d15de04ec26b837303790a765a18b4113222c741f488c4836b2cc45938b1b1002262206bc48701d2035c14e82ab056210ec2c7923715a604ec1b9897115ba06d454f42ab81d2121c06b829d0102185c155858f05f60f9491b821b06e6443c17c89e9061e15d433a82e505961dca187c13b161e25ec0dac5f705ce06d42a142fb8b1e48dc5618a9d12de0b9c165c1ff0a86172c16542ab853a020419b8ab91f9a25b45588abb153604ec3ce836d0eb61d143ba8334853b0a7415582fb15a6135c3b08f9712e24ba44f742fb8b1e46e417d813b09ae1f8c3ae82f913d2257c17381ff0daa487217dd1b915420dd44b9857109920b9c0ff83eb16290aae1978ac10efe0aac561429d9572173c1728aaf06521d7c55840d7890e035c14e82fb061d0a762c1829d155d035e8dc80d707160ffc2298ad310022a7a229c1ff05ce114c4008f4513e21cbc76b91ee88a72a844f4826b05950ffe2c1897312e204ec23187e287172ac44b688011535035e2c18aad15822b0c7d5896f0276035a1bfc50d0abd0dd65748ae70b36171a197c2f913d9035e27b80d6861f2b4c09d83730b062b744b892cf0f9e1f2c75a872885f7373c3e58f5b01ae086a074c48701d2270c4d7858f061d03a624380e9246e080455f85930a7a2aac22c8571130103a691b80e9090e0dd417282e71dc225b4197897105f6185c1f2877f221e1f3c550899515c90cbe56585cf065d0dd61ba838b05f608043bf875f0f963ad4793925f05f61dfc3e78591140248744b0432f85f6451c1bf898d02760cbc887437f85f62c8c1ff8b2081d31de4243837f01d2270c3bc830e81d311ac8dc846d08b604ec22980e888b746e42be845305f6080434087410f52116c5698c8b01021ccc5a9446da372451c5618ec908a70b946e840e981d20bec100881908a62cb21bfc4870ef20dfc29e846d139e27144e99089118a2572236c2011556158c22ccaef15a204ec36b437f86fe26d44d689b107ce23144ad437f8ef20bec1bf82e712d625bc4b9845912e10dfe17d820106ea0e2c30b877f06fe1f2c2b1928116290dd61ba8aae88d72afc5708aef02760dcc06b81bd8eba1d840de8980861f26d44d7830f1365116e765813b15d5116630b8f6a88af384c68481531bdd091e1018246874302041d04407892202221ffc13b10310996044849104c90f7617c89fa8743045c32443258c1a185c54042658112124c1328089090e0c9458c8a5915da2b7c55e912101ad0c9624383a107ba2a2c5418a711daa1d747b087350f860f5c3368325152a2a642a783d1062a3f0453143dd949a292c7588a4687430e841ee8c9707430bac1ff813b080e0e844f7443b941a2cb2203c2eb02761d7c3ce82f91ec21e5c4af43ff890e2ac456983eb0efe1f2c34b8eb50fb625ca1f5c2f913e10f761ee8ae0836b17242e185cb036a11621eecabf01ae3d843cb8980874309ac17c8ee487172b4c4d98ac106e60f9c22d437f95423b244d643758c2e2ac476489ae86db0c5c96187470f890cd619a8ab4866f282459243358ae648aa132c08909260992192ced51ec21f0c82f430fa596035a164c3dd259d0a762988ab084cb0224132848715c22b7c14e8b6514fe2cac1758510853b158414e8a791ebe299a14ec2eb053a144459e8a2105f21fca14ec2eb14162ca417c861902760a72158ca19167d0996044826516320f5c5898abf0ac2121c3738aee84cb02241328a59090e499419b8aec85570f7406b4265811209942438a550b063d2c3e58f5b148e3b54526429d8ac2160c79e8fb10f961704473426581120bac30b8265053a121c57485610b063ec41c585fb1319099617582f913d6373c3e5869704ca17ec4f6429d8c2e04ec8044265954e1f1c56541fb8bfa1bc20a2c7cb0d2e440a044c927003b02240a29127162e) (ReplayFast.packedGroup 6 0x112c7fc801d219e10d40d541c584860114040862b043a07141038843085217bc138833c80d3039c034420d9a1a38ac1098e5e835737cc6e48e8f1cee202c733406580ca069632d8fb28317199c96340658356019487e818b0946128424b8a1300120bc42c6418b80ca43f411d40b385e6278c13688070165019603281ab01be103a032c1a5031611641068405009606ac04082f3001214f41368681050a0a346fa8e1b1b9635440328e7b1c663a6c20d8ba7017200b40ee843d1d2d062e10684a1094606940d581870102120c509828504fe473400482f10afa0cfc1838a13071e062c2ad859b047d08360d281ab030e020411d82a306060c14345868d05e60b1c2be83930746021c35b8a27041a01b4841826f24950a8e11d81a50546116651682c6854708ec0d281ab030e020417982cf05fe0a8c1428a2d0b86126c1bc80cf105619e42da91d90b2a01cc33642a3945a085a11dc0810356120c13f91cd091610d400e41a58356069424b845902ca0a8a0d2c46d02ca11b413f801d035602048e684350915062e0d2823b031511b60d58459a3ca120a207c217145a120a201c3d90b6e0354795807704b90c6e87990d121c50a8e23b8a12847f0e6c86692010ab608fc0c5424f8da6085a0d5c1370356128c250849705460bc412742a38356100c13f817d02ee05ec040841b1e0e46741468285216601b47198e911c3639ec6e58e9b1d2e339c8b28a43069e1e1a0d5c40301c20a3413f8285010245fc85980df02fa05ec00e82a3093a12940d582f101d217bc3449167258d06ae7cf807300da339c02f807505e646740d588a922ce165c236838d104e43941d2819b0a5a0734468821f086a3a646a68e2d1a263a4c26a86e48547100c859806d19ce037c070828d050a0a8c178831b08c219c425383b9258d0c6e163831a854705ec0be80df051a0a14179919d0296129c1d3840e83573a4468b8e7b1b9606ac151809313d10c6e0bd817d010219cc2ba83d9074e0c6a207d207063738cc7488d511a2e386c73d831b1b95100e20184a3240e1452201d2070806103c23081370a2a0bc422c4515803a098c21a851488b31284127440fa33a100e0be808108b20bcc942817b02ee475c67390830806103c24f44598ce6116494245c38b86129a340c0810d011b4e0b28a128b530eec1ec42a185420a8c2d446cb8546372a18dd18706364592358c5510aae152c23087028917122c70c46819e0e2e3a1fec54b07f919fe0b988b88cf322a41ec8ebf0bbe0a22337c45d08f119b60e6849e85a7039416940eb8bce03ac96341ab9cf638cc6e58e1b1d22043c0d546678cbe3bda2c5c0e51d2112465dd8c1d02a6300a0c5c37b0b1612440c580048b9716641d8855a892312442e588af1bba054c678418d89961334293818d1945058e62a8ba1181e058c5e846598f463a22327c8d3183118d60698ef08c670e6c1c7846c8a4339345038dc289ef1cf429084f71aed18c62098461119518161b083da8c030e741ec45fd873a1f5a2fcc34d06a632322e8c3b917390ff60d183fc8b9734940a98cac884f109c3f687011c111646000872088af164422b45c988ee19e22e3cc1717fe054c5d945c3877220aa2e0c889028e009a28acd150a2a386222dc45b0a4516ae312843f2065147e31285ff0a3e000c32445a9855238fa2c8c5912466375a2c8c15502c2335a2c6c52308b6086c20f92ad0f963d6c2798d4f1491162e7068de902a6340a2b9c2ff0ad308147d4455f826e093e10d8523083e116c1274543a2520b6a29ec009042d14c68e9806a8a4328a40ac8dd680d701ac28dcb0119ca058c6bb451582ba365a27bc1551acd138e6cc8df502b23a2221dc43b0d95135e1108e5f1c76089c69c44bf9c5239741098d0a87fb071c1fe81ce893f372c7288e7b1cd222bc6a844919b3e054c665448b9be6054c68a446388c6379a0c5c42703161c8a236c66124fd08a60888228885f10bc47c446b90222c3a0abcd0702ae37b2231cd9d1a4637844578dda88b718344dc4229854608a222cc57d2209114e6958df91b4e382c4578e02887710ec65e81531ac510ee0ae815119a510be2178cb302a6357a217c15d02a2333a213c11d1025107e5238abb193a27aa207c1e71d4e3cda1ffc3ff1cb10c7e266831e881b45346074407804e210c18943ff9cde36f469f88af1c850b2e165898087f7391473e82271a810fd6897863487d70c0c3ab438784d60e1a0abc1571b150f966f78a251b190f7624f91d4875b01745fc438ba4463c421c3c3e9084d0dd636991d486db186c20643598b2a171a19bc3dd14ad06f656681bd14910cd63988f42853b0a7458c432f8c1a17cc1ac43259f362ba2187c2fd13e10bee3e787cb070e1f42158c2b113590b2e4af82fd12b50b2612889b085632aac17e89e88467101c04484930465099617686e68467099458c826515be08cc1328eb115790a764e082fd13f9099611982650539093e290841e8467022412780890466325a155c58b06661cfc7c983ad0b1a103a119c089090e08cc5698ac31b9e17ec3e58697202a25ca14ecabf15c23b547b087c320f22602132c29d12da2abc1768264853b0dcc288858f05da3f244b84265a0ee0fa430b8666849f121c5764233890e2ac210ec5a1049100ce0448491006506f664e89ec836b1d04928413985ce))) (q (q (ReplayFast.packedGroup 6 0x237a0bfc83f1251052664f80950292000e21f80028293052404a8285025a17742ea84b3088e0dac32341498bba17540a486470996134430381490c3905765fd8315099605720a4c149099a133c04a80031c9e190c141801117f60c5426588e1147620fc4a44149896602562ea85dd0c92052409590b30292238414385dd0baa1914615801103b60a1404a85470cea15542f581c4812b2fec0178c7117fa05fc5d58c27189e30dc1a98213007a02520edc1db187109be0088202848b018c02e83da8293052464f40bf8106302c05f8ba0847f0c0c25341498a8e17540a48675145a00442ee85d505061914615803684072fec26590b48293080c23f80110bba15342aa84cb099a13442ea8645029230ac7d291310b7e31243fa8c310fb21f7211dcbfb062a151c26881f12039080e83d82bf0022177426584cd0baa19140a4850503f23e941e583d107aa1fd45e987ef0fd219443f341db819e04ac0d083f6839717e45fd41c585c20ba20bfcc0f023a31c20b1c1cb1846076c612411f823e30d460b415997b2454a01bcbfb062a34bc8148902802300dc2628037002205640bf8159002200dc516917f0475056601b8011025a0d9c0e28003088d0046008816302b2474c6398c1902be2f6a008c203145a1a1c2ee854d02f605f4412823f0d1e004417882af048908fe516868708c2071423c417fa2fe056a01bc5d50bba192401b80d302fd00de2ee85d5006e192210ec1f3052100de01b913920f600dc10e828502b5087601b821d050a08ee6218c18843b00dc2ee85d50c8a04ac0e4c39d019e44d41fb417f838a435a01bc17f02d205fc0e281c90bba17a42f585e30baa05b401b41c982fe07142f584cb09a24a540e4889e82ff05fc101c64f240e1e9a0bfc1c50bba153426584cd0baa28b4343817d08c211dc322864902921a3c62881f91f4a00c41e2817f094d047e08f811d1819072e6118c4c8393181c14a41c5897a072c0e284b3039219020e2c21d038a17542ee8649040608760e584bd096a193a101c0330aaa17ac14282e08397072c2598c9e839712f40e584b50405056626e8bd517ee05645e842038bba132c26685d50c8a19241b481f9019e3e941e891351e0a1e9a0e5c5dd099613342ea86450c920da488283d11f49056e8a6840d1742056c5fb40338952123401941c98c9e07162ee85d522fe44e432441ab80ca037c0068065031705dc27b406580ca062c040800d0f1e481c24e84791409062e032800d031606ac330826d05c2154441541ab831600340d58c1f18fa055460241ab835601941ce81ab03160194836847f030e15d4183859b24c106ae006818b1409068600c805f01f5062e032800d031609b42a18fe900da42cc8418758831701948e9800d0ef642cc447917f00be125c003406987660f6a032c065001a115a032c00d02fa01940348fed233901a6006817d00ca06840c581ab23f201a20d5c00d035615dc070846121664674911865b0b364b1a0d5c9a10aea11842e489a08317068489c800d02fa062c6c7855100ca11841fa81a101c205ec2b9826d0dde051c3308081052206ac253841b0a0606942ac854b038a0e5423b41c5a03a141420385231136211c43b882e835711842cf41a580e642ca0c5c06508c206842af86b101c21664846865b0aea062a0d0c00d00d5019632c800d801a05b4032415d907e40a44bb4065801a01940ae80cb22864a542f584cb09a20a5422581b282bb01940068169143e17742f485eb0bc6020401bc3ad02e220c2006c065031a003403285eb006e2e5406f81ef210e0a52068c8e1049900de032800d0a9a17ac265854709a203bc2dc860701be0a52006c065031a01942ee8081006e003414280d1253e1e2c0be8a2d0d0d03be2a68547210216e202cc06300c222d2006c0650bd605745ca829509a2177401b878b099a0724077800d0a9a151c615880d01a20bc43558a2d16be253c0bf8af712aa354c252849d237a05f420183430b8e0e045b3842d00b1034601b87a501a1057603285dd006e1e2c2a685eb0a8e16e41b48fe10d7205743558a2d16be05fc0be801d086a171a0aec0d102ba0e742fe849908f5057603289c90921034664f8064806f01940688037050a025e60e8bdd02a2057460191d7177501a691190b2806f019406885eb11e62e5414a801105ca30ac04b82f10d5628b40348b5f129e05fc4aa8d53006e307419b8bac81a3034403240ef81de30340888be081df043c08d8be681a315342a382e50b7202bc8408fe103e6025c17886ab0ee628b4814409788b6004426584cd17e631a462482a513f627dc4fe89f50be616242b3406982fa1242032c1a500ca434c04b84a1173a01940b98169010201a406590711fd215dc4f18a2d0ce501a60328169012e128c2508497089601a4068825d24ae1632034c065012e128c0b9817102da05a450f84c500d20b4c1788009155101a60e28068812f025c03281730896343c0b4816d0355025e0328169043a0344225825d24ae0bcc2ba859b1e2204a47fc817302e205b486983ad012e12947cf878b03960d1c2f085df049a0a5407785590406081c0d0802706420c4c1b28f2a812f01940b4821d01a2112c12e925705e6025c253928307b9025e0328169043a0344225825d0936495c17985751e22025c792421d80ca05a40b681730357) (ReplayFast.packedGroup 6 0x38ec0ce802d081e381c67d8e5f002a34e405e8e6b021e06b473390630d8e03fc0dfc17b1bc906b60878cfb017a07e4735806f00ee01cc4118e3b03e2074420381ad1b0a02641fd818e835b388c016803d080e31741d78e6106aa1a7c37181ad050a070200ac0bd1c7600f4735807b044e45c435986e921ee06fc15484eb09da36c400a8e6708370474935440f880e112a130c261081b28b4734415b82b62bba1fec0bd01720ff467d4407896a39a2201c2871c4503b6076923c87fb41b469c43fb91221b621fac1771b610e660c08d388143033c1cc80a087cb07f41288586859b0be430c84811ec247ac2a085390e2a0b32079c6db0d7603ca0cfceeb033e392492a40ff81ba0aa407f4225844a00da1eecd33054a3482125c3b304950e5e14384e4853b128c0444245801a053a047c08f07ee0eb20a7c08f07ee0914097814f24f10916047907102e605a4805816d07ee40d4174824502523c446f78e7f1b8239c44058e5a848b023c0b483e4829f023c0b8816902e60fdc225814f225a2d547888129051e0a4c28e9252829f402c2e782e90eae053c072847f1cf9053e225859b1f221c2c1d983dc811f023c882839702ca2672047c3f70356173c04782452416053c23d893d02fa1d5c70a829d05da0b2a122c08f07ee06ac2e782e8829f0fdc0d585cf029611fc49e408f87ee06ac1cb893d119605f40bd81770eae0fec047849b092e0fd42158245000d023e070814f18ea39f4046808f0eae03942cd823710e90fee3ab85cf04da0b6c102912f0dde0fec2348e451cfa36fc15489a712b226944cf86150d090fde019912701dd0fd624381ab0b9e11fc318893d22fe3a121cbc4b50356173c23f438d872e0e34109418d9266063449243cb8666220a1d1c08123ed0576911916d02b90e4e312884304a90e26770828324e10d7e12889a8868714c427b408b8116472a083c107004d0a0631280810c9209dc1404011802218ca19fc0110b5d03ae00880ea80cb004403241ab802206aa19ec0110b950cde008863883b300440ec430f80221f82169c01110550b260088916856b004491c42af80224b1a151c011173d0a2e00885cc8513004427340a580220292140c01106bd09ee00884f484df004414542578022470212ac0110e59021e0088086845f004411740ed802203b2129c0110511091e008827a847700448624237802216d211ac0112181038e00880e28457004478342138022156a101c0110bdd072e31283a0831b24b47ce891e82ff1eb4484416385d629320adc30f13690566497891b193a24220a4d12f0b81047e2f992f30f7e1dd432985810a1608dc27840ef8952123411940d783c6094a068c5fb124102fe164896e815f035c4b840358bb200d2053c4bd0ba1025611583fc80b316ac28f40498b42091a01bc0b9014d004664f803700be004402e804900b200da008c03700be018c00884b5089e00dc02e80171dde02bc04a405997a6004402c8047008a010c2668c9917e628ec1408c90815f12d401b805f00ba018403180110aaa17ac006815b0a86020a04acbd3002201640238043099613343f787f70fe21fd42848b66810711843cd4037810600dc26584d1012a45b489f4095812a020c01b80110bd61754143817e812f035404b4095806e22ac041c037096a15342aa808311e645041c54083806e12d4008800d010602541428b5f172a00445fd83150996253c41f894c812b00dc04a817d02f62e542f58295006e03542a6855501a2486a04bc3671091025601b8b950bd60a5425a8037010628b404a809701aa08d4008800d0bba15342aa81f50426238490d878b049a0eec0578133001d02be58284710405025601b8a2d096a020c8ce8bfb062a15542f589e303de084c4524083985600de25a8037010602fc04a4083806e12d404180958a8e175433a4083945a0044265800d09a2181c1c44037806e020c25a8a1e8107020c008854d0a8e052400885eb0996133429380ef043a3f82041c4b5006e05642d38011001a0254077828d16be02bc11a8163187e072c08f801117f600bc26584cd126224bc49589291fd6316460e8c9918d21f04041915f0eee09543838fd905690566008800d099613342938094806f00dc008854d0a8e05262dc818c817f00440068095802215342a385b9129500de25a80111dea151c2a68149006e12d42a385d50cea467411a8a2d012a02fa01bc54d0a8e00dc0a4c5b9029100de25a8011001a28b40088fe103e600da05fc0bf00221334265852702b23f840f981d1015e169c5fd802f039630fc62c902904ad025e0088097129505260088bfb062a34bc0a48c78842707d400885dd0bd217ac2f185d5210e41f441841498022132c2668b4f029105fe0fa909082bb44cc14841498022132c2668b508023004426281490022034c86b907a829312f400840958bba178c0b8816d143900460ae8011029217ac5ca82908023025410982870c8600445fd8315099605fa109c15d099613440a485eb22da0a5a0aec149012a2fec18a85eb04de05742a980cf04262194149421384de2fec18a815d0aa6033c04a83670a9a15542658547099a04cc32188e10b720af408b88a1112a226c0078c310a0e2d64417415d829205742ee85eb099613442ea87390c8d0576137839d012a190c11d815c83b71dc413341c58b12)) (q (ReplayFast.packedGroup 6 0x54007812d0266361472a80531cbe004c36086d91f7a43f467d40538042061469c4039873200860108de500a645fc6c281771b62036401c80251c0e02e43044053804237940be8053094610140128e071cd2474c67d807b1cbe05dc6d88e67023a00e405c803711c60bf44994053804237940128e071cd2474c67d807b1cce047401c871d00423794734817d1cbe118401c80a3002a101c1d384a711d2241c7cf8227039a38ea01cc0211bca0fd40108de5004a39a401c8e5523a6070201cc0251c0e043c73480211bca02e401c805300d245fc73391d319f6058472d828d1c46084479090bf22be0d3c73091c71cc901a60108de5004a381c73491d30131014e15680fd02fa2e6a010c0251c0e00542038069043e02840828db101ba020403b815500a603fc72d8e231caa00340ee862d23160a9471d81c7039a008431191630c9101de0828db1004a381c08780b9022200940828db11c0e043c05c818f00d204146d880dd00fe04fc1008665004a381c087810105ea028405c80390db21b6c36e86df0d5e1b04371870501522e9c02485930c3e0fa413581310c3e164c72a86ff050e01dc0168e2282630094703810f043e005462d8c57032e38ec79881c703ce1bd40cd8e2304221e840d785f505750446367914e820b060c080c025014204dc051818700d2397c1138e3b043e005485784a3038e09cc07240a1826e009470380b91b0a1c4405080ab8d761b6c45840a19b0a00947038115026e1c4422080251c0e361409b8711017222c403485931b0a009470390e7026e1c440558db101b601fc62b86d90db61b3463b813f02820f9c641814d01423ba467d875d054e48748a540ab9b0a009409b871101e636140128e07026e1c4405c88b080ef10141d381b703721a94349834b06620c241a08e6480d304dc0128e0701721e0435786d900ee009470387810d661b140558db1174e101406e810f00d21abc36c80b90072101c62e81051caa1e3472d828d1c46084401686a306960444006828901020402088c0251c0e1e0435786d9015636c408790f4820b00947038781015636c408786af0db202e407f818e8203399c8b58e6509f61eba07fc0251c0e05540d640ab81be009470387810d5e1b6409b80b900ed01a60128e070f021abc36c8137017201dc0518069048638ec0128e070f021abc36c80b90156060c073cbb71b6102ae0128e070f021acc374815500a6396c711828501ce074a034ce3b004a381c3c080b900d202ac48381551cb60a14073ce55054a037c6d840ab8d5e1b6409b80251c0e01de6c28711116101a671d80251c0e1e0435986e903a6388c4838053826e009470389e102aa0a3472d4049821e4252012c16d1b6205a40b881731bca34e472f80dd004a38ec11382a900921acc36286e90ff244ec0e981051ca901260b68db102e205a46f281731cbe01a40128e3b0092399c0988d39044e090c202807f002a101c8ad8473015602d467d83a710ae39941b383df171a0ccc11c8469107101261548d39044e1014089840901fe399436486c70dda1ad48ad8053038613ac3d7402580d210140b68db102e605c400a840700ee039c012804901620d2473284090d52399a073c069080a101c08080e710e2399a073c06902da36c42048e65080e00540b9817100ee039c724919f0b7218d2082c4031b090406034816d1b620d9c733840906b6399203bc015038e05a40b9827302e6397c00a81cd1f3e0392034c1691bca05b46d88137080e287c1308b96802b01dc08080691bca005415681d102ee0e12080c069034a379203bc06902fa3792034c07700d20e74734407780d20e0409b801519f6103c703837b02360a9c63b86db1e1501a6080806f00ee101c03441018202103c703410180ee0184037807303a200547328101020a37942068cfb022234e420391c4822302f4014811b080e0f6c08883a7218639aa088c03f080e0f6c1f083a710b2424c35986a30fd60d3473392891cc104160bb8e65020a05a470341059b62101c0be819d002a36c408882ad03a2397c5cd82b3020904060808e68833b101420487711ccd040600a819d1c0e05b46d88111073a33ec0148e65072a39840b48de501ba040405b81711a7104061a6803f03a2101c35286c722d6040473384050ee106761ce8cfb00520e04732803f002a0744039811b017a0e54730834d07da37948598d850132243a00ac01500ee101c0ce85fd1cd1067672a81f103f2005405089a31cc206742078e071cd601bc03b8073104638ec20383a706560f841c083551cca0c2c392916e86ab395400a80a100de101c2078e071de20cae1d381f103f2268c730819d1c4600b4037807700e6208c71d803d1cd6074420385a7078a42b41fe906d1bca34e484986b30e361c9c351916f0a26043c08e8e650c5a36c41ae8e66833b39ac203835506a23984732887311de0c3419540159caa103c70381f11c4600b4037807700e6208c71d803d03f239ac67d8015033a05f40c28de51a720ebc1ab835506a2399c73090a91cc90ebe05e81d100de01dc203869507da1abc1c09187074e0f6a0e0ccfb1c0e02640b081ad850a396a0cece07021e060c6d84015881e381c67d81f11c4600b4037807700e6208c71d819d03f2074472f80151a7206b40c08db0835b0744037807700e6208c0fc81f11c46) (ReplayFast.packedGroup 6 0x1f4434d87cb0d2e24840c686f912823b0c2438926835b247c0c681ad1242158c49887df124906b61c085a7090a0f620c6c3810b4e0f6425a81118222247c0d6818d0926249449789271da224820d6c91f022212740c6c92f126627743e787850dfa24a42bc886d02b104462ff818d0ce604440d2c4b5124d04460c6891f06de16140888929035a24cc1c181a4835b12a42ff83810cea164403b85050a2e24ac3288923092a11da088c4a9031a17fc48f81110cea164403b85051e3a2482088c91f1266131c4808563035a242430c844902221f3c10787351d9d06361c085a7031a0f620d6c6e1034b1f3c0d0c449121106362bc8929124206342438924831b158c0c6419d8c7a246a0cdc7832436166c169413184ea04c20cac5a704be02fc007418d862e0dc457e4185a0ca1202063c11700ea031a0aec00d1409041630683e7020905160a292c882a717dc30c865509fe0a6c3de4051962e014441e414d8e9e0db20a4c5750b9e000c1408f248287041c7e84141831a24c209fc26b058904d671981e71ca1005e00b83928263005c0a44097802e025a091c0170395045e00b83a0820f005c4404101802e065207fc01705ad039e00b85be818f005c2b540b3802e045a003c017000d02a600b85368147005c425409d802e1fea048c017064d023e00b8858811b005c4294083802e0f5203cc0172351019600b884480c7005c2324061802e1e2202fc0171f89017600b8842808f005c4194027802e009a020c01700f100461818017008e0f3c1e983c507a20104893859704da15dc3ab91bf0f160114008807900ba42bc859806080bb1ae40f7853e802301cc7cf87af04da197424e806300ba049414180610022050c02f406384da0a3485780f908f2017c030c0b3030d017e00b82d307020b540bd838d074a073410f8d17045a354202ec5df04da0a5402e817704c604d202ec01704da0b8c13980b3041606cc0c38321020d011e00b83cf07a60f4413685970896048c50f90d709460c0c2f882951f3e177c0b487af018e09cc19081b2808b1d5c0064041808a128c02040458946005c2cb83d1078a15dc2dc836907a6011432e83030f163e7c16f912f0bbe435413d817b008e45cc1908143004d011e00b836904da15dc149829103e60d9429b852d043203e40d8802705a609ec1058090808b005c13680810cba18843ab8255074208ac232823e80830c0c2cb87b705be02343c585df225e3e7c3ab826d24ee129400b815d24460c8c899834705260c8444640198aca0f9200bc017075a1f9400c80ef006605f496a40198fca03bc8348032802f068400c805d008a005c02080611dde099c02f817d008d017e24187e4808f090c0078221101220ea021c3430ef5006604e83ad0106198c3f2805f00ba011c022804100860184031801901ce04fc3cd809d01520f1415c847b02fa023c03284a101460b9434c870b10be03c407f84448153027402e80190fca04fc00b80e70262020c3318047008a010c0328eef0e1606848ce8101015209e41548410827f1f941fb80470fca010c032870b0032039c09b814b092e126c0a087cb027d050604187e50d2e41e43ff86971d6a0bac880902f0cd104fe3b68f810b1e22fa073c131116502761fb87e4803304c404187e5008e010c97683f705ea0194385801911f621543c887cb0d2e41e440d40198fca0fdc041866300be017400c801701ce027409f847b01f6130209fc0170fca0174073809d027e020c331808f05ca0bcc12a860b010604c44598685100904fe3f2845d03421302073c7e500be01740308063027e06840a080e7212e18c2073c141092e1f9402183f712fa020c33182330342011c032870b00ba011400b8eef05e610ec2179257085a039a0a0c7e503420fdc041866300be0174030806308f2425c260413f878a1f941fb92ed0262020c331813f08a2129c0d08009117a23644ce82e50a2104fe09888d9118e0bd47b687cf1f26162430a83c50106198c24b88c3117a21343be8835101e0bfc1748444826304c424987e500be0174021819900c904c63ab82f501061f94181849d0946218c442884711160bac1c34083915a449c3f2805f00ba005c0308063026204fc2378471075a02740d08083090504fe040929e8263020494f805d00be018489380630f3604c43f2805d002e3bbc0d084828263017c02e84b68223160c2d641058a6a12aa080c85110aa213430a8fde81ff162441c40e7909e20dc0dd88dc81470174030801f01460972054c8b301521f2c7c08ea9117d02a643f86970bf63d8c80a881481470114020859b049902862b692f121f50266310903280ef1884827406984be2d6c007405393b60bac484403d88d600f2028ceab10f101260068158807b097c007403981b21822012cca5001d008618e80f4802b45dc0018edc802700f47be400f804234e40df80211a720094703840d19f602f40098c77001e399c01c8db1021e101c06e8153054e0e041db8e6500a245aa009c0391b62008469c80251c0e1b0c0098ba7037d004e36180531cbe00e46d88015055238ec009800f1cce008469c840718ba102473283c1018608f41208235076d00560128e07007236c40108d39009206fa009c6db004a381c0108d3919f602f4009817b06f5004e0128e070072039a007c0251c0e00e46d880211a72)))) (q (q (q (ReplayFast.packedGroup 6 0x12208cc5fb1fce185c6e781190f963c3c34b815f206d04663a087451d4a1efc7f1411583c208a2088cd831af6088c68d407983e601e2087c8af0446332c0b08906821b482c0f34103831a2472019c033035503fe25a81aa81ef055c8cb899c81b7185c1f4876f0f7219ac29785331f91009612f80248093036c024902b05e200ca06dc2c7123a036c815811105ca0bc4480891b03fe03dc499858323e2242207bc48f0091036e04086730aea24b2024c0db058e01240b9817d049d012602480810ce615d4079860f010219cc2ba892d20560bc417289331202242434e891a809340ac17880492056003406d80810ce615d418280f384be06b400740db858e40ac17880810ce615142a5857501b63e242d480f281eb29541de8b1281e709242c540db810219cc2ba82c7094a0f62063c5d911a902de04080c6815f12340a440ab815e2b6a053c2f909dd015e1678056805b0c0c016401d8bae007204ec4b50cdd023e25a919c80fb124c14e406783ee023c133405785b203fa021c3dd1a7500fe147851d11ad00e674886cb1cf500c61508520805b05a416f402ba1fa05c450940218c4a000c324401d8bbe094a009c7d308f1002e0058013013a384a009c00b18fa05c46a180b70176342472d84bd00260b4c86980a6802716c4187400b803a12a40098dc100fa363406c810d0072002c70980430155002e00e84a9001600e40108e8306b600c474380131b8201f46c680d9021a034c1ed838100561014218854906823a0418483190e321afc07b402b803a12a401c80131b8201f46c6841902d200b2010c00b003a12a40188e870026370403e8d8d01b2043401d834f081200e4015805701a600fc740802100ce0e0418d4067829e0f62010c0311d0e004c6e08409069e01f46c680d9021a046487680210702143c96d8e8a80af01f46c680131b82010c20c403980623a1c03e8d8d251a0fe4744839503820cb2005c0391a8600c474380131b8201f46c683a700ae0ecc0058e8280af00c4743834f07663a0a01fc361007d00e600e803900ae3a0a01fc1d1007e04bc020405780623a1c0098dc1081203241dd8171095200c403e8d8d002637040218e8908324a341ca860480730074254803100fa36340098dc1078200e402b80c906b60f6c7448395251a106202bc039078212a40188e870026370403e8d8d01b20434202842d22c23a0407a86bd0e3e03241ad875507b60c241c08066807305ec016401d8072036c202805700fa1dec25a801c80af00e420280db097a007201cc0db00623a1c0098dc100fa363406c803921ba036c01c80311d0e004c6e0807d1b1a0364744805b096a3aaa01cc0311d0e004c6e0807d1b1a0364086805706a60d5c1a78e811d163a0c02181071ce200e408186c90d861c2435d8377086e0ada01cc0131b8231f415281a31c8d00c60098dc100fa363408680390952043c7098031022a03cc0c841158072043c03e84b50ef5043e25d8038805700ac8d340c382361dea016cdef00fa363401684e2807301f406184c50071030e8e780428073384c04e80131b8201f401c8d8c815702ac07a407d97d204940908def022a030c7438e130026370463e8e89145a342403e84050812014474187af0c4609bc040864880fb2e9c3618c77021e01f415386d10702114423b4121824a048208dc0810235049625a8e88822b045425a902b01dd045608a812181023a2408dd19d08c21f4a08ac457145a3a22061ce89025a06bc63e8415014902f61b38288813b02f40e38d08806302f405c80311a12350c1e1906c806331f406080bd0172396c6848d4320da030c1c8839f045d00b65168a24802705b4709818b039a00b409084a9013a3a1c744813d022a05dc0c18def1cfe0604092811d0096350c03f82251cb607d40d880d500ca00c47408e8b06b600bc08d915b0d66004c20d8e4703be389c0cf82c08237087c11391e31c8d0456709809d1d0e047409084a9039a062c73881771bde060c0c08e7f0096350c03f818f0e3a089436e83a71cb60efc74592a30c9a228c8ee409d830205dc6f78e130316350c03f811b1b1a045404e81831cfe089404b8e5a813b05dc6f78d43024e062c04e81831cfd046e01690ae813b01fc7098e71023600dc11282271cb6027472341218316036a01fce7103ba00fa06dc1a51d1100fe0e18e26805b00fc0168d8d0056384c0e68109039500fe01f84250942123474490e10bf900fe092802d1b1a105c74384231d060d3c01f8e13023a10140e6818b02ee060c0c08def1cfe350c44c80db044a396c0d880651d024a3474580211216143c08c402d884a107470981cd18fa00b41238120805b31f401681d91c4d073605c81811a85048609081cb9ce2105c74384231d060d3c01f8e13023a062c4f28e5b00ca3dfc0f28e8a8317037c0c541c19dc211fa09ec35306ae0d3c0e08e811d163a0c1ca813d0766092c1f992b707b1071e05c90fd1a85070e73881d703ca391c2708e8a83830d3c1a98e83061a3a020dfc369078e01020ddc5a7219906e625d8870836f125c04441a3861a0ed426f919f09f2068c1888212836307d41b080d5006106be1b390b6813b07a404e41ad935624b20c6c1ad126606b40c685a7028206bc48f8dcf092e248a0d7c921031a247c3e58f5b0d2e1be40d88497035d06c62798944835f) (ReplayFast.packedGroup 6 0x3b541e2891e816702cc04087611f2e1e3c17282f1123604fc484402d803202cc08d8927125a00b4081891d1e063d842408130816724040ff81fd1236221c7bc8906805b24b41f48019080a242430f802d0d36046c4938ec3124100b62be811b0102195c49387130f661204499813d05ca02cc490892f00a200b47688ee304620ce4494891f0a0a246c4958259053d04f609f92d512350066490811b124e04cc00c84811ec23c0c48e84f3123e04f41e2892c827b046c4938019085a1f52099c033124900660198925026624cc09b9069010224041f4891b094a0c1448f890712123ba43ae87611f263e5c3be882112560b942ce86270f1e0064496413382660fa422a87611f2e246c48086eb121104ce08d8405006608fc098c4a5126504960198a4c821b00cc4f8402980522672082c65b0bfe189410141019226295206ac033023611da057c42d095902364348a488067046c24d803325060f62019c101011a126c08288fd06b211c4057803315362a7454f8aa51b9e10b40a687cc8067126c0468101020a23f423880af0b9e0b941ac803301aa04344b640d586de03543fe910b1591048608d800c820b00cc1618101011a19f408d8104821b2adc2c489eb065247bc75b88b681ab0dbc2c7865512462b644b88f43099207fc2b88eda8067449c48d808d224e035452b849b148e163c0808a4921fe062401940d58936449c5238101011a23f423880af14921ff4525408d8236023414e80d48203046c0db40d58236023457d40bf9dba076a046c08d093a24ca05ac2770069023605a84970236127457080810cf60b941bc84710afa2b4404688fd00190236216886d14b626040ff849b157e2c4c2b284ab0ed61da43b387850e9e3ad490a836d16b62c342d089ff0e2e023205ac49d1556126c5688497157e2b842168335130102ce31084b0809f09cc02782e2815702fc56540a1894a247a02ec61b0795009e013805d103d025e174813c80830da40698040812b02ac007408b8b463cda041c2831ffa069a031c26d0b89017e25a860080af020413b8202808f0c945ad86ad015500b628685f51dc62e8c1bf87ab04d206a43a19249052d00a61ce8412803f0b9c3a5400793863db44dd87c920a21a0c75489bd137e185c4d78bbd13650016002920b224e00b4014826d000e03fc22d8523125e24c448081250be64aaa003c4c3143e1712002c26d0a86001c3308551003e0b64169804702860012023c93d0c7e2402003d20b005a011c014805f04da363c805801f012a015c00383f702f62d7202bcfd106d2050c2e28291143e07cc080402d80aa09b493b86270dee0044040878f005200b418184a50926363c805808b08fa06ac00f8b5c80ab165c181868e808f09b42a1848d008e47542a8866100aa0b4c1368497008e00a4893801f1fa2025c05482c108f619640a9401f84da0354086801e80ab00142a8854b008e00a48998bcd0581011e014826d010201cc03680550ab2082c104804700ba18ac08480830746007c7e88365000a04ac0318056810709b404080470c56082c104805d040a1564014813101420a440ab8082814318ac2ac806d00e60204848921b01073f441b2806388420c4a02ac26d0a85013e1058026805300a415f875904da0a44039872b0a3a06cc897817d21dd00a602f8029057a14943264029810200a431281208053020c054826d005201041b083c90a9e043c031920b0a86097410480b30de500a62e7862d00be169c13680810cc201c405a80d3019e03241e680d5021e018c10180b30c161884311875905220d1c8578eeb2416150c0a7814b06c6109c10482dd03660bd4269854f0a3a0c540ea80a10052013c099805502be056467c415f86c6057c6558cc519d622bc67e40558e6e33844498055198d057e204834f24fa330a014c1d5005204ce4ad895f130225b44018978805300a4213836302be085409981591ca638146f181971c71057e1b183ff02c2057c72b416188120d3c6d189191b65057e69e8e411cda22bc6dd41598ec60d5c1a88e62826736bc0998dac81432a7c050857115c22b7c83a8ac082670d5c3b140a1930a262c0508992821f129c11f8756816709b433083371fa2150a04bc1f90439017e059813100be04b4959405f8166363c2a8912f06ce09b40408293052e04cc04b81f1010606cc8c2844d082a017a059c17d09720d9c136866105c243bc2a8828906ce0a4c14b80b3012e07c40d99185210504360fa84da81670a4c14b81f10166466a021c12d000d001613682ff06060014483804302f2043a002c26d05220bfc0ab800f021a1d64005815905c2481c070817502ce05e48b18427000a05846818ccb19e222bc656415984da0a4408687590cc2154416c82d308ae05ac0b78a1f096a127a021c26d05220bfc0ab810d0eb20c0c06f8043021f0b8487781588087003c005920702ce24044848215147a010c681810f19e10566079826d0522055c7e885050c0e4adc499890910ee24aa0a9c00b05d2482c3ac80df02a5055e06a911282a7002c174826d0522079c018890882930ba4005413d85e6002a097c19d126504960bf8932824309b40238542820b05640de852308b6048410d8125059a27ec7558104824b0f9c52b89db0bee054c755876f102e06d40c24121837a148c24b86a70ffa126c20f411b896a)) (q (ReplayFast.packedGroup 6 0x11634585e120b2006402282dc80cb49dc0028018808b011404c404b8c52012c2498ad4809718a431085e1009626cc93b84a900c9012e3148971009612742528ad30b7a2aba032c00d1245012e3148058805f000c0178e9a807700ec03881b8807712ec8a1402f8c4a00dc089802f21be062401b84050122003c060803b00da03240678d511a2e3ce403d82251d2205f45d78df480770da4091402f805e386c254803b09420efa01dc00f020e18b401b84051cf605cc08a8e90805f00dc07e8625080a1934322857b19a2386c0b881690096044c01d8e9d1d2a35446fa800f06ae00bc05d80dd03c649ea025c4a916a900de07780370c4a372c08480810c8a3a6c70d811d00fe019406780c9001e345c6a8807b01ea284c112804a81eb05dc6e540ef82da372a03fc081022e43843244037806e372a025c1831d2100de01b848d162d00de0b68e9b0952042470d8177030612840c08423023a37d4748804b1aa23a5c03f834f02ba089400783bf1d3a44cc73d80370c5e228a01bc0b9006e3dfc10f822703be04d2009c013029103b6009814081d7004c077409d80260272004c013001103a600989e281cb004c1eb40d580260bca069c01312fd02fe0098a3e8163004c4fe40ad802628ba053c0131381028600989568137004c4a24099802624c204bc01312a5023e009893480ef004c23c406b80262852033c01314b101660098ade80af004c58c404980262c42023c01308fd010e009847a8067004c047402d8252010a013c01305d100960098ace8047004c576401f8026025a00ec01314960bac56f4019804a004e08d8033002602843d88013815a006408d801301020dd400e800d1e19007608d8013015a434c5ce84a10026046c00c80d321ae02b48698b9d094a287c262844b1a1e0624044801d003e043425787670d36120417a80e50162026c14782e50e96276a00fc01d003200cc00f812502720df44b9401f803a186408d8013015a434c5ce84a50112062425787650d363a942408f7b01e9007608d8013015a434c5ce84a50112062452d803315de00642578767003e2602009c081015a00cc08d865b003a009c01180490c4212941ec857d072a0ad42ce8013013201dc1c489d88027004c07440238092019c019811b08ee007401180e122c6009c142864d01021924311828d015a42cc27e839524e1008e00e9207003201ac02c80270066007401180810cb619c405f80a7008e035402b80e90b4a0ad40758637052a3bac07480ad023600b48ae8771119a15fa074c0ad023622a40d740578cb618ec02b40a7806603a2023c0a7003a04dc05680190066097c0728307008e10e205fc01d02fa02fa06ac027003a0204019865b0c460c7a05fc0270ce20164019801d0236196c06a8623017e0abc0bd84a70762084c43580ed0c9a024496e40ed815a0af44208f90817f0164019811b017d03563388033003a020408d865b056a02fe1dc84a680b3029c01380330032007409b8081015a046c32d862501da01640338671056a191432481f900ae11dc1f188a7072a43841c4852b0b420394183843916b6184c192406781023c3406a4059804e004e02480810066046c0018012804f006408d800d00b10076013801d01020064786920f08ad01660408033023619da00ec11b0032003400e802700320164241401d815a009c7c3811b0cb60a1400e81210512026200ec02702360064006828504fe02b47c3811b0a5200cc32d801d00920a243268067094e0f1c23b401d8cb600740824027804e003a046c35f12c5009e0248a2d011a02b400c8033004e0cec098897a804f02fc00c8483050a046c080813b0262009c4c0812f0019009e08d8975004e0062080c0bf0032120c172803312e604cc0808aee811b006422b811b12c600cc0568a550032120c2b28a4d149e020432d8285026600340468623014a1922099c285025e0486090801882031a744f8408d8032296c0568a5513b6112417d8a450afa0204529808d0c4a04cc0e2850502020e5c32541338c4a196c052408d94b602b452a808d1495029e05680190066046c14e8975149e2bd45718afb05ce04ec05389f2826300642418457051a2d5a097c0810236164420040bf88ae006202cc0ad0cb614a490780cd00ce15f40cd864d00b200b2056c019023602b42ba8081001a19d2056c65b003202fc056859705a609f431080b70b9e0a8c01980810aea1d5c1648482815b046c01985cf017e02b4081c625000602da056c0ad094d02fe036806f11fa00cc08d80a908ed02b647e80330236167a013c2cd12bd00664808921020617fc05f857d003219d4172892300060bc448d81ff015a128c01340ad921200644918625006624941f3835909462f5c4958933125213240fd40278032248c2508103017e03cc00c8923025e196c2be85ff0cea189402c805707de0a0c15f8003016a19140c9811b03920e541c788a706d20f7c1068389015a05f47d28897244e009a081c019124621f4497813309e63d843e889dd020624ca04ac25f0129040e2518019124502fe08d803308ee0122050c4770c21006608d8033124a006417a8927017e3e7c495861b020624bc21983cb0141040e17a92d51236183c17b40bf80320bd496a812e81670aac3a88344803300cc00c8924805b046c05f4019803200b40598f03123a) (ReplayFast.packedGroup 6 0x1f406a80c88017188432e809f0002012c00080a5016d002650980eb143d00060758001001a007c9058045003201a4197803c8003003c011800b0012011c000828513960e7424140018046003c00088c9236e0dac1458871002a120a004c5ed001223248db828b042e2aa403c829480130a1410b929515510006007808100160004004802100a216ec14282bd0049003e007862500ca002a007c01b001e007485781291e22002c14280230cfd0076005800f00360a1401d864d025200ac0dd8040801f006c00582850102003c00e80290057126c03b401d8bb6007404640298056003c005801b005202041018623050a0a341ca839b0376439401780bd0c9900be1b48c208057011c007c01b215e008c007802b030d006e00d802f0046120a017c4c5001e008c00580d502e202d200dc023001600bc0658030802b008c00590fd001e061c093810b00360054777402f945a00ba018c00f1fd203a2017c023042d00a6005827f0bc2179c01180990052085c8648aa88053002c13b85e70bc20264035827f004600a403a8482805302040058277004201ac438402382d200cc011920725090096202862d005e366401b8e9b158a036402d9297069e01840268e968047002c142917f004a46dc03286250c160b9402280290d22015c02c81370d42052c0114029808a04dc3dc8f751d4a052c7bd8ae11a3a2bba012c0d5001500768b180770cbe038a005c0290016004c89c800f2015002e01c80c3001601dc70d400b80720314005803101ca125c044801d25921f4434d80af004a0bac07e4039818a002c01880e50052019c01c8053016100e601480df018600e450284570936017a01cc17d007205ec433406782aa01c4350801d00a242cc033407182c6008a018c02901be482c03881e7019e003c01840cf801602c4176895e818b00a404086210cba029420040c3818600a40948199018a3c44005800f004e135c12180068187030c007800b004e363c90581ea818700a40948603018600ec312823b00123282061c0350c9219341f882908053002c0678169018626740148046819f003c8058026816b095492b80070c46432c29d84d68133020405a82028023026406789230022185c06880ff1249034624d80111202247c2b780f31b9d033e06784971249033e00880ff002218644844011803e24cc0678011123a127449282ef1241033e00f80cf05fe035a067c099019e248c00f80451266185c06b91f905ca03443dd40cf81ea128c06740ff9fbe248207ac099092a24cc2b081a101e71f2c34b90fb1241033e25080ce815b0ecc056406d81aa0a4a026c06d00de01340df9194809b0c3414c83b523be4834026408d8ba6176c324406780ee37d2007c0f301ea019c07f81ed0ac20bd4034800f011a001c128895f22561f2c34b90fb032902360f6808d001d03fe17f801e81fb29242748a4a80cf03d400c82ff00cd03d6161801e81e7011400f404987d6012202ec05d009101162d380448033169c00c405580aa012201ec5a7007903be081804881db050c02440e7821e0122002c0050091037607f804881b70f1402440d78b4e03ca01fc03f009102de05b8048819f169c07640698b4e01a2008c011009103260a78048818f0cfc024405f8b4e017a060c1ab009102fe19e8048817715a402440b990b60122059c0e7009102a60548048815b1c2c02440ab84ae0122053d1850091028611b804880eb169c03a409b88ea012204bc51d0091025628c80488123096c024408f8b360122045c599009101fe2cb804880fb15dc024407b8a4a0122025c3d30091001e025807b07d6029c4e1890700fe1ee4752800712b60bb403e89b3092e266c0ad900d136101fe053890720f2256a03ec04b00f60fac4e180a701b6373c7b989b480f7241c075804b000a0034483405d802201fa025c0450092241c4e180a7009605144d9404b920e029c4ad82ed009201144e18583092e266c4da86191e510116022804b04bd011602e84a5093a4184022405d894a1274022817b00f501160228907011601f402289b500921584022882d105226bc2c2837300ba1cec3b3879507520eac25584af242a1794251834f0172047406b82651365022e05380458926128c10f8049012a011400c800f0f2616cc055407f81d6091203dc301011501d625a86fa808b011428040499596012403a807b162601fc574849b092e2ae456d8119125901fe024807b09b22c4a03dc049094a127455c8ae90fbe15bc4bd407595ea03ac496404b80963da2038c26d05210156025805480d700d41b580c680cb095406a405d9eb61a5c3a48ee880a301d403684430245012e24980458c5202240258627008a01440328915093a1294488805d12190196022805112be188424e800d0096189c252800b05da02fc056805d00d50146022804b0c4210cc4fd404580a2019402286210bc201ec01e404580ca0144022804b0c4e18842f0807101e601ee03b846120b101c6006800b05da25e408f897a80cb1274028801100850146310862900ca003413180511d35019634586270c42178493b82db225e0b740bb81cf0062420c00581691fd244e4002851b01e50116252849d0d161a2402586270c420114032800d05aa01c405080970136023c1b980b280cb17840324071801a028404b809b011e241c3be8f2d0689))) (q (q (ReplayFast.packedGroup 4 0x3400580148027003400580150026003400480cd01aa09b4403801a8027004c00c80010166479200cc00d00320354136800b01d2087c516800921fa0a540f3818300120444231815108a5006600680d524ae001a009c00d0016004c00ac17301d1004e0098009042d004e00080dc801b002c8088012801715442ab82d300160024241400b8016002425e800d01aa15440008209040a09b4225838b014e03b4460400d800212f40068b5501d90036000844b007d002e00a801900160024554400b801612d4006401b83de0972005c00b2016004a00cc0cb1fd100562a8855705a6002400080dd0981002e000800b02e60302005c0090032002c03184b51339002e249801900120c1c0138207096a03da004c009096a00240008a1f01ba002c0958285057a003e05480c880170024023800b092e0024007812d035d003e00584970012117c24d865f0002287c06e809d002a01ec04b809521aa0e5406380a9006a086407c800f09120a4200cc2cf01a900560048001143e193406e400f81aa0b3c027400b80ee0026004800b0252032c0758198801703ac000800b001e005400d84a701b6006200dc0190cbe3afc2ef828b04de46da00cc1650011005600080c0801f000406080010c4a026c028823a8017000403f865d00120154060800b010e) (ReplayFast.packedGroup 3 0x5dc073808b0156010c882800f017602fc05680a7000e157407892311dd63ff40ea8019097e0ac425f8093002a34041148cc8803325dc16589791302102c0694015897e024c6a3815a801f002c00080eb0012052c00282d501ce002c330800107620282006c04900b9002e004800b01c2005407d400b801a03ac00582bd002a000406a800e80170034005803500d9002e06a8009001600640b488ca80330a4c13885ed002a0024042923d0146119c4378c6e802b00340008073057e035401f80090066003415f80d5025a020420080eb00a200b2006c00d002705a4004400d800203ac060400b8066002600480130906)) (q (ReplayFast.packedGroup 1 0x240a3826d0102000400282d505a2001c00b80ef0042000c03780b90106023c04892e0800f002c000800d0012001416882d50c5a03ac0a5866102f6) (ReplayFast.packedGroup 0 0x110026000407580c10016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25987 : (runProg 6 (evenMask 217) (s25987,get4 s25987 0) p25987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6011 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h90 h91 h96 h104 h106 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25987 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4137 u32 32) u86 86) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1038 53),(R Z5446 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2161 u46 46),(R Z6278 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2974 121),Z7429,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4433 u32 32) u96 96),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u90 Z1322 90),Z5556,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u111 Z2428 111),(R Z6586 u46 46),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R Z3233 u64 64),(R (R Z7747 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1594,(R (R Z5640 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2661,(R Z6835 u46 46),Z2661,Z2661⟩,Z3581⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R (R Z5126 u32 32) u86 86) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1924,Z5842,Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z7109,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4186 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z5473 u91 91),Z1134,Z1134⟩,⟨(R u111 Z2232 111),Z6350,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z3026 121),Z7503,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4456 u32 32) u96 96),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1346,(R (R Z5590 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u111 (R u79 Z2445 79) 111),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3352⟩,⟨⟨(R u68 Z574 68),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1744,(R Z5708 u106 106),Z1744,Z1744⟩,⟨Z2706,(R (R Z6916 u64 64) u128 128),Z2706,Z2706⟩,Z3641⟩,⟨⟨(R u65 Z843 65),(R Z5218 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1968,Z5970,Z1968,Z1968⟩,⟨(R u117 Z2845 117),Z7191,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4252,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1174,(R Z5504 u91 91),Z1174,Z1174⟩,⟨Z2276,Z6422,Z2276,Z2276⟩,⟨Z3094,Z7590,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z351 4),Z4546,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R (R Z5608 u32 32) u96 96) u106 106),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2493,(R (R Z6747 u64 64) u128 128),Z2493,Z2493⟩,Z3422⟩,⟨⟨(R Z621 u15 15),(R Z4874 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1813,(R Z5760 u106 106),Z1813,Z1813⟩,⟨(R u53 Z2735 53),(R Z6997 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3707⟩,⟨⟨Z941,(R (R Z5245 u32 32) u96 96),Z941,Z941⟩,⟨(R u111 Z2021 111),Z6042,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2918 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4370 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1231 u86 86),Z5524,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u111 Z2325 111),Z6498,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7666 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4620,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1498,(R (R Z5624 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2602,Z6788,Z2602,Z2602⟩,Z3473⟩,⟨⟨Z666,(R (R Z5094 u86 86) u91 91),Z666,Z666⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5790,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2755 53),Z7058,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3741⟩,⟨⟨(R u4 Z987 4),(R Z5424 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 Z2082 104),Z6174,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u121 Z2938 121),(R Z7339 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4144 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),(R (R Z5454 u91 91) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2198,Z6298,Z2198,Z2198⟩,⟨(R u121 (R u90 Z2981 90) 121),Z7439,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4438 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u90 Z1329 90),Z5563,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u111 Z2432 111),(R (R Z6626 u64 64) u128 128),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u111 Z3254 111),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1659,(R (R Z5644 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2668,(R (R Z6847 u64 64) u128 128),Z2668,Z2668⟩,Z3586⟩,⟨⟨Z758,(R Z5147 u86 86),Z758,Z758⟩,⟨(R Z1949 u46 46),Z5849,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),Z7128,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4201 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1151,(R Z5479 u91 91),Z1151,Z1151⟩,⟨Z2239,Z6374,Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R Z7535 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4461 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1358,(R (R Z5596 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2454,Z6719,Z2454,Z2454⟩,Z3359⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1762 u106 106),Z5717,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2714,Z6941,Z2714,Z2714⟩,Z3647⟩,⟨⟨Z864,(R (R Z5222 u32 32) u96 96),Z864,Z864⟩,⟨(R (R Z1998 u40 40) u47 47),Z5986,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7201 u64 64) u128 128),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4322 u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1179,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1179,Z1179⟩,⟨(R Z2291 u106 106),(R (R Z6446 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3101 u128 128),Z7597,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4566 u106 106),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1471,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6760 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3428⟩,⟨⟨(R u79 Z640 79),(R Z4889 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1817,(R Z5770 u106 106),Z1817,Z1817⟩,⟨(R u117 Z2739 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3713⟩,⟨⟨Z966,Z5266,Z966,Z966⟩,⟨(R u104 Z2062 104),Z6094,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z2926 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4398,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1235,Z5534,Z1235,Z1235⟩,⟨Z2339,(R (R Z6530 u64 64) u128 128),Z2339,Z2339⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4674,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1509,(R (R Z5628 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2611,Z6806,Z2611,Z2611⟩,Z3501⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z5114 u86 86),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5797,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2759 53),Z7069,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3760⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2095 57),Z6194,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4156 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,(R Z5460 u91 91),Z1087,Z1087⟩,⟨(R u111 Z2216 111),Z6314,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3002 57),(R Z7449 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z225,(R (R Z4445 u32 32) u96 96),Z225,Z225⟩,⟨(R u90 Z1336 90),Z5570,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u111 (R u79 Z2436 79) 111),(R (R Z6650 u64 64) u128 128),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3319,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4805 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1698 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2690,(R (R Z6862 u64 64) u128 128),Z2690,Z2690⟩,Z3594⟩,⟨⟨(R Z780 u15 15),(R (R Z5156 u86 86) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u104 Z1954 104),Z5861,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2821 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4206,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1160,(R Z5489 u91 91),Z1160,Z1160⟩,⟨Z2247,(R (R Z6400 u64 64) u128 128),Z2247,Z2247⟩,⟨(R Z3073 u64 64),(R Z7562 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4466 u32 32) u96 96),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1404,(R (R Z5600 u32 32) u96 96),Z1404,Z1404⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6733,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3384⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1770,Z5731,Z1770,Z1770⟩,⟨(R u53 Z2722 53),(R Z6967 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3672⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u111 (R u104 Z2005 104) 111),Z6009,(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,⟨(R u104 Z2895 104),(R (R Z7237 u64 64) u128 128),(R u104 Z2895 104),(R u104 Z2895 104)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4340 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1186,(R (R Z5515 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2295,Z6458,Z2295,Z2295⟩,⟨Z3105,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z377 68),(R Z4578 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1476,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6769,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3445⟩,⟨⟨Z653,(R Z4895 u78 78),Z653,Z653⟩,⟨(R u4 Z1828 4),(R Z5775 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3721⟩,⟨⟨Z970,Z5288,Z970,Z970⟩,⟨(R u104 Z2070 104),Z6110,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2930 121),Z7297,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4421 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5541,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2382,Z6550,Z2382,Z2382⟩,⟨Z3204,(R (R Z7696 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z440,Z4690,Z440,Z440⟩,⟨(R u90 Z1533 90),(R (R Z5632 u32 32) u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2635,(R (R Z6817 u64 64) u128 128),Z2635,Z2635⟩,Z3530⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R (R Z5118 u32 32) u86 86) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u53 Z1879 53),Z5802,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),Z7073,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3775⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2126 121),Z6226,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R (R Z7369 u64 64) u128 128),Z2946,Z2946⟩,(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4170 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,(R (R Z5464 u91 91) u106 106),Z1099,Z1099⟩,⟨Z2224,(R Z6334 u46 46),Z2224,Z2224⟩,⟨(R u57 Z3012 57),(R (R Z7482 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z251,(R (R Z4450 u32 32) u96 96),Z251,Z251⟩,⟨(R u90 Z1340 90),Z5585,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u111 Z2441 111),(R (R Z6686 u64 64) u128 128),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3333,(R Z7844 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4812 u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1734,(R (R Z5652 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2697,(R (R Z6883 u64 64) u128 128),Z2697,Z2697⟩,Z3613⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5176 u86 86),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u104 Z1963 104),Z5954,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2835 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4236,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1165,(R Z5496 u91 91),Z1165,Z1165⟩,⟨Z2264,Z6412,Z2264,Z2264⟩,⟨Z3087,Z7576,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z339 4),Z4506,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1419 u32 32),(R (R Z5604 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 (R u104 Z2485 104) 111),Z6739,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,Z3412⟩,⟨⟨Z606,(R (R Z4865 u78 78) u106 106),Z606,Z606⟩,⟨Z1789,Z5748,Z1789,Z1789⟩,⟨(R u53 Z2728 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3680⟩,⟨⟨Z928,(R (R Z5241 u32 32) u96 96),Z928,Z928⟩,⟨(R u111 (R u104 Z2011 104) 111),Z6022,(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,⟨(R Z2907 u128 128),(R (R Z7247 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4358 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1215,(R (R Z5519 u32 32) u96 96),Z1215,Z1215⟩,⟨(R Z2320 u46 46),(R (R Z6490 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7647,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4588 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R (R Z5620 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2582,Z6780,Z2582,Z2582⟩,Z3469⟩,⟨⟨Z658,(R (R Z5058 u86 86) u91 91),Z658,Z658⟩,⟨(R u68 Z1848 68),(R Z5780 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z7049 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3735⟩,⟨⟨(R u4 Z980 4),Z5302,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 Z2077 104),Z6150,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u121 Z2934 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4428 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u90 Z1316 90),Z5551,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z6565 u64 64) u128 128),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3208 u128 128),(R Z7728 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u90 Z469 90),Z4704,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1566,(R (R Z5636 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2649,Z6827,Z2649,Z2649⟩,Z3547⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5122 u32 32) u86 86) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u117 Z1905 117),Z5833,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2784 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3782⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2151,Z6242,Z2151,Z2151⟩,⟨(R u57 Z2951 57),(R Z7419 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4122 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4138 u32 32) u86 86) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),(R Z5447 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2162 u46 46),(R (R Z6290 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u90 Z2976 90) 121),(R Z7430 u46 46),(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4434 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u90 Z1325 90),Z5558,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u111 Z2429 111),Z6594,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7753 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z517,(R (R (R Z4758 u78 78) u86 86) u106 106),Z517,Z517⟩,⟨(R u79 Z1595 79),(R (R Z5641 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2665,(R (R Z6838 u64 64) u128 128),Z2665,Z2665⟩,Z3582⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z5131 u86 86),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5845,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u53 Z2808 53),(R Z7114 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4194 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R Z5474 u91 91),Z1135,Z1135⟩,⟨(R u111 Z2233 111),Z6354,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z3027 121),(R (R Z7511 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z281,(R (R Z4457 u32 32) u96 96),Z281,Z281⟩,⟨Z1347,(R (R Z5591 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 (R u79 Z2446 79) 111),(R (R Z6710 u64 64) u128 128),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3353⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1750,(R Z5709 u106 106),Z1750,Z1750⟩,⟨Z2709,(R Z6928 u46 46),Z2709,Z2709⟩,Z3642⟩,⟨⟨(R u65 Z849 65),(R Z5219 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1970,Z5974,Z1970,Z1970⟩,⟨(R u117 Z2847 117),Z7192,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4314 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1176,(R Z5506 u91 91),Z1176,Z1176⟩,⟨Z2278,Z6430,Z2278,Z2278⟩,⟨Z3098,Z7592,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z361 68),(R Z4556 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1447,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1447,Z1447⟩,⟨(R u104 Z2495 104),Z6749,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3424⟩,⟨⟨(R u79 Z637 79),(R Z4877 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1814,(R Z5767 u106 106),Z1814,Z1814⟩,⟨(R u53 Z2736 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3708⟩,⟨⟨Z942,(R (R Z5246 u32 32) u96 96),Z942,Z942⟩,⟨(R u104 Z2058 104),Z6054,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2920 57),(R (R Z7264 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4372 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5531,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2328,Z6502,Z2328,Z2328⟩,⟨Z3158,Z7668,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z421 65),Z4630,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1499,(R (R Z5625 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2607,(R Z6789 u46 46),Z2607,Z2607⟩,Z3489⟩,⟨⟨Z669,(R (R (R Z5102 u32 32) u86 86) u96 96),Z669,Z669⟩,⟨(R u68 Z1859 68),Z5791,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z7063,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3756⟩,⟨⟨(R u4 Z989 4),(R Z5427 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R u121 Z2939 121),Z7341,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4146 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),(R Z5455 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2210 u47 47),Z6302,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2999,(R Z7440 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4440 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u90 Z1330 90),Z5565,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u111 Z2433 111),(R (R Z6628 u64 64) u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u111 Z3256 111),(R (R Z7768 u64 64) u128 128),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4801 u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u1 Z1663 1),(R (R Z5645 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,(R Z6852 u46 46),Z2671,Z2671⟩,Z3589⟩,⟨⟨Z771,(R (R Z5148 u86 86) u106 106),Z771,Z771⟩,⟨(R (R Z1950 u40 40) u46 46),Z5852,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u53 Z2818 53),(R Z7133 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4202 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1156,(R Z5484 u91 91),Z1156,Z1156⟩,⟨Z2242,(R Z6386 u46 46),Z2242,Z2242⟩,⟨(R u121 Z3039 121),(R (R Z7538 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4462 u32 32) u96 96),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1363,(R (R Z5597 u32 32) u96 96),Z1363,Z1363⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),Z6724,(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,Z3373⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1763 u106 106),Z5721,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2715,(R Z6942 u46 46),Z2715,Z2715⟩,Z3649⟩,⟨⟨(R Z885 u26 26),Z5228,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5990,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R Z2881 u64 64),(R (R Z7226 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4330 u91 91) u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1180,(R (R Z5512 u32 32) u96 96),Z1180,Z1180⟩,⟨(R Z2292 u106 106),(R (R Z6448 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3102,(R Z7601 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z371 68),(R Z4567 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1472,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6763 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3430⟩,⟨⟨(R u79 Z641 79),(R Z4890 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1818,(R Z5772 u106 106),Z1818,Z1818⟩,⟨(R u117 Z2741 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3715⟩,⟨⟨(R Z967 u91 91),Z5267,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u104 Z2064 104),(R (R Z6098 u64 64) u128 128),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z2927 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4406,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1248 57),Z5536,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R (R Z6532 u64 64) u128 128),Z2346,Z2346⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7687 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4676,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1510,(R (R Z5629 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2613,Z6811,Z2613,Z2613⟩,Z3503⟩,⟨⟨(R u79 Z737 79),(R (R (R Z5115 u32 32) u86 86) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u68 Z1864 68),Z5798,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z7070,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3761⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2121 121),Z6198,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),Z7357,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4010 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4158 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z5461 u91 91),Z1088,Z1088⟩,⟨(R u111 Z2220 111),Z6318,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3003 57),(R (R Z7452 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z248,(R (R Z4446 u32 32) u96 96),Z248,Z248⟩,⟨(R u90 Z1337 90),Z5571,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u111 (R u79 Z2437 79) 111),(R (R Z6652 u64 64) u128 128),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3323,(R Z7808 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4807 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1706,(R (R Z5649 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2692,(R Z6874 u46 46),Z2692,Z2692⟩,Z3595⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5163 u86 86),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1959,Z5864,Z1959,Z1959⟩,⟨(R u53 Z2822 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4214 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1161,(R Z5490 u91 91),Z1161,Z1161⟩,⟨Z2248,Z6402,Z2248,Z2248⟩,⟨(R Z3074 u64 64),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z330,(R (R Z4468 u32 32) u96 96),Z330,Z330⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z5601 u32 32) u96 96),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u111 Z2481 111),Z6735,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3385⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1782,Z5733,Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3674⟩,⟨⟨(R Z913 u86 86),(R (R Z5238 u32 32) u96 96),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u111 (R u104 Z2008 104) 111),Z6010,(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u104 Z2897 104),Z7238,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4346 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1203 u32 32),(R (R Z5516 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6478 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7641,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4579 u106 106),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1479,(R (R Z5617 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2560,Z6774,Z2560,Z2560⟩,Z3451⟩,⟨⟨Z654,(R Z4896 u78 78),Z654,Z654⟩,⟨(R u4 Z1833 4),(R Z5776 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3725⟩,⟨⟨(R u4 Z973 4),Z5291,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u104 Z2072 104),Z6118,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2931 121),Z7302,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4422 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1279 121),(R Z5542 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2388,(R Z6554 u46 46),Z2388,Z2388⟩,⟨(R Z3205 u128 128),(R (R Z7704 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z461 u26 26),Z4692,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5633 u32 32) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2639,Z6819,Z2639,Z2639⟩,Z3531⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R (R Z5119 u32 32) u86 86) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u53 Z1885 53),Z5819,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),Z7077,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3776⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2128 121),(R (R Z6230 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4030 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4172 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R (R Z5466 u91 91) u106 106),Z1100,Z1100⟩,⟨(R u111 Z2226 111),Z6342,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3013 57),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4452 u32 32) u96 96),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1342,(R (R Z5587 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u111 (R u79 Z2442 79) 111),(R (R Z6688 u64 64) u128 128),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3337,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1735,Z5662,Z1735,Z1735⟩,⟨Z2699,(R Z6897 u46 46),Z2699,Z2699⟩,Z3620⟩,⟨⟨Z811,(R (R (R Z5209 u32 32) u91 91) u96 96),Z811,Z811⟩,⟨(R u104 Z1964 104),Z5958,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2836 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4240,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1166,(R Z5498 u91 91),Z1166,Z1166⟩,⟨Z2266,Z6414,Z2266,Z2266⟩,⟨Z3088,(R (R Z7577 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z340 4),Z4510,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5605 u32 32) u96 96),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u111 Z2487 111),Z6740,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3413⟩,⟨⟨Z609,(R Z4868 u78 78),Z609,Z609⟩,⟨Z1799,Z5749,Z1799,Z1799⟩,⟨(R u53 Z2729 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3682⟩,⟨⟨Z935,(R (R Z5242 u32 32) u96 96),Z935,Z935⟩,⟨(R u111 (R u104 Z2012 104) 111),(R (R Z6026 u64 64) u128 128),(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R u57 Z2914 57),Z7250,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4366 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1218,(R (R Z5520 u32 32) u96 96),Z1218,Z1218⟩,⟨(R Z2321 u47 47),(R (R Z6491 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7651 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4599,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1495,(R (R Z5621 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2583,Z6781,Z2583,Z2583⟩,Z3470⟩,⟨⟨Z660,(R (R (R Z5060 u32 32) u86 86) u96 96),Z660,Z660⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5782 u106 106),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2752 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3737⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 Z2078 104),(R Z6154 u46 46),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2935 121),(R Z7328 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u90 Z1317 90),Z5552,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2398 u78 78),(R (R Z6566 u64 64) u128 128),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3209,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4708,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1568,(R (R Z5637 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2658,(R (R Z6828 u64 64) u128 128),Z2658,Z2658⟩,Z3550⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R (R Z5123 u32 32) u86 86) u96 96),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u117 Z1907 117),Z5834,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),(R Z7103 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3784⟩,⟨⟨Z1023,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1023,Z1023⟩,⟨(R Z2157 u46 46),Z6250,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2952 57),(R (R Z7422 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4130 u86 86) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4140 u32 32) u86 86) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1064 117),(R Z5451 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2189,(R (R Z6292 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z2977 121),Z7432,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4436 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u90 Z1326 90),Z5560,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u111 Z2430 111),(R (R Z6598 u64 64) u128 128),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7759 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4763 u78 78) u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u79 Z1599 79),(R (R Z5642 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2666,Z6839,Z2666,Z2666⟩,Z3583⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z5139 u86 86),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5846,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u53 Z2809 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4196 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,(R Z5476 u91 91),Z1137,Z1137⟩,⟨(R u111 Z2234 111),Z6358,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z3028 121),(R Z7518 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z291,(R (R Z4458 u32 32) u96 96),Z291,Z291⟩,⟨Z1349,(R (R Z5593 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 (R u79 Z2447 79) 111),(R (R Z6712 u64 64) u128 128),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3355⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1760 u106 106),(R Z5714 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2710,(R (R Z6931 u64 64) u128 128),Z2710,Z2710⟩,Z3644⟩,⟨⟨(R u65 Z851 65),(R Z5220 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R u117 Z2848 117),Z7197,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1177,(R (R Z5509 u32 32) u96 96),Z1177,Z1177⟩,⟨(R Z2289 u106 106),(R Z6434 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3099 u128 128),(R Z7593 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4558 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1469,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1469,Z1469⟩,⟨(R u104 Z2498 104),Z6757,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3425⟩,⟨⟨(R u79 Z638 79),(R Z4881 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1815,(R Z5768 u106 106),Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R Z7005 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3710⟩,⟨⟨Z956,Z5257,Z956,Z956⟩,⟨(R u104 Z2059 104),Z6058,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z2921 57),(R (R Z7271 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4374,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1233 u96 96),(R Z5532 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2334 111),Z6514,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7672 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4642,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1500,(R (R Z5626 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2608,(R (R Z6792 u64 64) u128 128),Z2608,Z2608⟩,Z3491⟩,⟨⟨(R Z677 u46 46),(R Z5107 u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u68 Z1860 68),Z5792,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),(R Z7064 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3758⟩,⟨⟨(R u4 Z990 4),(R Z5428 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2086 57),Z6182,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4150 u86 86) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),(R Z5456 u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2212 u47 47),Z6306,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3000 57),(R (R Z7443 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4441 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u90 Z1331 90),Z5566,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6634,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R u111 Z3257 111),(R Z7787 u46 46),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4802 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1689 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R (R Z6855 u64 64) u128 128),Z2677,Z2677⟩,Z3591⟩,⟨⟨Z773,(R (R Z5149 u86 86) u106 106),Z773,Z773⟩,⟨(R u104 Z1951 104),Z5856,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2819 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4203 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1157,(R Z5485 u91 91),Z1157,Z1157⟩,⟨Z2243,Z6394,Z2243,Z2243⟩,⟨Z3052,(R Z7557 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4464 u32 32) u96 96),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1394,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1394,Z1394⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6730 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3376⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1764 u106 106),Z5722,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2716,(R (R Z6945 u64 64) u128 128),Z2716,Z2716⟩,Z3651⟩,⟨⟨Z887,(R (R Z5235 u32 32) u96 96),Z887,Z887⟩,⟨(R Z2003 u47 47),Z5994,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7233,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4332 u91 91) u106 106),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1181,(R (R Z5513 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2293,Z6450,Z2293,Z2293⟩,⟨(R Z3103 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4570 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1473,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6764,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3441⟩,⟨⟨Z645,(R Z4891 u78 78),Z645,Z645⟩,⟨(R u4 Z1822 4),(R Z5773 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R Z7027 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3718⟩,⟨⟨(R Z968 u91 91),(R Z5276 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u104 Z2066 104),(R (R Z6100 u64 64) u128 128),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u57 Z2928 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4410,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5538,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2376,Z6534,Z2376,Z2376⟩,⟨(R Z3183 u46 46),Z7690,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z431 65),Z4682,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1520,(R (R Z5630 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2623,Z6813,Z2623,Z2623⟩,Z3505⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R (R Z5116 u32 32) u86 86) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1871,Z5800,Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z7071,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3762⟩,⟨⟨(R u68 Z1006 68),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2123 121),Z6206,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z7358 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4012 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4160 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1090,(R Z5462 u91 91),Z1090,Z1090⟩,⟨(R u111 Z2221 111),Z6322,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3010 57),(R Z7457 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z249,(R (R Z4448 u32 32) u96 96),Z249,Z249⟩,⟨(R u90 Z1338 90),Z5576,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u111 Z2439 111),Z6682,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3327,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4808 u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1712,(R (R Z5650 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2693,(R (R Z6877 u64 64) u128 128),Z2693,Z2693⟩,Z3596⟩,⟨⟨(R u79 Z791 79),(R Z5166 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z1961 104),Z5865,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2833 117),(R Z7154 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4216 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1163,(R Z5492 u91 91),Z1163,Z1163⟩,⟨Z2254,Z6406,Z2254,Z2254⟩,⟨(R Z3075 u64 64),Z7567,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z334,(R Z4474 u106 106),Z334,Z334⟩,⟨(R (R Z1417 u26 26) u32 32),(R (R Z5602 u32 32) u96 96),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R u111 (R u104 Z2482 104) 111),Z6736,(R u111 (R u104 Z2482 104) 111),(R u111 (R u104 Z2482 104) 111)⟩,Z3386⟩,⟨⟨Z595,(R Z4857 u78 78),Z595,Z595⟩,⟨Z1787,Z5734,Z1787,Z1787⟩,⟨(R u53 Z2725 53),Z6977,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3675⟩,⟨⟨Z917,(R (R Z5239 u32 32) u96 96),Z917,Z917⟩,⟨(R u104 Z2009 104),Z6011,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2901 104),Z7243,(R u104 Z2901 104),(R u104 Z2901 104)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4352 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1207 u32 32),(R (R Z5517 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6486,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7642 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4582 u106 106),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1481,(R (R Z5618 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2576,(R Z6775 u46 46),Z2576,Z2576⟩,Z3454⟩,⟨⟨Z655,(R Z4898 u78 78),Z655,Z655⟩,⟨(R u4 Z1834 4),(R Z5778 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z7038,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3726⟩,⟨⟨(R u4 Z976 4),Z5294,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 Z2073 104),Z6130,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2932 121),(R Z7303 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z3922 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4425 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1280 121),(R Z5544 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2395 u106 106),(R Z6556 u46 46),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3206 u128 128),(R Z7723 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z462,Z4694,Z462,Z462⟩,⟨Z1553,(R (R Z5634 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2645,Z6820,Z2645,Z2645⟩,Z3539⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5120 u32 32) u86 86) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u117 Z1900 117),Z5821,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2781 117),(R Z7078 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3778⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2131 u106 106),(R (R Z6232 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2948 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4182 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R (R Z5469 u91 91) u106 106),Z1101,Z1101⟩,⟨(R u111 Z2228 111),(R (R Z6346 u64 64) u128 128),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3014 57),(R (R Z7488 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4453 u32 32) u96 96),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1343,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1343,Z1343⟩,⟨(R u111 (R u79 Z2443 79) 111),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3341,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1736,(R Z5671 u106 106),Z1736,Z1736⟩,⟨Z2703,(R (R Z6900 u64 64) u128 128),Z2703,Z2703⟩,Z3633⟩,⟨⟨(R u1 Z814 1),(R Z5215 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1965 104),Z5962,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2843 117),(R Z7184 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4246,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1167,(R Z5500 u91 91),Z1167,Z1167⟩,⟨Z2267,Z6416,Z2267,Z2267⟩,⟨Z3092,Z7586,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z345 4),(R Z4516 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1435 90),(R (R Z5606 u32 32) u96 96),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u111 (R u104 Z2489 104) 111),Z6743,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,Z3417⟩,⟨⟨Z619,(R Z4871 u78 78),Z619,Z619⟩,⟨Z1805,(R Z5753 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2731 53),Z6994,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3683⟩,⟨⟨Z938,(R (R Z5243 u32 32) u96 96),Z938,Z938⟩,⟨(R u104 Z2013 104),(R (R Z6028 u64 64) u128 128),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u57 Z2916 57),Z7252,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4368 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5521,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u111 Z2322 111),(R (R Z6492 u64 64) u128 128),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7656 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4604,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1496,(R (R Z5622 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2585,Z6783,Z2585,Z2585⟩,Z3471⟩,⟨⟨Z663,(R Z5072 u86 86),Z663,Z663⟩,⟨(R u68 Z1853 68),(R Z5783 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z7053,Z2753,Z2753⟩,Z3738⟩,⟨⟨(R u4 Z984 4),(R Z5420 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 Z2080 104),(R (R Z6166 u64 64) u128 128),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z2936 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u90 Z1319 90),Z5553,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6568 u64 64) u128 128),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3211,(R Z7737 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z493,Z4726,Z493,Z493⟩,⟨Z1571,(R (R Z5638 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2659,Z6832,Z2659,Z2659⟩,Z3575⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R (R Z5124 u32 32) u86 86) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u117 Z1914 117),Z5839,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3786⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2158 u46 46),Z6254,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2954 57),Z7424,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4134 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1065 117),(R Z5453 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2191,Z6294,Z2191,Z2191⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z7433 u64 64) u128 128),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4437 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u90 Z1328 90),Z5562,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6602,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R Z3237 u47 47),(R (R Z7762 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u79 Z520 79),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5643 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2667,(R Z6844 u46 46),Z2667,Z2667⟩,Z3585⟩,⟨⟨(R u79 Z752 79),(R Z5141 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5848,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u53 Z2810 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4198,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R Z5478 u91 91),Z1146,Z1146⟩,⟨Z2235,Z6362,Z2235,Z2235⟩,⟨(R u121 Z3036 121),(R (R Z7530 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4459 u32 32) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1353,(R (R Z5594 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u111 Z2448 111),Z6716,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3357⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1761,(R Z5716 u106 106),Z1761,Z1761⟩,⟨Z2713,Z6934,Z2713,Z2713⟩,Z3645⟩,⟨⟨Z859,(R Z5221 u91 91),Z859,Z859⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨Z2859,(R Z7198 u46 46),Z2859,Z2859⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1178,(R (R Z5510 u32 32) u96 96),Z1178,Z1178⟩,⟨(R Z2290 u106 106),Z6442,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3100 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4560 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1470,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6759,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3427⟩,⟨⟨(R u79 Z639 79),(R Z4885 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1816,(R Z5769 u106 106),Z1816,Z1816⟩,⟨(R u117 Z2738 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3712⟩,⟨⟨(R Z964 u91 91),Z5261,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u104 Z2060 104),Z6074,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u57 Z2922 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4382 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5533,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u111 Z2336 111),Z6526,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R Z3180 u64 64),(R (R Z7681 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4663,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1508,(R (R Z5627 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2610,(R (R Z6805 u64 64) u128 128),Z2610,Z2610⟩,Z3500⟩,⟨⟨(R u79 Z734 79),(R Z5108 u86 86),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5793,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2758 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3759⟩,⟨⟨(R u68 Z999 68),(R Z5429 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2089 57),Z6190,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2941 121),(R Z7349 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4152 u86 86) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,(R Z5457 u91 91),Z1079,Z1079⟩,⟨Z2213,Z6310,Z2213,Z2213⟩,⟨(R u57 Z3001 57),Z7444,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4444 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u90 Z1335 90),Z5568,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u111 Z2435 111),Z6646,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3259 u128 128),(R (R Z7790 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1694 65),(R (R Z5647 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2681,(R Z6859 u46 46),Z2681,Z2681⟩,Z3593⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5150 u86 86) u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u104 Z1952 104),Z5859,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2820 53),(R Z7141 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4204 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1158,(R Z5486 u91 91),Z1158,Z1158⟩,⟨Z2245,(R (R Z6398 u64 64) u128 128),Z2245,Z2245⟩,⟨Z3072,(R (R Z7560 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4465 u32 32) u96 96),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1403,(R (R Z5599 u32 32) u96 96),Z1403,Z1403⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),Z6732,(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,Z3382⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1765,Z5728,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3671⟩,⟨⟨(R Z888 u26 26),(R (R Z5236 u32 32) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z2004 104),Z6002,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),Z7236,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4336 u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1182,(R (R Z5514 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2294 u106 106),Z6454,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4572 u106 106),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1475,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6766,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3443⟩,⟨⟨(R Z650 u78 78),(R Z4894 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1827 4),(R Z5774 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3719⟩,⟨⟨(R Z969 u91 91),Z5284,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z2068 104),Z6106,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2929 57),Z7294,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4414,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5539,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2377,Z6544,Z2377,Z2377⟩,⟨(R (R Z3184 u46 46) u64 64),Z7692,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z436,Z4683,Z436,Z436⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5631 u32 32) u96 96),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2634,(R Z6814 u46 46),Z2634,Z2634⟩,Z3527⟩,⟨⟨(R u79 Z739 79),(R (R (R (R Z5117 u32 32) u86 86) u96 96) u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u53 Z1874 53),Z5801,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z7072,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3763⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2125 121),Z6214,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4166 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,(R Z5463 u91 91),Z1093,Z1093⟩,⟨(R u111 Z2222 111),Z6330,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3011 57),(R (R Z7467 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z250,(R (R Z4449 u32 32) u96 96),Z250,Z250⟩,⟨(R u90 Z1339 90),Z5583,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u111 (R u79 Z2440 79) 111),(R (R Z6685 u64 64) u128 128),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3331,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4810 u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1729,(R (R Z5651 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2694,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2694,Z2694⟩,Z3603⟩,⟨⟨(R u79 Z793 79),(R Z5173 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1962 104),Z5867,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2834 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4220,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1164,(R Z5493 u91 91),Z1164,Z1164⟩,⟨Z2256,Z6410,Z2256,Z2256⟩,⟨Z3086,(R Z7574 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z335 4),Z4494,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1418 u26 26),(R (R Z5603 u32 32) u96 96),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u111 Z2484 111),Z6738,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3388⟩,⟨⟨Z599,(R (R Z4859 u78 78) u106 106),Z599,Z599⟩,⟨Z1788,Z5736,Z1788,Z1788⟩,⟨(R u53 Z2726 53),(R Z6978 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3677⟩,⟨⟨Z922,(R (R Z5240 u32 32) u96 96),Z922,Z922⟩,⟨(R u104 Z2010 104),(R Z6014 u46 46),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2904 104),(R Z7244 u46 46),(R u104 Z2904 104),(R u104 Z2904 104)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4354 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1208 u32 32),(R (R Z5518 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6489 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7645,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z387,(R Z4586 u106 106),Z387,Z387⟩,⟨Z1484,(R (R Z5619 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2581,(R (R Z6778 u64 64) u128 128),Z2581,Z2581⟩,Z3458⟩,⟨⟨Z657,(R Z4901 u78 78),Z657,Z657⟩,⟨(R u4 Z1838 4),(R Z5779 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z7042,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3733⟩,⟨⟨(R u4 Z978 4),Z5297,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 Z2076 104),Z6134,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2933 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3963⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4426 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u90 Z1315 90),(R Z5550 u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6564,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3207 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z464 u26 26),Z4702,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1564,(R (R Z5635 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2648,(R Z6825 u46 46),Z2648,Z2648⟩,Z3540⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R (R Z5121 u32 32) u86 86) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u117 Z1903 117),Z5823,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2782 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3780⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2138,Z6234,Z2138,Z2138⟩,⟨(R u57 Z2949 57),Z7418,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4184 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z5472 u91 91) u106 106),Z1129,Z1129⟩,⟨Z2230,(R (R Z6348 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z3015 57),Z7492,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4454 u32 32) u96 96),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1344,(R (R Z5589 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u111 Z2444 111),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3351⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1738,Z5675,Z1738,Z1738⟩,⟨Z2704,Z6910,Z2704,Z2704⟩,Z3637⟩,⟨⟨(R u65 Z840 65),(R Z5217 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1966 104),Z5966,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2844 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4250,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1173,(R Z5501 u91 91),Z1173,Z1173⟩,⟨Z2274,Z6418,Z2274,Z2274⟩,⟨Z3093,(R (R Z7587 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z346 4),Z4536,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1436 90),(R (R Z5607 u32 32) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u104 Z2491 104),(R Z6744 u46 46),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3420⟩,⟨⟨(R Z620 u15 15),(R Z4873 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1808,(R Z5758 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2732 53),Z6996,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3684⟩,⟨⟨Z940,(R (R Z5244 u32 32) u96 96),Z940,Z940⟩,⟨(R u111 Z2014 111),Z6034,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2917 57),(R Z7253 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4369 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5523,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u111 Z2323 111),Z6494,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7659 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4611,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1497,(R (R Z5623 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2598,Z6784,Z2598,Z2598⟩,Z3472⟩,⟨⟨Z664,(R (R (R (R Z5089 u32 32) u86 86) u91 91) u96 96),Z664,Z664⟩,⟨(R u68 Z1854 68),(R Z5787 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z7055,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3739⟩,⟨⟨(R u4 Z986 4),(R Z5422 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 Z2081 104),Z6170,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2937 121),Z7338,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u90 Z1320 90),Z5555,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6581,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7740 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4730,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u79 Z1593 79),(R (R Z5639 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2660,Z6834,Z2660,Z2660⟩,Z3577⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5125 u32 32) u86 86) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u117 Z1917 117),Z5841,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,Z7108,Z2806,Z2806⟩,Z3787⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2159 u46 46),Z6274,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2973 121),Z7425,(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4136 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25987 ok25987)
