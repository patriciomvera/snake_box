import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31616 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3449251) (lf 936849883737489464) (lf 155655)) (node (lf 15637749927) (lf 125358016593996) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412305) (lf 8855473095452583051340) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057856721) (lf 855766402102116366) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403045515) (lf 112159112134702) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025196665124454420) (lf 1080976068271767598) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 9298194960918998990938) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 5682272796012252938260) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810731505810817156) (lf 112159112151116) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 8265123228703135580212) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622460577) (lf 1022405086409916438) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211543) (lf 999902481436082198) (lf 3211543) (lf 3211543))) (node (node (lf 2214780943) (lf 1080990363466727526) (lf 2214780943) (lf 2214780943)) (node (lf 4899528773) (lf 8412634134196832010298) (lf 4899528773) (lf 4899528773)) (node (lf 1080992018976014504) (lf 1556579) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3211601) (lf 7969876233336327274528) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 3441023) (lf 118759872987196) (lf 1597587)) (node (lf 26941189349391) (lf 123159664394326) (lf 26941189349391) (lf 26941189349391)) (node (lf 1080987069898621072) (lf 1144031961552699470) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811059) (lf 6493974567954688507918) (lf 811059) (lf 811059))) (node (node (lf 5301985295) (lf 131950455947310) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 1135024762163740718) (lf 1499191) (lf 1499191)) (node (lf 123159866572952) (lf 1135030259722158176) (lf 123159866572952) (lf 123159866572952)) (node (lf 68726792364093) (lf 7969822183543728963604) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3825410071) (lf 1135019265209892940) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866551) (lf 9298194940028278063156) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280612) (lf 1022418281220735008) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359023) (lf 14899396630) (lf 3359023) (lf 3359023))) (node (node (lf 3422855203) (lf 14362001454) (lf 3422855203) (lf 3422855203)) (node (lf 14564335817) (lf 963872582892437562) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 124809066020952) (lf 1941707) (lf 1941707)) (node (lf 3391835) (lf 127554087092256) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 12483354682) (lf 8560181070686570725444) (lf 581639)) (node (lf 11879645328) (lf 131956428636256) (lf 11879645328) (lf 11879645328)) (node (lf 6241853509) (lf 131949449314382) (lf 6241853509) (lf 6241853509)) (node (lf 8389599349) (lf 999895883829346318) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 1008905281503756340) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 1135039055815114798) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 1022413881831981068) (lf 53332555817037) (lf 53332555817037)) (node (lf 210015244730478) (lf 122055723548692) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 14563942553) (lf 1026938371710943318) (lf 14563942553) (lf 14563942553)) (node (lf 14161584323) (lf 1135007169977630774) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 124805576359972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 104463940157466) (lf 3424567) (lf 3424567))) (node (node (lf 1026913085091496068) (lf 125356405981236) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388872717) (lf 1026922977675739194) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 7674512144379207122956) (lf 8389501029) (lf 8389501029)) (node (lf 3424613) (lf 101166210285606) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646725) (lf 15301927012) (lf 122059750080592) (lf 1646725)) (node (lf 12148170915) (lf 16912449656) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1026938370838528086) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 882783598464761870) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422740499) (lf 981884783251111990) (lf 3422740499) (lf 3422740499)) (node (lf 8120639513) (lf 9371783757939645825076) (lf 8120639513) (lf 8120639513)) (node (lf 139653010940122) (lf 15234875406) (lf 139653010940122) (lf 139653010940122)) (node (lf 3211529) (lf 7305631311597431685142) (lf 3211529) (lf 3211529))) (node (node (lf 12684894363) (lf 1144034161180262490) (lf 12684894363) (lf 12684894363)) (node (lf 1026932878448541828) (lf 8412724203990356328502) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 1022420481854636088) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178821) (lf 7969741125347505913888) (lf 3178821) (lf 3178821))) (node (node (lf 1035927981128999046) (lf 139650191573046) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1062962225558880396) (lf 9298122895628379537484) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927727) (lf 103363488743436) (lf 7449927727) (lf 7449927727)) (node (lf 3375473) (lf 118759067680816) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 122058139467832) (lf 1138821)) (node (lf 12416589993) (lf 138552156323916) (lf 12416589993) (lf 12416589993)) (node (lf 101553901350691461164236816) (lf 1080976068808933452) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919587536) (lf 675618015605342222) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624369291) (lf 9060335662) (lf 13624369291) (lf 13624369291)) (node (lf 134702859493557) (lf 119852807864366) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288969) (lf 9372026973210245202010) (lf 6510288969) (lf 6510288969)) (node (lf 113643491687329514818043960) (lf 5903651739295679725588) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84023517546404981246148614) (lf 981896877879017548) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224218816401005428890) (lf 9298140896832749518900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709957996704) (lf 1022435872735952918) (lf 123709957996704) (lf 123709957996704)) (node (lf 3408159) (lf 122058542596118) (lf 3408159) (lf 3408159))) (node (node (lf 157232310435854) (lf 131950456012912) (lf 157232310435854) (lf 157232310435854)) (node (lf 5436416069) (lf 9371864826031473524794) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 15235317828) (lf 893003) (lf 893003)) (node (lf 3375445) (lf 108862389141536) (lf 3375445) (lf 3375445)))) (node (node (node (lf 106501) (lf 1089543) (lf 127555966140476) (lf 106501)) (node (lf 11142328842871013457958) (lf 14362280022) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 745555) (lf 119854821228622) (lf 745555) (lf 745555)) (node (lf 2056437) (lf 7674566188674247294990) (lf 2056437) (lf 2056437))) (node (node (lf 9664848006) (lf 138547525812270) (lf 9664848006) (lf 9664848006)) (node (lf 11437512781245968695318) (lf 1135026961187029038) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12765696388745191309338) (lf 9298240002412830916708) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020088513050138345532) (lf 7674692292762348781588) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972893717) (lf 123154362794062) (lf 5972893717) (lf 5972893717)) (node (lf 17047216310) (lf 1144013269855305780) (lf 17047216310) (lf 17047216310)) (node (lf 134705812644037) (lf 1022431475360464928) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522863) (lf 7231844337501482516506) (lf 3522863) (lf 3522863))) (node (node (lf 11476983971) (lf 15435874350) (lf 11476983971) (lf 11476983971)) (node (lf 5302231115) (lf 8412697184591615311930) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 15235481688) (lf 1958091) (lf 1958091)) (node (lf 3539291) (lf 828752497564123172) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1630343) (lf 14362001413) (lf 122058944774212) (lf 1630343)) (node (lf 131953274978448) (lf 126459138850916) (lf 131953274978448) (lf 131953274978448)) (node (lf 12544308438262711205956) (lf 139646433427534) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8389566565) (lf 101164599672846) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 1080962875541815348) (lf 14026940559) (lf 14026940559)) (node (lf 7010591510958326464662) (lf 1144052852273938478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605901) (lf 1022435872064864268) (lf 68725718605901) (lf 68725718605901)) (node (lf 1148555360443678942) (lf 6493947550754970746902) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3959644171) (lf 1080981567373705302) (lf 3959644171) (lf 3959644171)) (node (lf 8338874188302428700867) (lf 8412679167994082541622) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 1022424878693253158) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359035) (lf 936833391063072794) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 9298239979323086733370) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980517101) (lf 693631314603229196) (lf 16980517101) (lf 16980517101)) (node (lf 3408231) (lf 114360350015526) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384601) (lf 16107217008) (lf 122060286951512) (lf 1384601)) (node (lf 12282388627) (lf 100060793061422) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 9298239994716249522262) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800631) (lf 108861181181966) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 100064484589622) (lf 12013707411) (lf 12013707411)) (node (lf 101717040857256) (lf 8855355988668131672116) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332555800657) (lf 1022405086275698708) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 8560009908611962896406) (lf 3326217) (lf 3326217))) (node (node (lf 10805747853) (lf 1080987064931844192) (lf 10805747853) (lf 10805747853)) (node (lf 56630151028807) (lf 8486529194683838267446) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807456308923179341512744) (lf 972878682836893752) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162439) (lf 96767761055776) (lf 3162439) (lf 3162439))) (node (node (lf 3288670247) (lf 119859250413626) (lf 3288670247) (lf 3288670247)) (node (lf 43435743043599) (lf 8486484170782192386124) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 114358605185036) (lf 16175194343) (lf 16175194343)) (node (lf 3482023) (lf 127555160834096) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 122058542907452) (lf 1138823)) (node (lf 3154468899) (lf 15033172046) (lf 3154468899) (lf 3154468899)) (node (lf 123709085556881) (lf 1144026463994839116) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367650955440) (lf 6789095451536813932558) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1207006482449645572) (lf 119855827861550) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 134702859460757) (lf 131948912164910) (lf 134702859460757) (lf 134702859460757)) (node (lf 103972048137830297584074776) (lf 8486529217773582450784) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007707) (lf 720657310414012436) (lf 1007707) (lf 1007707))) (node (node (lf 819738705199775878) (lf 1035940073541779532) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8389107771) (lf 9298167918430513791028) (lf 8389107771) (lf 8389107771)) (node (lf 811075) (lf 1022405086678351898) (lf 811075) (lf 811075)) (node (lf 3195173) (lf 108861718052886) (lf 3195173) (lf 3195173))) (node (node (lf 270353) (lf 138547525812344) (lf 270353) (lf 270353)) (node (lf 7047159881) (lf 1080966172667134010) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 124809469542470) (lf 909355) (lf 909355)) (node (lf 3359063) (lf 972865486616985632) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155205) (lf 12080021509) (lf 13289111622) (lf 1155205)) (node (lf 11142328842320922066958) (lf 125358956118106) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 123153356161102) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 87970459942926) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 837768495663366196) (lf 2214731791) (lf 2214731791)) (node (lf 101717107957927) (lf 1135030259721961518) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 9298240003512342544486) (lf 122610245066907) (lf 122610245066907)) (node (lf 1139548161054703804) (lf 104463537504276) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893333) (lf 8926462030) (lf 10268893333) (lf 10268893333)) (node (lf 3825606689) (lf 9297996782744185028662) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229124) (lf 1044959918857977888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277107) (lf 999887088541499418) (lf 3277107) (lf 3277107))) (node (node (lf 55528894308389) (lf 17046683694) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980291) (lf 9371927876426256826426) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 127558584352872) (lf 2056395) (lf 2056395)) (node (lf 3375457) (lf 103365099356196) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605869320014184452) (lf 14630821978) (lf 114362497499206) (lf 79791760605869320014184452)) (node (lf 3959857203) (lf 139653278580836) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 8486484176279750525014) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 103363622961166) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879587985) (lf 1144013269854748677) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 8855256909476329340980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 675618016075104270) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 7674539171474529533974) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12550627467) (lf 1008926172224684122) (lf 12550627467) (lf 12550627467)) (node (lf 6778593349) (lf 9298122883533751631926) (lf 6778593349) (lf 6778593349)) (node (lf 9076870067985174806694) (lf 1044959919260631078) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 999917874867535898) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120682653817520134) (lf 12214452278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323589) (lf 981896874993238092) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 87970325725196) (lf 16980484301) (lf 16980484301)) (node (lf 3539303) (lf 101166881374256) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1138699) (lf 16912523388) (lf 1818716) (lf 1138699)) (node (lf 31339638579237) (lf 1080963973643681838) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068439) (lf 8486511200076538052698) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 972855591012335630) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 102263507501114) (lf 14161207443) (lf 14161207443)) (node (lf 101716906541208) (lf 1080962874132250676) (lf 101716906541208) (lf 101716906541208)) (node (lf 1585320401323098192) (lf 1022420479438716948) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293453) (lf 792716003963699222) (lf 3293453) (lf 3293453))) (node (node (lf 846764701211852940) (lf 1144037459580928096) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 98531217785703672605851654) (lf 9298194941127789690934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 12349038648) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375437) (lf 855787294031314976) (lf 3375437) (lf 3375437))) (node (node (lf 3825541157) (lf 131953878499386) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758518798) (lf 9371927886321861476428) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856913489) (lf 127552744914956) (lf 62129856913489) (lf 62129856913489)) (node (lf 3391859) (lf 103366441533496) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 107764756545596) (lf 1204363)) (node (lf 12550758563) (lf 983118) (lf 12550758563) (lf 12550758563)) (node (lf 1080987069898653896) (lf 1035945568885194830) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 958515) (lf 7674539167076483022862) (lf 958515) (lf 958515))) (node (node (lf 918813498284261508) (lf 125353386082350) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759956) (lf 981902372551442478) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008925627905540248) (lf 9298194964217533874272) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056411) (lf 738671708923527188) (lf 2056411) (lf 2056411))) (node (node (lf 963870385950048390) (lf 112159112495180) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139100906021045) (lf 1026919679140855860) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 124804905271322) (lf 1859747) (lf 1859747)) (node (lf 3326245) (lf 999917874599100438) (lf 3326245) (lf 3326245))) (node (node (lf 123156108083344) (lf 12214255662) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638012103) (lf 8043744288718243676218) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 124808529150032) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490135) (lf 122056528855072) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 12214902838) (lf 14899724380) (lf 1105927)) (node (lf 7583703087) (lf 138553095848026) (lf 7583703087) (lf 7583703087)) (node (lf 6241853523) (lf 1080990361923141710) (lf 6241853523) (lf 6241853523)) (node (lf 1859763) (lf 747675609643401230) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 98965106835508) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 1080990361923141678) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126021967331803290) (lf 1144052852273938552) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2089087) (lf 108861583835156) (lf 2089087) (lf 2089087))) (node (node (lf 10805780629) (lf 139647037456462) (lf 10805780629) (lf 10805780629)) (node (lf 175925618933792) (lf 9298077847537477845046) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074083391570215076) (lf 1022420480512458788) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 828747000005984282) (lf 3473717) (lf 3473717))) (node (node (lf 125905424130211) (lf 12080234548) (lf 125905424130211) (lf 125905424130211)) (node (lf 14698504331) (lf 1008908579166224442) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 639588119074684940) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 114360215797796) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646727) (lf 15033171975) (lf 14899789894) (lf 1646727)) (node (lf 3959840787) (lf 139653412798566) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419007622332438) (lf 8855446079352376918102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547829) (lf 972881982646845454) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 837769595174993974) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 837768491972378676) (lf 66524279136309) (lf 66524279136309)) (node (lf 140202833862871) (lf 936826794463068174) (lf 140202833862871) (lf 140202833862871)) (node (lf 3514795) (lf 6051252714582900473878) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868939) (lf 119855693889626) (lf 120409073868939) (lf 120409073868939)) (node (lf 125907840344261) (lf 8855419040162426601526) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498665) (lf 124806381666352) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408193) (lf 10335518746) (lf 3408193) (lf 3408193))) (node (node (lf 127005875298467) (lf 125356540198966) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027697860) (lf 1135019264605536332) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211023) (lf 7231952416195958210572) (lf 7584211023) (lf 7584211023)) (node (lf 3391851) (lf 882802290162434096) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9597722763) (lf 17046683655) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 1008908577555300398) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 8486529214475047567450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 1044913185855602702) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1008908580172857402) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446215706) (lf 8855401024664405458996) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12986944727638820388896) (lf 1022435872601735188) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227925) (lf 999900282412793878) (lf 3227925) (lf 3227925))) (node (node (lf 103364428988556) (lf 1080989263955099748) (lf 103364428988556) (lf 103364428988556)) (node (lf 1035937878814244998) (lf 918836583800078394) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110461608) (lf 124809469460540) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408207) (lf 104464342810656) (lf 3408207) (lf 3408207))) (node (node (lf 7046897705) (lf 13690847308) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434573) (lf 8855464088253328293964) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 666610816350584846) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3252619) (lf 7969876246530466807864) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286739) (lf 3473785) (lf 114361557975096) (lf 286739)) (node (lf 11879653541) (lf 126457528238156) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192781) (lf 1035940072535146572) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 7231799294908138962958) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476787339) (lf 112159246352430) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 112158239719470) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 9371981937213971415130) (lf 6510288983) (lf 6510288983)) (node (lf 13872496543863466164312) (lf 5903633724897170210836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237015) (lf 112159246368844) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 8412697181293080428596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958062288) (lf 1022420479572934678) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227927) (lf 103364159832086) (lf 3227927) (lf 3227927))) (node (node (lf 1812127759) (lf 126452897874022) (lf 1812127759) (lf 1812127759)) (node (lf 5436416071) (lf 8855355991966666555450) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 2056382) (lf 909421) (lf 909421)) (node (lf 3244369) (lf 882793494069411872) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 3473791) (lf 122058407903292) (lf 1597603)) (node (lf 26941189316623) (lf 125358687682646) (lf 26941189316623) (lf 26941189316623)) (node (lf 8855446076609772716176) (lf 1008926169741606990) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 855771899660337166) (lf 679987) (lf 679987))) (node (node (lf 81605370723237347941498886) (lf 8926461998) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 1008926169741606958) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 9372081019704308629600) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347548) (lf 828743701471100948) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893719) (lf 1135019265344110668) (lf 5972893719) (lf 5972893719)) (node (lf 12819316918) (lf 1080962874669400116) (lf 12819316918) (lf 12819316918)) (node (lf 107598678058756990325784612) (lf 1022420480244023328) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408175) (lf 127553416003606) (lf 3408175) (lf 3408175))) (node (node (lf 3422871587) (lf 14630469678) (lf 3422871587) (lf 3422871587)) (node (lf 15638077641) (lf 9298122885732774887482) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 124809469689944) (lf 1941675) (lf 1941675)) (node (lf 3440987) (lf 792723700545093668) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1171591) (lf 13691297868) (lf 108864805060676) (lf 1171591)) (node (lf 16107577512) (lf 15033368672) (lf 16107577512) (lf 16107577512)) (node (lf 6241853461) (lf 1135039055815114830) (lf 6241853461) (lf 6241853461)) (node (lf 8121131109) (lf 96766553096206) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 1008905281637974068) (lf 9731956877) (lf 9731956877)) (node (lf 105015642742935) (lf 1144046255204073518) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725987057755) (lf 1022420478901846028) (lf 68725987057755) (lf 68725987057755)) (node (lf 1720444884832141422) (lf 9932865556) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14564139161) (lf 1026938369496236039) (lf 14564139161) (lf 14564139161)) (node (lf 13624729795) (lf 1144014369366589494) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1044959919126413348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 122058542628890) (lf 3473719) (lf 3473719))) (node (node (lf 8412526037914533249156) (lf 126455917625396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 51132727140365) (lf 9371972912422530613306) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693645) (lf 81373255860236) (lf 7315693645) (lf 7315693645)) (node (lf 3457381) (lf 103365233573926) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253521) (lf 15435874309) (lf 13959397456) (lf 1253521)) (node (lf 12148170899) (lf 17046683768) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 9371972927815693402198) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 999906878945787918) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 1026920779524898870) (lf 3422773267) (lf 3422773267)) (node (lf 94300641405253634983526424) (lf 918833285265195060) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139653010940118) (lf 16845488142) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227913) (lf 7674566193072293806102) (lf 3227913) (lf 3227913))) (node (node (lf 10403094669) (lf 1026943869403299936) (lf 10403094669) (lf 10403094669)) (node (lf 1026932878649892996) (lf 8855446061760190873654) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500738601) (lf 936849884207251512) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195205) (lf 91270202834976) (lf 3195205) (lf 3195205))) (node (node (lf 1035927981061849222) (lf 112162668904506) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062963875027648652) (lf 9371909871923351961676) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523735119) (lf 12751831052) (lf 8523735119) (lf 8523735119)) (node (lf 3408241) (lf 1044931877553274928) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 12348784696) (lf 1204357)) (node (lf 15637815465) (lf 139651667968076) (lf 15637815465) (lf 15637815465)) (node (lf 123709085556937) (lf 9298239989218691383372) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587504) (lf 999881590177972238) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1155085) (lf 117656670355502) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 123151745400878) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967257) (lf 1135026961187274842) (lf 8120967257) (lf 8120967257)) (node (lf 13872496542763149099064) (lf 84672327663636) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 100615582834835) (lf 981896878013235276) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227823600260169882) (lf 9371927873127721943092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709555343520) (lf 124804636835862) (lf 123709555343520) (lf 123709555343520)) (node (lf 3490079) (lf 12751912982) (lf 3490079) (lf 3490079))) (node (node (lf 157231907782670) (lf 1135039056419192944) (lf 157231907782670) (lf 157231907782670)) (node (lf 7047028805) (lf 963872580610670650) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 1022431477910601798) (lf 892971) (lf 892971)) (node (lf 3424597) (lf 936836689597956128) (lf 3424597) (lf 3424597)))) (node (node (node (lf 172037) (lf 100064618266629) (lf 122058945577028) (lf 172037)) (node (lf 91277957880799342247591950) (lf 138552827412566) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6107619411) (lf 1135026961187029070) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 7969714093854136991758) (lf 2007267) (lf 2007267))) (node (node (lf 9597698182) (lf 139646903238702) (lf 9597698182) (lf 9597698182)) (node (lf 11437512781245968597014) (lf 1026943867054456878) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584816600607743361050) (lf 9372026978707803340900) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 114852565098911132447113276) (lf 7969840197942238478356) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825475609) (lf 125353251864654) (lf 3825475609) (lf 3825475609)) (node (lf 4094107697) (lf 9372080995515052818484) (lf 4094107697) (lf 4094107697)) (node (lf 134705812644005) (lf 1022435873407041568) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244337) (lf 7305631313796454940698) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 16107044910) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 8855419042361449857082) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 15235530844) (lf 1958059) (lf 1958059)) (node (lf 3195229) (lf 101166076067876) (lf 3195229) (lf 3195229)))) (node (node (node (lf 204817) (lf 14362001415) (lf 13154091076) (lf 204817)) (node (lf 131953274978448) (lf 131956697071716) (lf 131953274978448) (lf 131953274978448)) (node (lf 12544308438262711205908) (lf 1144052852273938510) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1024117) (lf 855787292823355406) (lf 1024117) (lf 1024117))) (node (node (lf 10805715085) (lf 98964972961844) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 819754093462863924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 124803965747212) (lf 6510321741) (lf 6510321741)) (node (lf 1148555360443678910) (lf 855768601662275606) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6107389979) (lf 117656804851798) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 8486466144289054965814) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 936839988602601510) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391803) (lf 8560226083593100328986) (lf 3391803) (lf 3391803))) (node (node (lf 56628003282983) (lf 139650057355316) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082885) (lf 9372026955618059157562) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 7231844329804901122060) (lf 16175177933) (lf 16175177933)) (node (lf 3424615) (lf 11140825126) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646745) (lf 16107233392) (lf 14496268376) (lf 1646745)) (node (lf 12550824099) (lf 963870381587218478) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 9372026971011221946454) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 936826793993306126) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1135007169977434117) (lf 14161191059) (lf 14161191059)) (node (lf 101717040857240) (lf 9298077846437966217268) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555800609) (lf 1022407285298987028) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178765) (lf 87970996813846) (lf 3178765) (lf 3178765))) (node (node (lf 12684894357) (lf 123154228772960) (lf 12684894357) (lf 12684894357)) (node (lf 56630151012419) (lf 8855464076158700388406) (lf 56630151012419) (lf 56630151012419)) (node (lf 108807751488355205353373736) (lf 124806918537272) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211591) (lf 828750298540867616) (lf 3211591) (lf 3211591))) (node (node (lf 3825541159) (lf 123157785346106) (lf 3825541159) (lf 3825541159)) (node (lf 12322920481182758551622) (lf 8855419052257054507084) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114734831) (lf 118756651761676) (lf 17114734831) (lf 17114734831)) (node (lf 3506545) (lf 7674692312553558081592) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 12752224316) (lf 1204359)) (node (lf 3959808043) (lf 15301640270) (lf 3959808043) (lf 3959808043)) (node (lf 132505178579089) (lf 9372081008709192351820) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085497268139327664) (lf 855768601125404686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1207006482650996740) (lf 123154228576302) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 134702322458773) (lf 8053702702) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 8855464099248444571744) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007675) (lf 999887088138846228) (lf 1007675) (lf 1007675))) (node (node (lf 963853893275631750) (lf 1080976069681348684) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860085) (lf 9371954894725486215220) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 1022413882771505178) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 936831192039817238) (lf 3227941) (lf 3227941))) (node (node (lf 794657) (lf 1144052852743716988) (lf 794657) (lf 794657)) (node (lf 13490512069) (lf 102262635085882) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 1044959921408114758) (lf 811083) (lf 811083)) (node (lf 3408215) (lf 999917875270189088) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1220741) (lf 12080685108) (lf 13960200272) (lf 1220741)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1135030259721961550) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 90169483231246) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 837768495797583924) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957911) (lf 1035953265466703918) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 1135033558257041510) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105000128700) (lf 12751896596) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10805780631) (lf 9060679758) (lf 10805780631) (lf 10805780631)) (node (lf 175925887434800) (lf 7896125297933001785398) (lf 175925887434800) (lf 175925887434800)) (node (lf 9003074085041039229092) (lf 15235022880) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309875) (lf 87971265249306) (lf 3309875) (lf 3309875))) (node (node (lf 10773132748219717271556) (lf 100067638165556) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14698520779) (lf 8412724206189379584058) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 1859806) (lf 2056363) (lf 2056363)) (node (lf 3408225) (lf 104464611246116) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1187975) (lf 14630469639) (lf 118760544075846) (lf 1187975)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 8855419057754612645974) (lf 48934106488855) (lf 48934106488855)) (node (lf 958517) (lf 882809990099271694) (lf 958517) (lf 958517))) (node (node (lf 14027071633) (lf 1144013270325116980) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 9297978767246163886132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861196) (lf 1022399588314824718) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3162371) (lf 693636812161368086) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 1008926172358901850) (lf 14698111115) (lf 14698111115)) (node (lf 6778626117) (lf 8265123229802647207990) (lf 6778626117) (lf 6778626117)) (node (lf 1908841) (lf 15235072038) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 118757591285786) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952419553286) (lf 117659958689846) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724033677) (lf 1035940071326990412) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7674584201973245181964) (lf 1957999) (lf 1957999)) (node (lf 3260777) (lf 103365904662576) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1006739467) (lf 16912539772) (lf 15570108508) (lf 1006739467)) (node (lf 31339638579221) (lf 1135007169977434158) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 8855446081551400173658) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 999917874062229518) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 102263641718842) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 98964100202548) (lf 1531963) (lf 1531963)) (node (lf 1585320401323098144) (lf 1022425976996937748) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326221) (lf 999895884366217238) (lf 3326221) (lf 3326221))) (node (node (lf 87971266199692) (lf 1144037459715145824) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217821732469624815622) (lf 9298239977124063477814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 124807321976892) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440973) (lf 846764697050382368) (lf 3440973) (lf 3440973))) (node (node (lf 7046766629) (lf 12483231802) (lf 7046766629) (lf 7046766629)) (node (lf 12322920480632667160590) (lf 1008918474770874444) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129454063665) (lf 5534689832924518449166) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424627) (lf 104465953423416) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 108864268189756) (lf 1335435)) (node (lf 12550758539) (lf 16912449614) (lf 12550758539) (lf 12550758539)) (node (lf 1008921229187940496) (lf 1080981565829988430) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974947) (lf 693632414114856974) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 126452763508782) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 1008923970718318638) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687640) (lf 1080987063925211232) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056379) (lf 96766955749396) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 112158239719431) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 9371972909123995729972) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 1022407286104293408) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 118757322850326) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 12482723886) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 8265105217603160948794) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 124809469624400) (lf 1958125) (lf 1958125)) (node (lf 3539287) (lf 1044923081460252704) (lf 3539287) (lf 3539287)))) (node (node (node (lf 122887) (lf 12482723845) (lf 1556572) (lf 122887)) (node (lf 7583703081) (lf 139652607492186) (lf 7583703081) (lf 7583703081)) (node (lf 5973368901) (lf 126451891093582) (lf 5973368901) (lf 5973368901)) (node (lf 1728691) (lf 91268994875406) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 963869285364187188) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 126451891093550) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020317460381850) (lf 1022395190134030348) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1720444884832141422) (lf 936830092528189460) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12416393365) (lf 981902375571374166) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 1008906378532208694) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1022425978070679588) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 101165404979226) (lf 3522869) (lf 3522869))) (node (node (lf 125906229436579) (lf 117659824472116) (lf 125906229436579) (lf 125906229436579)) (node (lf 981896882577490058) (lf 9298167921729048674362) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584194661) (lf 78074720927756) (lf 7584194661) (lf 7584194661)) (node (lf 3514795) (lf 11006607396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 15033491552) (lf 127556637229126) (lf 1187973)) (node (lf 92484965266054652776169490) (lf 16107110512) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 122610110882003) (lf 9298167937122211463254) (lf 122610110882003) (lf 122610110882003)) (node (lf 138554908639412) (lf 104463134851086) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1812111379) (lf 918834388467810358) (lf 1812111379) (lf 1812111379)) (node (lf 8120639543) (lf 8264979113515059462196) (lf 8120639543) (lf 8120639543)) (node (lf 140202699612375) (lf 1022431474152505358) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 6493974572352735019030) (lf 3547567) (lf 3547567))) (node (node (lf 981886983751221386) (lf 119854821228551) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 918844288368394372) (lf 981884782378696758) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642343) (lf 1044959919931719728) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 14899429402) (lf 3440961) (lf 3440961))) (node (node (lf 819747502366670982) (lf 131953610063926) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 936861435992506508) (lf 8043744298613848326220) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584210991) (lf 7674674273965792755724) (lf 7584210991) (lf 7584210991)) (node (lf 3457387) (lf 107763951239216) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10403029131) (lf 98964972404782) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 1135009369000722478) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 8855464095949909688410) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 9530212366) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836929063844724740) (lf 102263507845178) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104749883086422042) (lf 963869284357554228) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025179345) (lf 124804502618132) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277077) (lf 101165136543766) (lf 3277077) (lf 3277077))) (node (node (lf 103364831641740) (lf 125352379449351) (lf 103364831641740) (lf 103364831641740)) (node (lf 8486466154191170060422) (lf 7896125300132025040954) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 16845865020) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440975) (lf 122058542678048) (lf 3440975) (lf 3440975))) (node (node (lf 11342766245) (lf 117661435084876) (lf 11342766245) (lf 11342766245)) (node (lf 44535523155985) (lf 1026932873280389196) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192074449) (lf 999880490666328078) (lf 132507192074449) (lf 132507192074449)) (node (lf 3375481) (lf 882806688208945208) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548899) (lf 3506553) (lf 972878680756518968) (lf 548899)) (node (lf 12416524453) (lf 131955086458956) (lf 12416524453) (lf 12416524453)) (node (lf 101553310987325458780586000) (lf 9298194953222417596492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057660081) (lf 7305586271203111387150) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624270987) (lf 8926117934) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995733) (lf 1135019264605519918) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901719) (lf 1080983765390327898) (lf 8120901719) (lf 8120901719)) (node (lf 13872496543863466164280) (lf 999881590580625428) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838675991) (lf 963882479369502796) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 8855419039062914973748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976446263456) (lf 1022425977131155478) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326231) (lf 972881983183716374) (lf 3326231) (lf 3326231))) (node (node (lf 157232310468630) (lf 1135033558995271782) (lf 157232310468630) (lf 157232310468630)) (node (lf 5973286983) (lf 918836586618650682) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 1022425980218163268) (lf 893027) (lf 893027)) (node (lf 3260753) (lf 999906880153747488) (lf 3260753) (lf 3260753)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 12617220156) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 126458199326806) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 1026940568519524430) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 7231844330904412749838) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 79174434898054) (lf 9060679726) (lf 79174434898054) (lf 79174434898054)) (node (lf 30239992635415) (lf 1080983764853276718) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191374922) (lf 8855473108646722584676) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14020088513050675347516) (lf 101165002326036) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797333) (lf 119855827861582) (lf 2214797333) (lf 2214797333)) (node (lf 139650796044470) (lf 9372026952319524274228) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076771388835266596) (lf 1022424878290599968) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440943) (lf 6493974574551758274586) (lf 3440943) (lf 3440943))) (node (node (lf 11208532131) (lf 15033172014) (lf 11208532131) (lf 11208532131)) (node (lf 15638143177) (lf 9371909862027747311674) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 1044959922616074328) (lf 1958115) (lf 1958115)) (node (lf 3473755) (lf 96768029491236) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1237127) (lf 13691314252) (lf 114362363281476) (lf 1237127)) (node (lf 131953274978448) (lf 138553498501216) (lf 131953274978448) (lf 131953274978448)) (node (lf 5973254165) (lf 1144046255204073550) (lf 5973254165) (lf 5973254165)) (node (lf 991349) (lf 828740402936217614) (lf 991349) (lf 991349))) (node (node (lf 10805715087) (lf 1026919680013271092) (lf 10805715087) (lf 10805715087)) (node (lf 135802505322647) (lf 138546787581998) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869901) (lf 1022424876948422668) (lf 6241869901) (lf 6241869901)) (node (lf 140204310257855) (lf 14899380244) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7969822190145161576596) (lf 1026938371845161046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161600707) (lf 8043744286519220420662) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 15235055652) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 12751945754) (lf 3522871) (lf 3522871))) (node (node (lf 1026919682161262724) (lf 131953475846196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132458639373) (lf 9298194943326812946490) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 675616916093714444) (lf 8389501005) (lf 8389501005)) (node (lf 3506533) (lf 12752044070) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384593) (lf 15436128358) (lf 14899871824) (lf 1384593)) (node (lf 12550856883) (lf 139654889193596) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 8855473100950141190230) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 107761669537806) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 1026920779659116598) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974313) (lf 8265060178308352278580) (lf 101717107974313) (lf 101717107974313)) (node (lf 139652943790294) (lf 1022399588717477908) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260681) (lf 720658409925640214) (lf 3260681) (lf 3260681))) (node (node (lf 12684845205) (lf 1035951068658057312) (lf 12684845205) (lf 12684845205)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 972878681226281016) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260741) (lf 792721501521838112) (lf 3260741) (lf 3260741))) (node (node (lf 1384489) (lf 12482887738) (lf 1384489) (lf 1384489)) (node (lf 44535523139599) (lf 8265123241897275113548) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735087) (lf 107761535320076) (lf 8523735087) (lf 8523735087)) (node (lf 3441009) (lf 11811913776) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 14899675192) (lf 1335429)) (node (lf 15637881001) (lf 14362001486) (lf 15637881001) (lf 15637881001)) (node (lf 132505178579145) (lf 9372026965513663807564) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 82472901722126) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1206973497100812292) (lf 117656804573230) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 134702591025301) (lf 125351037091886) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288921) (lf 1144034160576233562) (lf 6510288921) (lf 6510288921)) (node (lf 1024123) (lf 7231844334202947633172) (lf 1024123) (lf 1024123))) (node (node (lf 118209782161559) (lf 1008918475643289676) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 8412724202890844700724) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 124809469149206) (lf 827491) (lf 827491)) (node (lf 3522847) (lf 882787996511272982) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 1135039056553410672) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 1008908577555464250) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 1022435875957178438) (lf 909411) (lf 909411)) (node (lf 3473749) (lf 999913477223612448) (lf 3473749) (lf 3473749)))) (node (node (node (lf 303109) (lf 1089582) (lf 13154893892) (lf 303109)) (node (lf 11142328842871013457934) (lf 139652339056726) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14698602707) (lf 1144034160575987790) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 720654011879129102) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 139647037456430) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 1080987063388209198) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388194831515674) (lf 1135032458745413732) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14020088509751603462204) (lf 846758099980615700) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 5972959257) (lf 131950321729614) (lf 5972959257) (lf 5972959257)) (node (lf 4094107681) (lf 8264979114614571089974) (lf 4094107681) (lf 4094107681)) (node (lf 128108474179749) (lf 124805307924512) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 7674566195271317061658) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 983086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107553867) (lf 981886981401952314) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 127558583386204) (lf 1859787) (lf 1859787)) (node (lf 3342685) (lf 7674692301558441803812) (lf 3342685) (lf 3342685)))) (node (node (node (lf 335889) (lf 14362402902) (lf 14899773508) (lf 335889)) (node (lf 1466419) (lf 15301804132) (lf 1466419) (lf 1466419)) (node (lf 12544308436063285182484) (lf 8265123247394833252438) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 8389566517) (lf 846754801445732366) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456909) (lf 98964099989511) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 8043600170231632674868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 124809469067276) (lf 8389402717) (lf 8389402717)) (node (lf 1148555360443547838) (lf 7231817313704694988822) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12550627475) (lf 1135024762902249558) (lf 12550627475) (lf 12550627475)) (node (lf 5167947843) (lf 8855401025763917086774) (lf 5167947843) (lf 5167947843)) (node (lf 8781695141208057757862) (lf 1022435873809694758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440955) (lf 114359544709146) (lf 3440955) (lf 3440955))) (node (node (lf 56628540203047) (lf 102266795671606) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 1135009369001230394) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 7674566187574735667212) (lf 16980484325) (lf 16980484325)) (node (lf 3457383) (lf 14899527718) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646761) (lf 983045) (lf 14899937368) (lf 1646761)) (node (lf 12550824083) (lf 981884780365135918) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 1135024762164019286) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798647) (lf 8560226076996030562318) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1135007170716205110) (lf 10403111059) (lf 10403111059)) (node (lf 833265998702641304) (lf 9371864822732938641460) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332555735073) (lf 1022408384810631188) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 747680007689912342) (lf 3195149) (lf 3195149))) (node (node (lf 12684894349) (lf 1135030260326170720) (lf 12684894349) (lf 12684894349)) (node (lf 56630687948871) (lf 1026920778652483638) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404901) (lf 12348842040) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293511) (lf 999900283083882528) (lf 3293511) (lf 3293511))) (node (node (lf 7046766631) (lf 125356808634426) (lf 7046766631) (lf 7046766631)) (node (lf 100949364581849158054887438) (lf 981896877006602316) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 9395994636) (lf 17114718439) (lf 17114718439)) (node (lf 3539313) (lf 846777891189915704) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 7969876248729490063420) (lf 1335431)) (node (lf 3154468875) (lf 15435874382) (lf 3154468875) (lf 3154468875)) (node (lf 132506252353737) (lf 981902372551442510) (lf 132506252353737) (lf 132506252353737)) (node (lf 974965) (lf 7231817309306648477710) (lf 974965) (lf 974965))) (node (node (lf 13758472331) (lf 123154362794030) (lf 13758472331) (lf 13758472331)) (node (lf 6936804533563976614036) (lf 138546787237934) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509721) (lf 8855473106447699329120) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072827) (lf 87970862596116) (lf 2072827) (lf 2072827))) (node (node (lf 7896026202252887867526) (lf 1080976069815566412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107765) (lf 8486529193584326639668) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 1022431474957811738) (lf 1892579) (lf 1892579)) (node (lf 3260709) (lf 8560226081394077073430) (lf 3260709) (lf 3260709))) (node (node (lf 15100813465) (lf 1144052852877934716) (lf 15100813465) (lf 15100813465)) (node (lf 14027399367) (lf 1135009369000886330) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 13288366150) (lf 811051) (lf 811051)) (node (lf 3424599) (lf 8560262115688654241824) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1351813) (lf 12080021511) (lf 122060287754328) (lf 1351813)) (node (lf 3288719401) (lf 131956025983066) (lf 3288719401) (lf 3288719401)) (node (lf 14698569875) (lf 1035953265466703950) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 7305658328797149446158) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 918833288956182580) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091751) (lf 1080989262411497518) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868874) (lf 9372081023002843512934) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139105000063164) (lf 7674728321559367811092) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 12416393367) (lf 138547525812302) (lf 12416393367) (lf 12416393367)) (node (lf 175925887434784) (lf 8043699250522946633782) (lf 175925887434784) (lf 175925887434784)) (node (lf 8707908163813707907236) (lf 1022408385884373028) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375413) (lf 91269800181786) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414891845003001860) (lf 102266661453876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 8486511182484352008250) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 15571116136) (lf 1663147) (lf 1663147)) (node (lf 3440993) (lf 12752027684) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1253511) (lf 14630838362) (lf 122059078991942) (lf 1253511)) (node (lf 3691405347) (lf 15436021862) (lf 3691405347) (lf 3691405347)) (node (lf 12618104419557713788998) (lf 9298140915524447191126) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549861) (lf 891817189354029070) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027202705) (lf 1144013269854748679) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 9371765743541136310324) (lf 1515577) (lf 1515577)) (node (lf 123710025195735) (lf 1022405085873045518) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260675) (lf 999883789738131478) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 1080983766396960858) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 8412697182392592056374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 1022420481317765168) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 122056126201882) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707747) (lf 119858981978166) (lf 100616656707747) (lf 100616656707747)) (node (lf 130306155323533) (lf 1080976068271784012) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 90169349013516) (lf 7584211047) (lf 7584211047)) (node (lf 3309929) (lf 104465416552496) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1812045835) (lf 17046683653) (lf 15571075176) (lf 1812045835)) (node (lf 29140480991253) (lf 918836583665713198) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 1008926171352268890) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783927) (lf 118756785979406) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 963872583899070522) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446281258) (lf 1135006070466002996) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1585320401323032608) (lf 936830092997951508) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162383) (lf 96767089967126) (lf 3162383) (lf 3162383))) (node (node (lf 103364831690900) (lf 1035953267681312868) (lf 103364831690900) (lf 103364831690900)) (node (lf 127008023044291) (lf 1135007169977974838) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388457) (lf 1022435875286089788) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457357) (lf 103364830920736) (lf 3457357) (lf 3457357))) (node (node (lf 3825606697) (lf 138550948364346) (lf 3825606697) (lf 3825606697)) (node (lf 1712209) (lf 9298167931624653324364) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 5682263785514463297550) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3506547) (lf 12752191544) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 114361826410556) (lf 1597579)) (node (lf 102266058326154) (lf 17046683726) (lf 102266058326154) (lf 102266058326154)) (node (lf 1080978823225868432) (lf 117655797940302) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974931) (lf 999883789201260558) (lf 974931) (lf 974931))) (node (node (lf 3154255887) (lf 126452897726510) (lf 3154255887) (lf 3154255887)) (node (lf 9002857884217955877012) (lf 1080981565829988398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311374549144) (lf 9298240000213807661152) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072701) (lf 7231952420594004721684) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 112159246712908) (lf 1677910037) (lf 1677910037)) (node (lf 16980091061) (lf 8855473082258443518004) (lf 16980091061) (lf 16980091061)) (node (lf 57731139018789) (lf 1022408385615937568) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 122055857766422) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 13690830894) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 8412679170193105797178) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 1044959922079203408) (lf 1941731) (lf 1941731)) (node (lf 3227993) (lf 10738171936) (lf 3227993) (lf 3227993)))) (node (node (node (lf 188423) (lf 12483338298) (lf 1818814) (lf 188423)) (node (lf 7583703057) (lf 125359358771296) (lf 7583703057) (lf 7583703057)) (node (lf 5973368853) (lf 1135033558256894030) (lf 5973368853) (lf 5973368853)) (node (lf 9224480056518695862450) (lf 855780695753490446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 981883683739484212) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669463) (lf 1135033558256893998) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956382669815962) (lf 1022398488668962828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1720444884832141422) (lf 114359142055956) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14563877013) (lf 1008923973201428566) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 1026920777310126134) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 936838889090973732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359031) (lf 846761398515499034) (lf 3359031) (lf 3359031))) (node (node (lf 125906229469349) (lf 119858847760436) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 6051198665889813790732) (lf 8389533805) (lf 8389533805)) (node (lf 3375461) (lf 127554355527716) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1253509) (lf 15301640197) (lf 999917878491414608) (lf 1253509)) (node (lf 12282405043) (lf 138554572243056) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 9371954913417183887446) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 122058542530574) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422724115) (lf 918834388602028086) (lf 3422724115) (lf 3422724115)) (node (lf 8120639541) (lf 8486340042399976734772) (lf 8120639541) (lf 8120639541)) (node (lf 123160269373654) (lf 124804099964942) (lf 123160269373654) (lf 123160269373654)) (node (lf 3383707) (lf 855771900197208086) (lf 3383707) (lf 3383707))) (node (node (lf 10805797013) (lf 1135026961925505114) (lf 10805797013) (lf 10805797013)) (node (lf 8412634141899923931268) (lf 9298140897932261146678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 15235153968) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522881) (lf 127553684439066) (lf 3522881) (lf 3522881))) (node (node (lf 1035920284480454790) (lf 12214796342) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707800064226900869260) (lf 8486466156383682871372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 828739303424589836) (lf 8523735143) (lf 8523735143)) (node (lf 3539307) (lf 108863462883376) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11476770955) (lf 100064484048942) (lf 11476770955) (lf 11476770955)) (node (lf 33538661720085) (lf 112155421147182) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 8855473103149164445786) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440295513) (lf 14899331086) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12147925139) (lf 102263642062906) (lf 12147925139) (lf 12147925139)) (node (lf 105016045559963) (lf 9298122882434240004148) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025179297) (lf 1044959918052671508) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293461) (lf 855787293360226326) (lf 3293461) (lf 3293461))) (node (node (lf 2214813719) (lf 1135032459483644004) (lf 2214813719) (lf 2214813719)) (node (lf 1035945575462789254) (lf 8043699252721969889338) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1049465172316979368) (lf 114361960783952) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457359) (lf 12751994912) (lf 3457359) (lf 3457359))) (node (node (lf 11879653543) (lf 119860458373196) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412361) (lf 9298185946023162839116) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192074417) (lf 81373390077966) (lf 132507192074417) (lf 132507192074417)) (node (lf 3408249) (lf 107764488110136) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 118759604551736) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 13691191372) (lf 15637749925) (lf 15637749925)) (node (lf 101553901283135817486237712) (lf 9371981929517390020684) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789224625) (lf 7674521152677973508110) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476885643) (lf 5234868231) (lf 11476885643) (lf 11476885643)) (node (lf 103916265447573) (lf 117653516173358) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 9298239996915272777818) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466033208) (lf 82473304375316) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5838921751) (lf 963882479503720524) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 981883682867068980) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958062240) (lf 1022431474689376278) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359007) (lf 104463671722006) (lf 3359007) (lf 3359007))) (node (node (lf 157232310468622) (lf 131950321795184) (lf 157232310468622) (lf 157232310468622)) (node (lf 7047028807) (lf 9298077849736501100602) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 124807723843652) (lf 1007725) (lf 1007725)) (node (lf 3342673) (lf 107762877497376) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 3539327) (lf 14899707964) (lf 1089541)) (node (lf 11142049619144025096206) (lf 131955757547606) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 712787) (lf 1080983764853276750) (lf 712787) (lf 712787)) (node (lf 2023669) (lf 7305631307199385174030) (lf 2023669) (lf 2023669))) (node (node (lf 79174434898054) (lf 138547391594542) (lf 79174434898054) (lf 79174434898054)) (node (lf 11437512781245968695334) (lf 119854821228590) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765696388745191374874) (lf 9298194966416557129828) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 14020088513050675216444) (lf 7231970434992514236436) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825410069) (lf 123154228576334) (lf 3825410069) (lf 3825410069)) (node (lf 17047216314) (lf 1135006070466347060) (lf 17047216314) (lf 17047216314)) (node (lf 130307766132901) (lf 1022425977802244128) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457327) (lf 855771900465643546) (lf 3457327) (lf 3457327))) (node (node (lf 12013838499) (lf 15301640238) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 14496325720) (lf 2056431) (lf 2056431)) (node (lf 3490139) (lf 7674674287159932289060) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1368199) (lf 1105998) (lf 118760409858116) (lf 1368199)) (node (lf 16107577488) (lf 139653010145376) (lf 16107577488) (lf 16107577488)) (node (lf 6241689621) (lf 138546787582030) (lf 6241689621) (lf 6241689621)) (node (lf 8121131061) (lf 999900281875922958) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456911) (lf 1035926879402246196) (lf 11879456911) (lf 11879456911)) (node (lf 135801968320663) (lf 139646433427502) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369947) (lf 1022431474018287628) (lf 8389369947) (lf 8389369947)) (node (lf 140203773386943) (lf 127553281785876) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 8265105215404137693238) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1022413883576811558) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277113) (lf 882790195534528538) (lf 3277113) (lf 3277113))) (node (node (lf 1026919682362613892) (lf 12080578612) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 100344827939109294114947140) (lf 1080966173204283450) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177957) (lf 82472767504396) (lf 16175177957) (lf 16175177957)) (node (lf 3359079) (lf 108862791794726) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646737) (lf 15436144742) (lf 127557308317776) (lf 1646737)) (node (lf 12282388643) (lf 1008905279020367918) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 9298194958719975735382) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800663) (lf 999907978457432078) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 1080963975053443126) (lf 10403094675) (lf 10403094675)) (node (lf 101717107974297) (lf 8412634130898297126964) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 1022401787740766228) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 999887088273063958) (lf 3293449) (lf 3293449))) (node (node (lf 12684845197) (lf 1080987064797626464) (lf 12684845197) (lf 12684845197)) (node (lf 47834058006599) (lf 9371954895824997842998) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 1022435875017654328) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 999895885037305888) (lf 3342661) (lf 3342661))) (node (node (lf 2751782949) (lf 117660227125306) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 8412697194487219961932) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 108861046964236) (lf 7449731119) (lf 7449731119)) (node (lf 3457393) (lf 14899609648) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 127555697705016) (lf 1597573)) (node (lf 1400875) (lf 14630469710) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 1135019264605880396) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919390896) (lf 6493947546356924235790) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9887797105876965343236) (lf 119855693643822) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702859460773) (lf 126450682937390) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901657) (lf 9372081016405773746266) (lf 8120901657) (lf 8120901657)) (node (lf 1040507) (lf 7969714097152671875092) (lf 1040507) (lf 1040507))) (node (node (lf 118209782145171) (lf 1026932874152804428) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124085) (lf 8855446060660679245876) (lf 4094124085) (lf 4094124085)) (node (lf 843875) (lf 1044959918186889238) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 999906879482658838) (lf 3178789) (lf 3178789))) (node (node (lf 270361) (lf 138547391594616) (lf 270361) (lf 270361)) (node (lf 7047094345) (lf 1026922976333381690) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 124807858061382) (lf 909387) (lf 909387)) (node (lf 3490133) (lf 114359947362336) (lf 3490133) (lf 3490133)))) (node (node (node (lf 565253) (lf 1105966) (lf 122059079794758) (lf 565253)) (node (lf 11142328842871013425166) (lf 123159932829786) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14430134467) (lf 1080987063388209230) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 999887087736193038) (lf 2007219) (lf 2007219))) (node (node (lf 1140973581) (lf 819754097153851444) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091763) (lf 123153356161070) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066955) (lf 1144039658134372452) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105000128748) (lf 103364025614356) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 5973155865) (lf 131950455947342) (lf 5973155865) (lf 5973155865)) (node (lf 4094042145) (lf 8412553067204515938358) (lf 4094042145) (lf 4094042145)) (node (lf 134705543946405) (lf 124809469231136) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162419) (lf 720660608948895770) (lf 3162419) (lf 3162419))) (node (node (lf 1351717) (lf 16912449582) (lf 1351717) (lf 1351717)) (node (lf 6107521091) (lf 9298140900131284402234) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 1859676) (lf 1859755) (lf 1859755)) (node (lf 3318163) (lf 846766896073637924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598033) (lf 14630469637) (lf 127556503011396) (lf 598033)) (node (lf 3691421747) (lf 138553766936676) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262308438036) (lf 8412697199984778100822) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 958565) (lf 999902480899211278) (lf 958565) (lf 958565))) (node (node (lf 14026940557) (lf 1135006071204577332) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 8264961099116549947444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 68725987057741) (lf 1022398488803180558) (lf 68725987057741) (lf 68725987057741)) (node (lf 1148555359906676926) (lf 7305604289999667413014) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14698111123) (lf 1144031961552699399) (lf 14698111123) (lf 14698111123)) (node (lf 6778560579) (lf 963870383869182006) (lf 6778560579) (lf 6778560579)) (node (lf 9076843046387410583718) (lf 124805710577702) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 972862188082102298) (lf 3473723) (lf 3473723))) (node (node (lf 88858040197222780681601030) (lf 112162400469046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 9372080998813587701818) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 720652912367501324) (lf 15906676941) (lf 15906676941)) (node (lf 3506535) (lf 828759094633889840) (lf 3506535) (lf 3506535)))) (node (node (node (lf 7379454317793767374980) (lf 1089656) (lf 127557845188696) (lf 7379454317793767374980)) (node (lf 1482805) (lf 1008906378532012078) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 9372081014206750490710) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 114358739402766) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 918836587491065914) (lf 12013723795) (lf 12013723795)) (node (lf 101717040758936) (lf 1008905279020580916) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332287299617) (lf 1022418280415428628) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 91269531746326) (lf 3244301) (lf 3244301))) (node (node (lf 12684796045) (lf 1135030260460388448) (lf 12684796045) (lf 12684796045)) (node (lf 98530627489893313900199942) (lf 1035927977907241014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404873) (lf 15235219512) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342663) (lf 101165807632416) (lf 3342663) (lf 3342663))) (node (node (lf 3288670245) (lf 126456320278586) (lf 3288670245) (lf 3288670245)) (node (lf 12322920481182758551566) (lf 9298140910026889052236) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974385) (lf 14899314700) (lf 1974385) (lf 1974385)) (node (lf 3359091) (lf 999902483717783608) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 882808887232200764) (lf 1597575)) (node (lf 3959775267) (lf 16107044942) (lf 3959775267) (lf 3959775267)) (node (lf 132506252353681) (lf 1026938369496236110) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 7305604285601620901902) (lf 958547) (lf 958547))) (node (node (lf 13758505101) (lf 125353251864622) (lf 13758505101) (lf 13758505101)) (node (lf 9002857885867424759972) (lf 139646433083438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687688) (lf 1035951067651424352) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089211) (lf 7674584206371291693076) (lf 2089211) (lf 2089211))) (node (node (lf 963870386017198214) (lf 112158239719429) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107381) (lf 8855464075059188760628) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 1022435873004388378) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 114359276273686) (lf 3309861) (lf 3309861))) (node (node (lf 15100813457) (lf 12080021550) (lf 15100813457) (lf 15100813457)) (node (lf 14564270279) (lf 1144016568389845050) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 1022435876628267088) (lf 614443) (lf 614443)) (node (lf 3473751) (lf 118757993938976) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1613957) (lf 12080701492) (lf 14497071192) (lf 1613957)) (node (lf 3288719377) (lf 14630715482) (lf 3288719377) (lf 3288719377)) (node (lf 981902380672499858) (lf 1080989262411497550) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859795) (lf 7674593210272011567118) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 98964972617780) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 125352379449390) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331868826) (lf 1135039055815180400) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1139548161054703804) (lf 107762072190996) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14563877015) (lf 139646433083399) (lf 14563877015) (lf 14563877015)) (node (lf 175925887369248) (lf 918834387595395126) (lf 175925887369248) (lf 175925887369248)) (node (lf 9003056068993060733092) (lf 1022418281489170468) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 96767358402586) (lf 3424565) (lf 3424565))) (node (node (lf 99517145063587) (lf 112162266251316) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698504387) (lf 8855446063959214129210) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023323630321834) (lf 6493893502061884063756) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473761) (lf 7674728330355460833316) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1384583) (lf 15033171973) (lf 13288308806) (lf 1384583)) (node (lf 3959840803) (lf 138553901154406) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419557713788950) (lf 9371927891819419615318) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980549813) (lf 936853185627815950) (lf 16980549813) (lf 16980549813))) (node (node (lf 7674638256168252850316) (lf 1144013270459334708) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 7527109350565335220276) (lf 3825655861) (lf 3825655861)) (node (lf 140202833862875) (lf 1022413881966198798) (lf 140202833862875) (lf 140202833862875)) (node (lf 3416479) (lf 84672461881366) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 119854821228549) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 8486484158687564480566) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 1022435874480783408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375425) (lf 1044919782925369370) (lf 3375425) (lf 3375425))) (node (node (lf 127005875314855) (lf 123157516910646) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886822541) (lf 112158239735884) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 96766418878476) (lf 8523751535) (lf 8523751535)) (node (lf 3359083) (lf 12752126000) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1812062219) (lf 17046741118) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286629) (lf 963872580610506798) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 9298167939321234718810) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 122055320895502) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1008908580038639674) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104750433446281242) (lf 8265105214304626065460) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1585320401054597152) (lf 1022431474555158548) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195157) (lf 828744800982728726) (lf 3195157) (lf 3195157))) (node (node (lf 103364831690892) (lf 1080989263820882020) (lf 103364831690892) (lf 103364831690892)) (node (lf 963880284776317062) (lf 9372080996614564446262) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1080992019110461640) (lf 124807186972732) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359055) (lf 972881983854805024) (lf 3359055) (lf 3359055))) (node (node (lf 7046832169) (lf 139650460008506) (lf 7046832169) (lf 7046832169)) (node (lf 53331750412365) (lf 8486529206778466173004) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 5903624714399380570126) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3539315) (lf 7674728341350577111096) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 972880879779774524) (lf 1335443)) (node (lf 26941189349415) (lf 119861129461846) (lf 26941189349415) (lf 26941189349415)) (node (lf 1080987069898653840) (lf 1135024762163740750) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974899) (lf 84671925010446) (lf 974899) (lf 974899))) (node (node (lf 5301739535) (lf 131950321729582) (lf 5301739535) (lf 5301739535)) (node (lf 9002857885867424645268) (lf 117655797940270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008925627905540248) (lf 9372026976508780085344) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 68727329366109) (lf 7674674278363839266836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214797335) (lf 1135019264605519877) (lf 2214797335) (lf 2214797335)) (node (lf 138551150198964) (lf 1035926878395613236) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280644) (lf 1022413883174158368) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326247) (lf 10067083286) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 639022) (lf 2885984291) (lf 2885984291)) (node (lf 15638012101) (lf 8855401027962940342330) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 15235416144) (lf 2056429) (lf 2056429)) (node (lf 3359067) (lf 14899478560) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 12482723847) (lf 15570813032) (lf 319495)) (node (lf 11216124826914795094032) (lf 126458870415456) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6241804309) (lf 1144040757645852750) (lf 6241804309) (lf 6241804309)) (node (lf 2007157) (lf 792711605917188110) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 981883683873701940) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 131949449314350) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321755) (lf 1022405085738827788) (lf 6510321755) (lf 6510321755)) (node (lf 210015244730486) (lf 118757188632596) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 12416458905) (lf 1008923973335646294) (lf 12416458905) (lf 12416458905)) (node (lf 13624713411) (lf 100063611830326) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 1022435873675477028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408183) (lf 103364428267546) (lf 3408183) (lf 3408183))) (node (node (lf 810740302977712260) (lf 123157382692916) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 51132727140421) (lf 8486529196882861523002) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 7231790286609372577804) (lf 7584194637) (lf 7584194637)) (node (lf 3391845) (lf 96768163708966) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384581) (lf 15301910628) (lf 118761215164496) (lf 1384581)) (node (lf 12550840499) (lf 139654083887216) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 8486529212276024311894) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 12751847438) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 963870384875814966) (lf 1812127763) (lf 1812127763)) (node (lf 8120639529) (lf 8855274923874838855732) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621479638) (lf 1044959917650018318) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178761) (lf 7231844335302459260950) (lf 3178761) (lf 3178761))) (node (node (lf 10805797005) (lf 1144034160575987719) (lf 10805797005) (lf 10805797005)) (node (lf 1026930679425286276) (lf 9371927874227233570870) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 16845766704) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 738678305993293856) (lf 3547567) (lf 3547567))) (node (node (lf 8486322021408760414342) (lf 138550679928886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062963875027697804) (lf 963882478497087564) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927759) (lf 101164465455116) (lf 7449927759) (lf 7449927759)) (node (lf 3285391) (lf 114361021104176) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624254603) (lf 102263507337262) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 981896874993221678) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1035947769116541018) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295481) (lf 127552879132686) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12147957909) (lf 1135009369739460666) (lf 12147957909) (lf 12147957909)) (node (lf 105015911276699) (lf 9371909858729212428340) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025113761) (lf 15234924564) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 846759199492243478) (lf 3162391) (lf 3162391))) (node (node (lf 2214813711) (lf 1080990363332509798) (lf 2214813711) (lf 2214813711)) (node (lf 1035945575395639430) (lf 8265060181606887161914) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110232232) (lf 15235530942) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490127) (lf 7674728328156437577760) (lf 3490127) (lf 3490127))) (node (node (lf 12416524455) (lf 123158993305676) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192783) (lf 9371972922318135263308) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 6493929531958414721038) (lf 132507191877809) (lf 132507191877809)) (node (lf 3424633) (lf 108863999754296) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p31616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x478e88b83c6a3c313848efc1931f3d47763f487c2a3b71a5c34d8326a3b3177429f46e38ff21b8c02851bba37601428dfc051237e06ca8ebc7c11002204a37fc8090dfd47561099124a38b04fc8e247f190221fc431246f790161bda8e9c051011a474637686e097cb13445f251cfa39e12fc2628bf4a39f31dc2658beea39b105c037474190021d028e5c6510fe720043f986248f3b1fe43ce46f590121bd2886c66b08aa443429f51c98f021bb640586eca38f05048e2c0d100dd470e1898832a383034c03751bf8e221b828dec051081246ee37187f90f051c4e3fc8712a373420c19951b7828601ba8dac121025e115a8d9d0870c96162435151b185f246a425651af885a0d141bb51ad85a60b2c0768135022546ae069819900d610828d4c7530ebe1ea28d3c6970ce217b436551a58d26456a859c4f50f3f42cc3cf42ad8cde0ab210bc2170365468e83b91a181a206628bcd1790d951e5640087948eff1eec3bf519f81aa01ba8cec75f0ea5206e1a9904a8f9b1fa43e6474990361d2435ec68f0d7a187c17a519b8f6613ca8ccd0b51019448e3499122a18f1a4c0a5908505ee165c86351978d26052c254519580da092a8c9c2392323090c7eb46dd8f3e064c36e87b109e9463e18d869b0d69463689e85b6a2cb20443d946d7901e1b5c3d991648eef20743bb51278a1e449a8c5c5ad0c6e12ea156c107055946261b6853ea30f031c0535185a0ee460e10482f0a3030e7c03751458d3641f4184907f04d609b48a246e58dca014283ec69b0b6a086410d907c8fb31f644088778a2ff10ac22b517d8a8a15f28bdc5cb0c1145e631a83028fb71f6c2cc51778bd61b2288dd11b0d6545d60838f20a2e719cc36451718d1a199c35f516d8d3645b425b516f8d36055425c84b70b6a45b631d830aa2d71b5c407516987f217e28aad1550f29459e40e879e8d831a3c3605165832613d28b1c5e30d8145862f586cea2bf028472e515d820e3c228adc6690d7d1ee6346881b103e1b7436b880d0f42456a36cc6d90f71456e25484a70b12185c351515981da046224dc48308ad125e24b806b093511f68888720848f082c1204243848e0194121447788fa18cc23b51578bca430a8aac8011041454e34786a30e52454634786650bba1af22a1c50f0a85453e2e286ad8c961ab28a6c20103f614ca8a5c5150a3207723ebc6dd0fae16628a4c599101a20743eb47a78db21e9a851c5c509921a3c8a486a3101a1b743cf881b214545261d685e30d1e185430b86bb083e12928a3c8110f4145161dc83b70049450e1da83b10049107e20f87a0a28302241a380f5004944fe2aa85408f971f2c410513d8a2e1464012513b8cce1aea89cc8150eeb1fa43ba51378ba21ad289ac5f7101e20443f15133a1021f82898c721103a1f82897c429098a1292896c5d70d751ca6888881a8db71b6c394512b8a821c943e5c8010f9544a6109822885d70bac2cc512786da150a886c7cd0fd21e5a361c6c3221a08a2892c5990f4a1fa43ed512384a60bd2890c59707dd447e109825305f5447609b8110a23718b425a5119884e11522d3c5a90b4e12d235dc68f0d75445e3cf881d0ee144560a182f0a2271e7c888c81d10191c9e3f48726a21f1a3c10982310d86443639387e91045442e05580a90032018c089510981ca04020edc04703b51b963ef86e4a20f09a431e80f10599441619e8378a20700dc03f83cf01310a7e01a81fb034a070a14ac2950c5e0a7a880c04703fa076a87fc2b905dd43f621684b6a1f703ac074863ca1f3097c18150f7822219ec08950f584ba0b32879c395083938ae095812f1c5543c622d84610c7943be07a84b1086d43b6019813b00dd43ae2a2839921b543a60d281c1037e196414c50e7834a0702872c2070af9438e18081a9043941ee83d837d21c30e4c1ca83d8a1b7011c86d50df808e07fc03750dd876616da86dc1df00460dea86cc46d08ce18f286bcfa10be63e3a86ac5150d2e19c431e50d382ba058414e50d182d205b414e471190161c42866c1fb2199433e09f8198a19b011c0d281de8ed320243b450cb881601ba864c0a1030d431e31184aaa18b1a542e686550d61430e34786690d8543061d1806ea17f42ec35590bd901a1b743a487ef05ea165431250bb8b0a162c31282f521731fcc400874ca16f018c24c50b5903a1d22859c81d0f61107e36b881e88331064033841ea1630fdc27a50af8d1e179410986c1213a0be2856c2d7066942ae3cf842906a61b743c48448a153120c27845318a2614c2853c67b0c79429634c83b30975428e34785e3075a1aec30e84a48d6f1a542e883b30d6e18b425d475d8db61d72850c14b05f5427e84087b08d531aa42c582f4a1331a3c84f474b8d1e426436e880d21221d2c36b881f213f1afc36086150b061a92848c2f70c32424284ec81f213720443a550998d1e1d2440d82f70c3e1afa84bc25105e942560c982dd0669424e1fb84f0a1230be42c586a4a11f1a3c3cf87a10dba1b5c406881f0d46160c35d508d8aa61a12175c8110fb10ba6175806905d1422e32085c50d49422632382dd0d0d421e3488429098e1292842c69102960be2841c7572103207440d507f897618ec184507d897610cc21a8024a0f70d0c1bf50798cea1b4283bc06300d2092a2bcc213135915de2bb806d0af1) (ReplayFast.packedGroup 6 0x496e32085c50992492c92cd1130d45495e06480a8a48f0eb49239086a4ab1df43d25253891612fc27852518db213c2854c4cd2151493e0c98e30a49b1744357524b88561324924c3ab0949491e3d2877d07dd491632a85cd0d5d48868858e74a3e3459c3d891d9832613ca8e2c203038d46ce105857aa36310a48d6c3ad09494626224878b0f4545e60768110a2b719142458682a25f0eac254512b89aa446e21684b4a2230d4c28f510f890e1a0a886c21305f5442e06380a8a1df0cf41bd46d38da61b52874c4850d051f1e1d587c6a17f1a6c91050bb805247c2850c69323611b0e34786c2a12f081417650918d1a42fa354c68d0d51029602180a4a0ff143c8864f299e5246b283dc68d2365207601a90e88b0f161c85d48118d1a4242405c50f22552026335918890031a6488d47ff8d2e45e23fcc5e5221d1fde024907a8feb1a6c83f47ef8d2642822eec50f0bb91fa634b91108fcf1a4c84b47df8a1e47623eec2092389085e01682168fb7011488547d38d1e456a3e3c691225d116e22d90ee85f31a4c17c451f8a1a147a07dc02b01f514fe287853e836b00b40da41b3805a06ca1aac02f06a902460148090811b00a4046408f8052023a049c0290125042601e8108814700ec05141d1807e07420e7c03f039d074e01f81d286e301041b8437380820dca1b7c04106dd1afe34786be8a83143c2a047bf90221efa397c81d0e5d1eee40e87c68f2320743c8473d903a1cf2383c81d0e0d001e3ef80068ecb1f7c3b247158fbe1c523c2c7df0fa51d7e3ef87848e071fe438146f98ff21be23a2c75f0e891cee3af873a8e1b1d7c38647998f761e623c7c7bb0f1d1c2e3dd870a8fab1fa43ed47c18fd21f9a3d7c8010ffd1cde40087368f1720043c547ad90021f023aac7550f591d9e3aa87668f0f1d543c3476f8eaa1dba373c7af0dcd1eae3d787d48e5b1ebc396471d8f5e1c7238bc7af0e2d1d8e40587aa8e67202c3b146e990121ba2369c8090da51c6e404871a8c4b1fdc31247318fea1892397c7ef0c4916663ee859884b71cc412d46e98e5e096a373c73304b5014637480508dc31b9c02846df8dc2014236ac6df00a1001e36a80068ea71d4c3af88270d7544fe2ea850f227d1e860a582f70c461a3c17c85970c3e164435d881f10221e8425651638d1e458a17ac69305e90bee34982fa85ef1a4c17b46a38d1a1a8a355c68d0d55422e346908a89531a4425444ad8d2212b2252c6910949129e34884a689571a4425545218a1a1482291c50d0a4514962868524868701241a1511d808a44728f6c69723d9461e0219186a3d714548f5520b8b96482a8d7c049235d458634b9160a2ef1a5c8bb51738d2e45ca87bc04521ed490e0fd81daa29b144c8a6510980664422882c049220945660229158a26f1a5489b513b8bc644ea87ec69921f943e634d90f8a1cf07ec87350e3810e438a875c20121d5077602381dc83bf011c0ef41e3808e078a1bdc04906f50dfe024837e86f301241bc437780920dda1bec04906f91b3634b86cc8d971a5c36546cf8d2e1b3a364c6970d911b4634b86d0a0f31a5c83c41e1808e07820e0c035038112e634c84b8896f1a6425b430b8d360c2a25ec699097912d634c84b489771a6425d46b38d2a1aca0d6c51903590d2628b83488157010c05545518a2a1542089c0450225045602281148233011408c4117808a045a054c0430151029e02180a6813300c404c410180660402088c045022114ce28985328a6f144c29b454f8a2a153a2a6c5150a99152e28a854a8a9314542a441bf806a06fa0e3c035038d070e01a81c2838b00d40e2435d806e0d721adc03706b50d8601b836086bf00dc1af4363806e0d8a181c69b06050c1634d8304860f1a6c18343098d360c2229ac5130a6914e628985388d6b1a5435a46b18d2a1ac2357c6950d5d48960219224a4471a349114f2f806a3cba8c5c6992315452e023914a8fb31f642cc524183263df2369c6d3000d48fe27e8498a47b0cc47d0523b82fe390a052c0a5010602142db523980a203ec37b86e0a46b127491a52379cfe05fc7ae52359fd248ce7f086811fa148c652e8239135d48be2d7821b043218f4916c42f08620092915cf751fe20cc47e95229868e0eec00c8436a44f05ec0ba807b013117762ee8540a44b0324912434386860de2912c085014d488e3488693175d48861d984bd060216da90fc04908ed48761d483f707dd486e1988f9ea433397c1118fc49e5f015c00a81c29e53011402382d29c4b389476f81831e513b967978ee5030638b290bd0810f79485628785e10cda485a8b2c2132429203e8b2880ea42f07342a052158bca1d263468748a427134447752118c921704352c68d0d49483e2a982330c1548367d88eaf04f63fc2905c031006e103c1f152098e82204a903c3ad210d481627e8198a40702841175083a1060cd2353c68d0d4d425e1099096a40307241198228a3ff17a43055111864247b23a4c6a522221d223bec7e90ef947f60c98334a3f720643ae83328f871f0c3f48738a3f3093c16b82a6a3ef16ac30751f5871a474285cd0b90c4944ae2f0866d039a44ac1174721903a1c828f9c1e71aa147468e88050a3e301448e88092a3df016c02f8240a3db17ac36551eb8bd2152a8f4d00f1f5614747fe51e7a16a1d5a8f2c4cb2151)) (q (ReplayFast.packedGroup 6 0x4ff632c85388e0b1dbc382472d8dc21cb411f53f7a7ee15fa9ccc06d27314fee0c98f96a7f301b49fbc06909314fd600181cea7e717bc12153f1828206629f7c39906f94fb62cd85a907bd4fae245848314514fa60358198a347050424f46d3a3be468c11c818d0da6267a8d1c5ef1fce064c7cf84e7234544d62de9134a3570e1c37146d38bde139c1ff8f9f2356419210ac5bd0c9a0c543524211871e17cc114822f0422085405a86d2a7cf195c35843d5879a0f542db42d183e200b401e81210dc90b26168863505914f9600b806ea787030c9e147038e0604229f1c0f30c790af606480a685670af4159863ca7c30b0431e46f18e2e1bc29efc52d06bd4f7604180a6a7b707449ecc71b0e1d028e03980a2a7af01e406180a6a7ab18e431882cea7a7186c31093d18d764f3e84e82f4a26b44d435153cd85320a7410281c0a797192c26686a6a79303448675181806e46029e3c52d06c54f1618789f4a78701e404c53c1899a131c63853bf885a11e29dec7af0d091e663cc8804a7770c4451553b9a1721f9a9dbc72f0ff54ed61299090a767475c28f53b18c3e0bd29d7c2b9056a47aa683c13b050e0bc266dcd291a0e060466d53ad82760a728edcd8d1a9a14f46d240c7818e476c05253ab856e045a2b5c6e10f5615aa9d4c06500c60bc29d3c2b7274b04d417753a394c24e8618889f2a73f19948a887cb0fbd4e76109822ca73701e4053539980d60bba877c39321dd4e5e3d78820a72b06740d953938b82288a9c8c311062a26d29c7c1930d82427c27a50a78d360994853538d884e1cba9c5c133022d4e2606280a88e0303ec37b8700a70f060c71153858b460c229c1c6410d4d4c9e2139326a7030994190936326c90c1e18283070c6a16ac365537f84ca0c84182537d890613ca99fc5c3267d4dee128830f05ed4de61d583c8a6ef08cc19c53758cba1afa9b9c1070cde4daa9b8c1c9045d4dbe0768112a6db18742c784a4a6d70b5c12782a8a6d3209440b86c10d7e160c30a86a2a6cf052c40853658cea0c8436553638b560c2a408c31110214d861099084a6bf099431e53598f521e9c8ce882526b11b0e2f286c2a6bb0e942c0535b82964d029acc6c10d7e164430f82faa6af0c4c3f353558bca1b029a9c64b0d4d4d4632f87f2a69f099c0ee534d84261fba9a5c58b0d554d2632c863ca68f0db41f953458b8a28129a1c5c114954d0621484a6a67f0d4c292533d86524ce299dcae907ee2bc299cc317263942b618a90aca66f0eb42f383f28db70b6c34345998db6166299ac6a326671ca435f5331a45e0c2297fc6cd0d9e18d497f532f8b9e4cb632c8530a657164c252532980f20092405c0a110154c9e0839325890a115a991c48508914c862e292748cdb19b43378c64a63f04c4088531d84be0c1298dc5530a952f561d683ab17a94c66129814b05f6165c8cb53178f5e1a1a98ac0a10bce08b2989c72f10194c46036806909414c3e05085e72439126e083866f084e126a986c64124bd4c2e083917ea6130eb405085e707dd4c1e12982f6a60b04dc08b530383fe0782980c6270c5e1b2c97fc5ab060546360ac81570602463297ec1410942019c0cc52fb8b2e12b297cc13f05dd415622990548847018c21152f784be0a6297acf19030239ca979c13302214a562139294a5e3162435152ef82aa4512976c15521494bae3d7874ca5d3109c22452e78d7e427c27952e584be18f2971c64b09064b86353880f09e509ce3c587af0fe6112c1398686a5bf0e3c0fc92dda376101a847c65d0c82423a96dc81f25b345ac35152d78b82192435152d5810602aa969c65d25934b243e352bb88524aea968c3b309694b16325866709064b1427952cf86820d6a966c6710bda1b22965c325206d4b263d388250d7d4b1e32987f2a577192c263908fa0f6423c252881f257545568aa8456a58b1ecc3d892c3a2d64204960c6a3257f160c35d52bda102129495dc58f0d754ae61b284548f1b0d4c2e1864f084e11243c6878923ba1e4428f8455256f154c1b28548a56b1e9c25352ad8142397a8a6c5490a9e166c8a692ad03b54ace39486a4a5631a8c957c80d21021b020d3c1a7037d1e3e3c78816a55b069429952ab867a0dda928d251102d4aa640b92a78db24762952c5c30906193c21384cb06a611241e387750f194a8e16e92a181423922398c7990e614a3e320866124f6121484383650f464a3c2a4529f8c8610ac2429188a53b17b433885510a9208042c0529b832e142a94cc17d1e154a5e10081da8ecf192c92f40518ece014294ac48508a94a4e404868325231eec3fd528f8f5e4a362a98682a5173e5c7c484531dd54a262e783590a6146261a99188a50f45ac3fe4e678142399a942c13502214a0e0a184a0a503190c2ab8684a4ff130c241919ba0f6466a3e7c31706111f2632084c3091641ec3fe86868eff0eb421587c90f9e451c3bf8799095a0fcc0c18458a4fb050c24e527b88561214843845524f31e543d147538ea61e827cac08101553d867b0853d1f2949de2ab91118b8644428c4c4c523121f1a93ad1130d5549ce0fc81eb0bb941ee8a3916b20f549c618d8322a4df042437f86d4a4db0ea41f9526b8102461a934c081014d499e2d086aea4cb130492452638f3e13ca930c51f0f8b11243c787c4a4bf133c92ec5c50d45) (ReplayFast.packedGroup 6 0x6740e754e1805e0e2437254df872e01baa6ec4ff0331536e13782e8a9b30e6c1e9835a8e63093c39854d785420c8a91fc3970282117c91f54d5877a0d6a8e8c07501764744a5f54d380320262a68c019014d50860a084a08e0b0424382837284d3007c0ed81dd04d25082a67c52d0af953360a182eea95b050ca5654cb873e0d7aa64c0c5014d531e0a194c5874a12723b5c39906ed1bde37b876aa69309749a454c3867a0e4c1ad54c1873a1262a5fc0bb0782023aa5ec075011d52ee1c1836ea973083403754b7a812044a162c2bf058a18f2a5ac39706ed52ce0728112a9630ae4157863ca95f19d436654ad841a0bc2a55c3a10a02127a8d5c041235552a6005801300dd529e004801100dd529603180670941528e1d0845f06ed5286106857c851b0404141828d0c7901f603e807f0b6d527e231949aa93b0e8409b846309314f7e1cf93dea8f707eca3d549b826e4dbaa4cc30f0fcd473e32086a497cb0d041b046f18de2473c2668be48de3131c8e743cd819e0f3403f80988123024437893948a57036c13d80fa853f14ac14f5497826e118c0895495833a00fc8df471d8e3a0742a49c06700ca0d7ca48c0230385523e23480f102254476076911ca91b007405350b780ce42da0dac1e7033a06d2a45c20d040a14ca955c5cb07c143061c992aa9ac303548604ced99da14f46794d3988a6343a69bcd391a6e358413e8ceea913420435f5487874212828f9c7c10f49356e28a8d5b06a63024601c5551805356e2af855706a630026a1cd5b23e6350aa42c27d2729520e05b80750119520609e84a09a7334e4678827719d534e613c827b1a714eb617493ad05dd356e0f981ed1a6935460ce91be998f02dc05f8cc6919b0a2c4664d479a8e356c0f48d509a8f07dc0f68d46a8ff33cc2298ce4a26701ac03682f0964716ec8994b1f963e2c642aa8b22a8fb0b6c56748cd8a2614644665405a80a32442af8c94a80b155c2ad8c92a7c342d439a4d258a3a34929d2c6310c6e145428b837908f549866da8da90d0235ba8bec3a50af9441e88384ef09da3682883cd9909d6365a877c5c306a64982875c5130a2e0d7a6d1c2a31a0135761cd835e9a1b207c4bdd09b05ed250e38d86d4919b08140e145479a6635bc1988d5c8a5f36446d184531a1911ce0fe81dc88cb054c0a780248583175c149c65d0d75045601e8e0d007e38ec0208e690582045415d8e4908e619642328e750a5e0e641c98e7f05263992297c659007e38ec0208e6908d639942a38e7f052714bc7198445052637f2239c0411cd211cc2328e7488e744246fe80411cd211147328393221237f416080411cd20cf4235852908e639fa2a3c20122f914be340851d12f511ae19e835e822b0104734811508de39f208ac0411cd211ac73a852f00d60e4c08a8e6501ca11146fe452f88d639d40208e69007e38ec8758e7f02320b0401080e51bfa11cc32c835f088a3992239c2c1007e38eca028e490d022334222827b1cca38cc297835e88d701047348137058d0b060208e690582119609b8465058f0e5c24e42c188e638c4099803f1c7601047348ce319c20b04163854728120442163c03f1c7601047348ce319c24bcc010801f01de077c235806d06f50b062398e31026600fc71d80411cd2338c67082c3058e0b0415d910708d6044a239c03f1c7601047348ce319c243bc235894308e60b0c72f4473808239a467090ef19c600fc71d854728120464235c46b08e618f2877c03f1c7643bc16081ab27c24e9472453e18662440472150ef83fa07fc86dce430662392237bc6f701f5250e73a803f1c7601047348ce319c243bc73290db219a43ac71985371cfe14744a1848512f5436e86d82c3058e0aec8838112a1b701ac034837b21b60d1416393e0a21304c4884547b834a06faa3cc26b04320c0a94bc551252e1522a3bc539040e14c2a0ec64328390f7606680d507b951d60629268a8e718142ff85b68dfb1eac37e5471876612e2a37c42b09594c5e3e982db262e2082a36c4c30916466a990c4ad0f4e209489d524ba49613249904613a5661aea308c6130b361842a35c5cb081e1822404c50f101151a60998112a8cf18ec258907d0615519635191132359518e3cf9252a8c31a8ca2fd2870d05517626d86d0a8b70e541be52938bb2143c2ad9292a8b304d408b47bb8f762032a2bc4b1228951562af8682a6bf1a6c9af545389aa43f2a28c2030481513e26a92d0a89b506c341544b8d064a4429f544981aa0902a23c6bb0b220bd2a22c7370f5e1fcc13f843d0d0d510e34294418f5e1f92a1fc265060550f61e383f50c1150ee2b685e90c1150e62f59172a86f1a042245435a72e1aeaa19d1dd0f4950c626b86c8a85f081c0e3542d873e0d8aa15c24f0e5d50a626191ad0f4e205c3565427a3ce0ccaa12c6970cea508e12e863ca84319e431e51338bae19742af91330d755056a0a8822a83f135423a47bf8f7e1f8a9ded3bd104150762af851ea8371efc3fe54198282505e0698198a82b1f042fb5413820643d2a08c64d06261a92a07c155085a4292899d1330be95036266864b0d45502ea0584bf099a28e2a05ca2f098e2912a04c0f101de18f21f1c3e30b420f6aa03c26b04320c22a02c13503fe0aec1765403805202ec36a45fb8c0217ec2db5401851604029ffc5c70af9))) (q (q (ReplayFast.packedGroup 6 0x157c2dd835307f250743df85f4abd303e40bc55e78b261fcaaf2c66b0fe5509e0e4931aa24b084c11c942705e9186e21485db04261a4c2df9005224a186c31095deabc717b4338854aabc3039c08055df8d261e8c3d487f3233a165417d54458c8a5112897c39d06b54016262912e8eff0db43bf88089d43135cab74e9d9d423a7480255dd875a12aa892c4c5075644921edc3e307260f6aac7d58f02b5576e32283532ae25766a0d941cabaf056c073817aaa8710a40a584c50756550c84255d58392152a992c6612649574e205835eaba30e7c1ad55cf8042056aae6c1810671572e2ed823906a656f2800d59317b1377680083c11bb943762e590dcab771314add55c9ab8e460a778c67723d538fe7b28e3f03023bc2ae3c06900c60902ae2c0cd01314496892912ea3f34c54ac98ff9a28e1c8a7b6c2090481393e1978e4e9e0303b4a764ea1a00a110c2238ff89c9f3c040c08e4e9c8f391c7b64e9d9d3a11047504ef9839247e2723ce471df1570e5ba9268ab2710a41d684aca2d317648b4558b839a564a5bac06500c60bba593d58b164e0b5c5ba558b85b6562aae0c4b7097218ec2da8308996732dc654cca90aae32c21ebc55f19650f3e1e783d70b6d56ee32783532b7644baadfc73d0ff556f62dd855f283a1efc2fb55bba8661492adcc59b2b6f16a41ec433f867e0d82adac20905dd56ce1ce835eab630d2c1ec5501aa020c22ad7c5db0bed56b60bd80cd244d56ae7268f7303023bfaad4c33f06b5569e19483048a6714cc29b8393067a173c1ad55a58cc212143435597ab2e297aad1c13d0201568602483750049567e036849cab3b0fd41f1559b826e044a802d0051d4611147fd559981aa092a1a3c347086d45b68b685b50971565e11c89b0ab2b0c6c86255938cbe17542ad854125221a12ac8d58d0ff9150e2ef836d0efe150aac7c01d086d563634884290fe1562e16e8ad2ab130bbc14d52938c8a4a4aac3c7cd0a8508a615382292b0b1c9c3a152018bd2183490091eaab0704d408955818aa60b54342557f84725052abece4927563832041cf950156020c184557ba756045c0988298aaf31924abb94412ae155de2af93f6aaeb19a484090b50d761644891518d8766172c8c655738b82192429055718abe550295fc65d0c821d643ab916b21024afc35253f78bb64fdaab7d56908ca12dc25c84352adb0ee4012556b83b206b2ab4c433076e12d2aa0c6632a81559e01a805f006601741778294aacb4eb414b556380460d14aa250cb8822432aaacd5590d495586a0a865d06564ef22ccc3ad0b324c529dec55f277a0b02aafd407038155761068580a82b175c2dd82c10abe5052aadd3650b5650faaacd199224548562ab9214aaaf0c44352880d216a19a489185910c2555560a586c10d7e16442c7861d21411ca63949354aa0b19442af9504a89f10b4a27555384ca0c22aa8c4d710031ad42d08800a887510c2fb51cd882a4732aa7d41123324d5aa82c2d90cc61a12998c69b2661463634d918ca5b716f496d52b38b7a4aca9f2c03727c902460f38090851b04ec14653178cba4c5a8cdc4bf233549ee330927aa5c71334971522f8d3648ba974c64b25d14fde2de950484d3452c13453d3874a4fda2c6c58d27a54c9e3379326a313193c8c4481d83f62072aa2c5ed2a89470602291c08a57049c29553498a264d22a42c1e7290941ee263907aa503197c940554d873a1272a98c0cd2a61533e10394ce8387081c0e153e7863a4f9aa55c141295552ce09894b2a93b13eca4e539583ce4e52a0ec5bb2839500609d94009013177c404543b8b8e50ea051c0af0145552e10181c0a75704d49d552738cca49ca9a2c5bd26894d0e2de93428bbb19942ee47df8cca1f7a88fc693223d116e1a0845a8fd319d43f4411580760452235c39308d555261ce90eaaa8f0e541a15243834a490a882c3932209439e01a90e6aa8b19c494b553f861e08e4a9f4e478302391a8fdc315047247ec10a543f864250fa96dd2db2185545e1319516a5674acc86155438ea21e9c255554185b61a12a9fd427293154f68ce88190d4d4a262b99288aa77160c2c593d0aa7319e42a855378142179c35d88230e4e1df4118859707e554d61d284a0a36f08248db553386ba007404c55318406092aa97c203037d54b61058580aa571fc439f82a6aa530ad48805527871a030436a5525874212729f0c30f27c1533e1cf94ceaa4700f409186e2a65b06fc99681c0aa4301b40338240aa3f032493453c7873e4f1aa8ec20920ee0bba0e1c52d03854f96207841727ca0d6aa8dd29d0aed53a606794e89ac3082c6b055198112021c2db551784c20092a8ac0230381544e064841aaa23172c2db53e184a252649f0827eaa1f055c012550d8b8a0eac26483c6a38304cc8e0550b8ce647b2972c69b25c954260a8814d22794ba626892e8aa0f0ea41e35505847217daa81c39506f154062d186b0a9ff209c36054fd897212ec21684e29c7b028471e43db87b60f7c2e7846aa9f720548ee8524a9f3523c9b784baa9ef10b426d84b4a52719ac2429292a9eb172c105860723020f62a79c5e90a9153c6840913aa0ff0db42ab907ea9df11bc08954ed826a0adc08854eb8b8e14caa74c3d301314f8e07a93e2a9cf0f0ca71c07329c5539603480650331538e057808e839f) (ReplayFast.packedGroup 6 0x2cee5a9920716755646ac88ba6acef05541909338a8271ebc3ca848528265692b30c7af0f161914225868705c203eaa09c2d52826115a7fccff92629583e322960f101a431c4f5560f8d4617144ff4f079cb63c1c0c08f78ab23481c5c651f98296564cac891f90f520cbc38690c8ab230eb40a590a0a1eb040c87a555d87360d8aa31c239134943d616a90f4a4c712fc9319672a6ff12fc93193409df3576c4ff4ad195a229042458ef9146a59b44f851859496155c5294ef989160c6c9bf814723e228d2568c5d127ce3164568848b0ba24f9cb0796610ffa19144ed8a351496198c127850d2b192b462458645160a2b4436d87fd228e59cc5784c59ac1e19146398b0f19262d8c34884290a1a198c1278c91285612143fd8c592a824a043398553192a17b42a581c92a55376e9f1951902b53246b3b86da96c30ffca319672965f580457745998ba24f9c2cc8a3d0c8a157c16e8b2f10061a2c2e893e7134a157c11c85db2b7a11046ed91332aba46147f14b2f8b761f04ad789a48b331a4456d8b0d063650fc28685bb14ce083c11c85db0b322bba555d4412b5d08a62e893e70c8a1a442148b2f15560c6c358862704512aae3228adb17662cb4a82824f0a1a198cac842298452275caa088030ff61f04b3c967b285508a6a3e85530abe156c33e8b6115562c34648824f0472176c2f6854b039254ac2ca8228965f51f4597831b0d62189c77c4b2f95b62ecc5968b2f0a1a59dea1587fa9df351f477c868b10061fec3e096792cf650ac5b0967714dd50ae331942aacf714342c295af155559e65338b0d2cef16ecad74ef98aa6157c2ad8b61161a324433186db0bda1fec2a5873d1df14ede34982530cc64edc36d5675863a4312b39c4bf236159c612e80ff05ce0a62b37c5ed0a9159b625f91d90f66451c9ad55af847256bab35c39d06c559a63ad91fc8fdb1f8c3f087ed21361c843ae95ec8c3726940a5861aacc708e4b3147c58996122c32295eb0abe1f148ee861d10061a0aa9fc2dd2a7d599e0a59004accb1914402c66305b620128f8c4bf23e24d02b31c5db0bf14a9e01b80350a71201634392a71009598632286870cc6276ab2fc67308e9576e4eb95db14791f1632283530f8a57aa597c68b0d0e157c3318b2eacbb201c3ae91fcacb747643cfc79f0f8d51f616e947cab972edc5d995cb14f11b6e33186daacb359645db518988524622b2ccb2d2bb62ecab2bd13325055956b2a84cb098a2e9ab2acb7f097e2df2b29c43521495946b1096190d4d4c962139324ac9f103cb26c5cb2c970ecc1ef564990261ebcad256478d06110428f5645821e10c407b5437a2220d4ca1b53518a1e4d42b21c4851f9e58a42244007800e1bea9dac3112769590633d922eac7f192c26386a7101a459c8d88a1cabbb131c32595dd01421ea43d3870d102e061c351832f0b1647e2b1ec13523055816b0286a6ac770b6caa083330aa608cc3065639a2264b5a5f8c4d1098e2fc2ae9c3df2ba60f82b1bd5170c7958d6325868d084e5792b19c5950c420bd2254c4c7095158c612f87ceac5f0e3c371562d8c5a12eab15c3532a0d58a62a9834b0a61589e093844aac4b0ea43ea5623830639dab10c3112c4257d42c591ceac430c4432582db0cc6094c89195f50e9a473c3d7858708721a1ab0ec4c72c3a1a9a2bcc5e70fa90be60a3857905f1587ea298bdeac3b431c406561b8d0610eca0e5619862257d2863d0b522ce0c448635617808e01242a855ed8472176cafc95ed273957beaf7880cac2b0bcc19155f590321d7440690b510261d0416d866304a64c1cafa8334ac271a9440690b522ce431e26390c6a76b198c9da5611862a4cbc40986a6ac1f0b7416d8ad0ac1b0b74ad2560b898e4d02aeec4292bb94cbe331932eac0f131c32593718b8a581a997c24f28892efe11c85db06722b760bf84a50b2e08b23ccd1c908091d960d282ce8e5f06940ee45418baa156c32f85408dcf0c5c977467fa64e1e64ad2456582aa51c2115c15528a5062e0a3818a800b0b8416f82dd0c96131c21485bd0d46204c3c58733077a20348b388150f821c9c346957727ee08e42ed822b0aa615942ad86810cfe17e4255844908960d2c06d8005177e4cbc56e451186623de2115c5db0852131c2cb8593075e0eb4115425b8dd21c3a108c0db01f5001633885530bda152c0e485db04b600ec05a82110dc2144400286e70e5d1cce015802f089d096e2f6867126e2152a115c2dd0c9616f435188130f1620543e08727101a1a34abb93f704721594340867f0bf21124225872f06aa0374399876504b61e040d18405016a08aab04c5cf0a6947ee16e91faac0f1a8cb02c80d2c07459c3e356018296564aaf2c50f2bc957fe0a590052bfb46a49bd55fb87f2541a2f8c3530c9e14341d584c50b7e47743ba87d5222217c41e355f984260be2944c659251157de2228f90abeb05f415455438426550aaf9c2e701fe04340a2481d903a0a52af8c42d0c7957be8b390b5218d4de626293789f9f19147e755ed82fe0cdaaecc6790a9d569632295a4a647109c991473b8c8a1cea39cc6450e7209fc22184472bb21a2a39cc6450e711cee39b87af04fe110c34547398e721cec8ee8807283a110434555eb86a65072874c5d127cd3f3e33090e89bb7090c7e74dd99bb60efc6ec47bf8bb2)) (q (ReplayFast.packedGroup 6 0x24f66b4800514ce25c432e84971b4e24f449f8c5b0dce4aec6264971800a125c4b9897118ba121437384df20d9369e24284e320d935a60028a67092e0c9c81b8485144135960c18e74993b0ecca7e4a8b8bca2a2a639c55f283a11043414a67800a299c2168a47214a2cbc533842d000a291c85290e902aa31c64f58595137d2cbe0aa8147148a27ac580c3110e95299e57b8599176a30bc4f5865d0b2a2c0453385e50d76207c8a38b2e985f001452345958cba1a3c2ca46258e9a30ba2c6c58d0c4a1fcc8ce8c2f9042511a2cac2dd04a20c3c5df94450b1b16542c64bbf90424dd25dbc74d26f52ed68748af6971b052c5b1d3592c012a2e2f18a8a96a754f43f34af7800a2914523843f145d1cee39d8a4495bb059c1ef4a9b8482025c1f1485b974e2eec21f8bbc8d6f18b423f446783fa09020acc005064e056221fc65d257508a61888a4482b3502c81d40059536119c0ac885b045210fc24b947d05d200143228b53084e12146b48d6515ba0c6c0aa86b695bb2b6c6488b2c9537119c0ac885b0452125c54d8acf8d2651f41748645084e121433095a51aca1ff49db87f104a22b3a21fc49728fa0ba46b88d6d200e121457b8b4716c6316a0acc467045200141d9843f15ba53dc92285d10d6a0c34926862d0976051c0ac849716a61214a3182431fc1056624b86450d262a6c21384850cc257746d3874d0f5e1fcc7e782510abe2c320abc15902ae44f25a9cb9b127a24fc4b34a9b95ee54fc54d4adda9ee2b745a9815527012d4e56d8bbb23f629e256ecadd062216f48e788151026203440c87270f5e42d43ae8c712bda299a568c7fd2b49259e18d92ee90b72c440024467800a119c4b3822916222b445a98155062e4294a38956710b6515a5a9c49717362cb424282db020e56448034ad1a34e2b4459dc15526712c461d994f695a32e6c5c69293176925a62ad82392269259e21f800508ce259c1d9967729ee2e6c53c8b8d092e121411c80a124423f824b3c96712d21b9c5db496d8ce6136c36647ed80ce4652398cf971cea060478d4467800a0ecca7b90e9045210fc24b946304863f947f084850886316c54d93bb1d3616f43f68fd3050e48ccad74229887e2902002c43f0e620014233896d177e10a4348947d05d219145688d6d04522c445588b652b16198c127942b2a5632643fd81c90bda5504338931a84534914114496da8fa0ba46b6896d28fa0ba46b68b3b0d1a51f45a98b0116c7198c1278215062a5114409496d8d1a51f45878b63062a4cbc409896c8b3317448c74467887e1cc40028467177e2b442cc8bbb15620c848c94599887e49142cc4bbf98ee1744b194ad1887e32749228ad088cf119c2de8645145e131c351880d22ce59e48fd967a88cf31cc5db84c7064240ea002d0e9148a119c0028a2f167719142de84c70d4620643ae880d22ce20543938429167659ec16d8bbf26812ab62639259240d119e398843f18e62edc263825f062e2ab46178083014239ea002d0e90e624d5c5d38bbb087e2edc53c85db047219d415086970c8a16f426380050d4644d440985530abe156c3d78bb3176a56949a492cd2cde119c5cd5357862e556a398c7312c212b765888c9d2a7e2ac24b6c6450d4e473c26385bd18e51cc68749413148910fe56e85eb0e620ecc21f85cb0d2e25b492686b5248a18ac316831b26ad25b64b6896f1776055483e918b21b92b76aea87310bd655ec24b843f0c8a2884213848515ba0ba4a3e900695bb17acabd8a2105e60ecc2e586970cea2b7492686b5248a18ac3169357a1ba4294043821d02ce008c1ef83e1186710341af4add8cc21a4c5888ab118660b741289357042652642f380a10e461ff43a682310d1257940e4855323d63262398d61d2cfe10fc2e596332baa1cc4357862715b91cc62148691092e19145888bbb18b60b743f484850cc20ba45b28d650e624c2ab3fd61d2a1610fc2e589eb0fd2291493886b4ac6731dc8c78ba6ac3b5754b08ca2f029658443d4919d26f626fab08d60114215776afc937b14cd575621f85cb27ce2912ac8d3ab1e3555ee26d9172887f10fc1d994f7092e17ac34b8a21090a36a486e92d51cea284405089a4a41f19d4365443f8d1a191421f8497241e55ec174947d1ada401c2428c4d15ee2d1c2639610aaf710fc90785eb09ba1b2436786270c6a0c8c18b957b13ae45d4510520f8cea2b7626e9176887f172c56e843f2baa1cec907443f95ba19cc2f5843e95bb542c33985cb0bd6504caea920f061a564456e92d70646559c517825f061a216c5088a3d134a1964aee814726612b762f594130b965754ac88645102a204c40688190e4e1ebc8b3875d16760b6caa085530c1608cc19c967b145e10a425390870b1e2b72ac8d36513d5483e2f586450d4e204c40688190f5e459c3ae959116760b6caa0920f066556469b29590abab1a74a0554138c8a0c44b0e8a2ea7c3109c3309412a6af426c349830f04a24d46b1987f098e30b749ab95a51535308e5108aa3ac1a26fa39dc315137d10fe188868d0c8a59fc40691cf0d4e162c2c184c716022a8c611825105ba1f9c9f080a10e9e1d3421f87270e764d4411885532baa31c2b3fd0b5218e2c049ab8aa2acfb0c44322967d0d4e131cb108b52acfb2034b0c90c716a559ee5519207151559e6580920715dd) (q (ReplayFast.packedGroup 6 0xa063e182808cf317a433c8b66a293121421386450f161ebc8a4844ca327179410993d0a29358a47e75125885a429a77cc55f0b761974322882310423be48ee87af04e31484138868499471794651509182be0f7a77cc55f0a1a19743478645104620848ee87af2c361fca6d3c14b0d264d34aef8d558e9a579c2564c958ada182a649c5e707521f5a3a8c14b098e42143a8919d0f4e20646494579875a15e2649c6ab0b1212a2638c5c70a6131761ab834898b355a4ab684b4985f155c2ee4c23a28e45ac97884a8974f2d9c3d14b7f90262d9e3308485084e1e543d78455256e3f3a5a9c31316a52cb61b6927a95cb05d40bd807b02b509160fe8244948b29145724b0f89a2497257bc3251fe92bbe41087d2959f58843534a8b8752179c8a44a45961e0fe45774a3f8ce6136c8bb4a218ce618f230dc32312d9001e2e486ae800b186c0038005063a0c6c638461b8c36291a002c61b000e0c34002864513fe29142e28a470cba2a2c309461b9442186c0aa800706360c5c51f80050c8a27fc5228c2309a24a1c92e4a6f806e00cc74e4a3f8452186a510c007061a191451f8a6f13d628844df84270cc2094458987fd184529be51f8497000e001418e89ff148a2884268848520d528fe30d89a5885a136c25a85a92af508a626d90fc800f08a4003861b0d6618b431789a4845308a4003861b147e1cec12f8155060a0ca430d8007147e055439d96310b6a2ac411480050c8a29ba558c42d09b612f251fc229000e186c51f8b6705d251f47f84a3f845200143228a3f14df27fc52289d71442134492e82db2c9128fe003861b02aa08a421684db097a16d4b1882e928fa3fba114c229000e099430d89a50c5a1aca4d2c155061221662da84ba8453001432289ff148a2694268925d101a42041148a4710af197455142298c8a00144ff8a4509a2497440987af000e186c1908675045228849f08c2284530c844b6400793d608a42ca8007127a26fa1a6c03500660a72114c0070452291c1a689eb000a0c3c4df8657218a1ac477c85c914810d36002885716fe2cb416d834d218a59621a6c34d29b63fc242bc857134a275c52082db04a6449242bc5eb000a27fc30d834d2af609bc24b8acf144108a60038a47000a27fc11489eb061e26944df8657218a1ac451e85c906a629042ed94632b7908a64f5861b0452125c5108485204108a64d28675085a136c8bb8243148254fca3189bf1aaa08a21a6c5eb15ed08a632b9424800f001c61789eb04520d3452282130c8a134492e880d216a448c4eb434d8c8a2ac453784d12c3249720a4c67328b9001e61786450292001c52284d124ba203485a89eb137e52644d2414984520c9c809400784522e9c51f89eb04de1914522885910ae28844d2925d084e12143308813101a42443c590b504b2095c22495f92cc20d340a48006947f19d462c8ba70452186c34c842d09b64d2462e8a3f13d5317612192cd1fa615dca3190291926155c64a4a3f8cea186c34c842d2692136c522864524ba2054409880d23ba1e2c3d790b518ba28f488892810aa628fc9d78fee98bb47743228a3d134a50dc109862305e931661149012974f13445224b0d820611e230dc61b145e19749648c2e90b71ae499e461b90b6186c18d8c2f000a1bc43228a2f26e2291242dca47161a216c617861b2ab64314a3e82e9000a576c62c85eb0b9231747fe835314792c3642d893d8cae1aca42dca4710b624f458680050de2402c5ba90cf1f3a0cbc7b68fe4961b0b6c4eb485baab6186e5868ba70c36216c0028b7f1ad31974651c6bb18ef207c8a387c697670b0490b95ea961b186c5178c2f098a10a42534af7a18a172462e86b12032195c1a98b0c894f052c9ac84a68c37291c4f5861b17662bda62dc14b1e752ece002831d061a28bc62d89fe8c372bdc0028645218a186cb2a8ba716fe2eccae58bbb8b860d4c1d585eb0b921f1c3d291dd0eea2eec8884c5da85a0d8c1cd86088c372fd430d4c5b829640148d495dc985f00144ff4bf58b921ad25ddc55328792e6e3d387c6965f44cc1b1461b800a19144ff8a2f0c36290257bcaf7061a00143788645165e2eec5d3960516fd2cbe186800517362cba5dad46314812e6e00286f12c1e28ba597cbf518ee550c5584af7845224f253ccec320d611148254229845227aa49ec0050de2409242dc5e514f1001600285991ad1056620f9592800b001439d8af702b224f400282e928fa216c7f88ff505fa42942168a2082b324f400282e928fa216c3228159165e30ba42dc451090a125c803400590b60c5c49e885b176a00145b3c25f02aa569a5a3c5e30d751636347858c90b724f4002885b08a2121424b92ca90b743a45b3893d0c8a216c597cb47165e2e6a5a3c65d165e2d1c62d8bbd84a60c445b2d53b2aad2cbe2168b2f2149216e00290e916ce197449e8645064a216c6c08a2f16ca094cac6881f0d7d2d96b3e8b6496cf00145b38bbc95a3109c5684b67800a24f45b3864521d2328c1889650989b52243fd4ad195a22c4e349909b26a12a8e2f286ba94cf203484082c092e719e48f5497182c23e5a49eca67127a25cc617493da1d200145338d69127a25c44b9ca210cba1afc41087af154525c624b8c5d19462c4c24282dd062a40dc80390212752433c15b82fd127f3e5c78d817d1ea5) (ReplayFast.packedGroup 6 0x4dc431385a92861554626b859b0b4254f6a18953b8c6612d28b9c59b22e5535e26c9172a8bb55ec2d4912aa883131c2688beaa86f189c8bb541b8742106a95bc429098e4adc35585850b121fcc3d19086a76f19c4b3753b5881e0f7c1f193ed0762532ca35538d881e571c3085319881e183a983c40f28ba140c0ca9554a573103ca2e85032a86471a953c4d725a149de19186cca35331542628be08fb301ac3ec4533a48614ca88fc5eb28d53ade33892b92cdd355618e893c8f871e2c3d787c286870d0ca7b443d887a4b5a2e6c5cd254d2b3e1a98ace97c7110475b4b1380c6106a57bc5572172506c8ad443d8aae10f2567c3f72a0d270e2d086b08fdf16ec2af945528821cf23ecc06308391cf62ec83ff0be91ce61d487d88c4b3ddc0c08e58887b4a1c8ad42a9a5ae1eec90a4287a522456a129c28704a6198c31282a9000a579498c831105b61cf2143c43d050e0a8439c85eb2c2a052239cc2a9000a4c64188911f15ed0aa639c82a904a6198c16d89c3050e10f433f86250c8a57d43f78be318a91fbe3228ace8e730a1c21e87ef1626135c39c4b1386222bde3128a388e73458417994d68cff1364a1c4625887a19143129319000a2f8c3129319000a0aa4129866305b6270c143843d0b921abc313917709b2287a312c2870b920c3435a443d85b60bcc150843d000a0c94aed443d8c8a10f4b28867f0c4a10f43228739162519fe312843d055219141539651191d189614382db05e60a842e486af0cae0ba457b443d854e0c446aa8a64850f0b6c322866304a60a8421e82870c4a001424595e5223e4c643fd83110cfe46a426d8497200e2dd486793faa3531a4c17986d3259a32c430d850f271a31a233fc3111471189614386450c4a19fc5f1c4d71627198c1298be321362c4c98384252a7545a610982f48cff189415482db050e10f432296510cfe321a312c2a105e6094c21e82870622189426b92cd05b6198c30d95710e7b1fec39e953c8c4b0c44143843d05b618943f7867fa2d2136433f8c54a2d319149668c812b162aa2312c311087a19143318c870c4a310a568c5bf22d125ee0c984f6850f10f4153828714c91ce632282a705e60a8426a832518de36042138485276d189621491a8887b10f40029319061a0c3c89b90c50d66195c4dc89c5136e1efc4e0443d887a0b6c322825305422b44312873909ae499c4bd8be28e7310f439c4be385b61d643fe83350db60634aab4625861a55443124ad1854e0b6c322866304a635544e19277248a2b4484d8b13260e10940a39453214a318c6358c210f7e2f8a568c2db0c8a1d643c987fd066a1b6c0c684810a0e13545689436a4ef0a9c21e8a3a9aab0c3418786b30cae272a21ec2db054210f4154c42905b6191433182530d262c4c39f875905520cd40be95df1aaa0bda21ec30d08790a1e16d864504a60a841889621276a49dc80590250ffa0a1c174557185b61914ad2954118d2156c633531985b64696b2e95e4a23f57943fe909b228e12fc98c4ad1aae231aa4e1c64515a11ce615082db0c4a0c349228253063a0ba48058a35146226f42af87388c4b1acc32b82e91fe20c3c4de443da26e1acc32b82e920163fc4262830f136d0a9e8d288210e82094c33182db054e072431287af087a19142ca95410aa64314af386270cae270488f855723d6270aaf3c625087a1aca88fc9c52ae22702312d11f06221892aeec5531de1447e88f87ef8cc619143f7511fa23e20843a0866304a60b6ca9ed53d0551447e51c95dd103e426c0029453028e447aaeec6b905e60a8419295dcabcb122c32286daabbb139c15082db2bb7064c7fa8f7d2bab2dd486755cb87ea1832adbc3ff0bf1569e2eb85f4ab47132c50452c38ffa4b0c3fd5591858220843d78b2309d25152ac3c5c52c4955b628685c32ad955d62d483e0aadb1a4c2f282130fa9555e2408506a8ab190ca2a4ae388062b8aaaac49d2a87172c20783a5073a56dca35511fa23e26baa9ec1071455549e0838c5496cb1e8484e95548c4b198c3208b64887b0c34aba82530cc60b6c312874105521d5c19a817d260e46744139374850f191436d8439087a549c1438ec292f7051c4bd553b828e12daa95c48b0009549e32282db0db610e48055267896e12e43169266a9131794a444b6584a62d92a82d4db0286141aa6dc5072a4a1422a5dcaef145552262f18a94a8fb17dc2fa95270d05518e07395a28a9b17a42a6545d881e1422a23cf9522bd0fae1b283eaa87b02541da83de86af173c8a18357004950de9938c62a82757aca0d9504a7c319dc23c435786ae0f623e1c6450f854f460509336a75f03e414a5371a5e21aba9acc4270fe54d5e3318485261531ce3228c72a657004c9954c958bd232528d4d1a92c014d46322835324414d3631685a109752bbe993879515dd4ace2eb92b2a69704648ac9652a69317a45b3532b80aa0402989c50d26264b5a98dc4a108f54bc631684b4a5b3189c8f652cb872a106a960c76929752cb61d68b2ca56f204c40687f322ce4caa949d409023149eeac38796a4ef426c8b5934b05e9497696c87fc992b171c64a52598bae4b6a919c147214948862af944d283942e632292768fdf094c3498429029646a425685970b2642e43f7521790264b028d4c2530296577a8cac5150aee36d23e1c4272c85))))) (q (q (q (ReplayFast.packedGroup 6 0x106689c95fa87d730246528a63051219641f584cd08322fb41a98403209655748314419899a4b5c40b86d9102a1dd48ee84e70b8210643b88bd707fe419485484db17bd1dc61a9840322222b3c82285530aaa11ac9db8c3a87d7302414485c114c631fc5f984d106a630c4afd85d907f20ea43b987710f5a1ddc88885530aaa0fac64b4c7f994a298c63f84d116922fb263fca631812329414485c11f9a30a45f685d907f20ea41a995070ee61dc43d687772222154c2aa8c7f07d70fac9db4fcd9692298a604cca5051217045318c09190a13447e688150eea31045678b4919353f3626892d70511329614489690f8e281a60bc4d12222475c3554a8d885212fca324969898e58e2144c659051229323fcc669257514fe18895f92332473a1d7d56b06221d648fe4289875e203484082890cba196435d85e315462a321d7c62d0a7e0ebcb2486590ff242940a389ed0512592432c89a7062242ba3fccb0f140114fe144865d2c9219643fc43af8cb259241448b0f0cba25a2144c2890a7e4b341d780050a7e592432c84d7182e32462638a30982f14fc1d7800509ae196451883af000a14fc26c82890bda592432c863f0852324460b939328c9324631f8627251e2d9c2c488130d4531ee18886a6875f1964b2483af13da122c266863f173930d62de940c9847205c36c848b175313348ec4b9d83260c4497043af8916592432c83af0326466c51843af83260eba5b5c4db0e450ebe2459649099a196427987b322d62c3c1d74b559ff2481a408c7a50efa4cda144cb552c920a2432e94611546207c8b58b0f2136196431692bb13da28c44088a0096ab5924144865d28c22a8c40f916b161e19644b4c3af0ff34aec51847bb898e308a2a0c0a103921fe2144c2890a7f196452843af8c5a25a20e5c5e10cbe143c26384290d1a16f42ad85410f761a8c89a8c91007e072c24788151026087c3e687c10af21f543c587af0a7e17d41d78733258251f24b4d2ed14011c8e317862d062e055418485b509790a26b2486590c7e0a2400284cd09161c8c4b48b6b14962e745d487e92cca2d525cec5eb2c9255ec24b8005099a122c8354b6b891613342de87bb0da6503463c84db102e317c36c819326f925a62459649099a0c4495493ca8e47122cb2a964885135924a3086590c7e0a243918b6b098e25a461a867f0fd241ec3bc8b9d04260c443a84b9d973a2e3c627c36d27a130d62638429186e4d0ca324c258472156c1218fe896d719645a48a30967b17aca1847238c7e30d43918b4918f11c8e21484c7240e1ea43d39465233a205c2de9367194a1fa44f74289ac92518432c862f05122da461a8253014227bc5a4831718f2020c2638e7a8513189cb2494610cb218fc14486c922ee49dc2d485770e46131c4b489db039a0b6c80693031f9925a62f089688e47196431f862d0e462dac59e8b550ab6028425e8b2d9f2a39fa391c2db2b1625e44bb86e718f50a26a3085e12c92196431f862f09b2135c5968253039a0b6c3918ba9184a313c18b82890142041c041957c8e4710a4263907b0e461e4c9938c17014251942c58230969318b431385a789ae169ca184289a6020a247fa4b2d96d22d5459e8b2d1691204640890a4acb3133496195e4acab064c8cd565388c6125aa30c659134d1eee32f85bd0ab651822a0c5bd0a821eec3515651a7123e5aaaad5c723411edeaaa87b6a1eb18fc31387950f5e115c87a86869023051c40856498cae19645275625904620848ee87af2c49590e2dd855f2c8553c6a7887fa952f17642ed8a96ac8717dcade87e508821ebca2a53f7902a1f049fb56338856052c2564cad8ab61554656562989ae4c1a952c3f707524a92b12c65d18e54b9e0c992e6a8671f1ca19933eac4359cc8b387b12c3b12fc8ec50b1832642c2841c2dd21064dd2b0dc0d10495586600c8112810302040ad54b9874652e2b0ace7d03023c82b08c2dd0c8e1a12b07c487211147961fb91e4abeb08cc30754458d8250ae83d881ea82706a4167532f8bae1b0292ec353209d35461d98ab0992319142de84c724ba3f3a5d8c77d07e52b860f38d5091af033412547f58a7a3ffa39ac7350fea094c18d89f691a728b4a278a3a8e6b1fd4186864505420ba416d82530e6a1a346b688d311ae2b845d2932f10264f2c84586a7000a2e24263944f1761235e16d8d6d0d1a0c3432289cb265e204c9e586a7148e28b4263822b1475234e3468645090a109c64889ca8e6b1fd418682a105d2094c5e78b2b11a6235c127830d0c8a0b6c6b88d6d2856324439a827f0886402a46bc429084e323c1158c6e91a7093c16d8663000a35c46b694452cd11fd63fa82a105d20b6c7f888d3062a2992469c7f51656235c469825315c20a8417482db25de2c2c263900a8feb0a8417482db04a657d43fa8ae111a6235c4b3960f16151fd6afa82a105d2431416d82532c221ad42d185c90fea2f2ca098bc2ac2328ecb07c4c5201557d689b8a0aabdb051cb1855e7aae6475c96b55df8f821d3a98cc5cb263155ae188956aabb70eac3ea556ba13645ac891858b0d4946562899194a1bb1a6486e533f8c9e4cfa587c64b161d444632791109387099cab547f586360554184862f13861fd2139c64704e552560169494aae301942c055578b96182aaaac77d261d554626b95510d5e) (ReplayFast.packedGroup 6 0x1a1c16a88250e16451c411877d0e4e139c35c862f0bca084c361967301424c3c11881c907e2152c5b88c81180a0b3c1d9818a87e30b5427386b90cae18bc31385a907e22dc464082cf0317040c0c594fc87e30b54116865d0c5e189c2f4854f13b60d9416792e707e2040c27681888d870a24116872910421ebc32e915b0aae122ca2a881f22d61d1c32b86c3187a17a462146c3845a0a2439488210f5e19748ad8557103e45ac3a38657187a189c32b822d0e522084144881f22d61d1c32e87af091651548ad85530aae245c1098b670a9615240e486c30d72307c1ba8c4304661844193903d294640da48bc65d13de2f242f4854b0a9207241b28a7b2a6e2e52394d37504590b8e23290a4845b3024171822d051217044d6872928191d1e2e0940c88fb16ac10e86090046532a171c28918120b8c23e881f22d6129e26392d688fb0be411643fd898e421c3d3936885f3458c4c442e3946e08b417182f918120a245c99163103e45ac9d0921085f3302411683fd05f22c3c4068aaf21024d5217ccc0909a20a2460492d7101a420417c872287fb2afc48c891d0dcd08b61168a6285c708b41448c090b8218fc18882e307fa584c64644018d821afc2c893b087fb3024188828924220ff44069081098e2e821fecc0905120c44908880d216a42042e0863f06220ff42c886c087fb1d2417a85e30c46129c61442f989aa45c48b18c1c85c73024188822d05124844406908105c62b1c8b18a9285c7302414483112422203485a822d0b821a34286863f0c5a084c8b295f9028e42946088c93189108b61448c09193611f411683112422203455790b508fa326c116828918122a3463a83110b821a34286862d042657e40a390a517e6324c618422d98120a2423e8311242220543ba8a8d0b82133417c822d17da2b3c614422d98120a2423e8a8d05f2255c4ad822d0bd609bc31f85cb18520c4490888190eba064c19a833703ea08cc26688170db2203485a881523ba13d45ce83f507fa1004246860d0dbe1b942a987110e8e55cc171821722450be623e8c0906220a24908880d216a08b4137863f15060be4188921110321d740c98335066e07d411984cd102e1b6440a877523ba17ac2e08d5115621684553891712362f5c27a8b9d07ea0ff4200848d0c1a1b7c37285530e221d1cab982172ab20b8a553c3a70b4217041a98c17078e154cae54a8388fa302418882892422064c40b86d9099a4df440a8775101a17043168a83028e42945ef8acf18392a0e85a95f9153d11f650c8c9b14862a341448c090b82133496b8815102e1dd436c8acf15062eb45c2862d03264df423e4a83851230242e084cd25ae20543ba8acf102e1b644068707151a2a0c55384cd03264df40508187028e28dc6a88a28954f18b43138bed03264df405084f317be062424084db16192a0e541822d0b96302414484cd25ae205c36c8a8d0bd6064c9be8aa70c5a18ac54f84db217e0522546ca191812326c14485c10c7e2a345214579842615e264dca190512302464d84c725ae20348b39206994345649d58117296601a4aaf8294993708b431385eb286228da64bd207098e49d2642c40f0a1531fe03393e8988315f430847d5884e1f524c3c82326a9113e2148353098a113a380c0d9023a1c023eac48308911af634785e307521f543a788230d79106693d845887d742048b1422d8cae0fac20c8ca1130e08b41448c4707fe16ec8b188230f82598c5624c3b8aee41d25dcc48318d90fae1f584190512261c2dd862d18765034587921117e642940aa8311177130ee1168987178f175c95743eb8832261c14485bb07d6195c6458c75281a20348408bc688330fac20c8a36978f0fac1168ba1a6aa2a9a20cc22d130e0a246048c3b083248444069081051219649aa8c7e88330a245e38419187618b4620815506222e8220cc5bb09a20d4c20c8b0e98ff2a7ca2784d522562a0c19f84d106a641225d0cba1289e2e12620d0a52c3d30ee5e385d7051216ec31f86672276184c40f916b161e30ec48c891d0dce0c445c24c3b8c5a0a2431f85bb0bae199c30992ed27412f1e4c4881f22d60a2432b8c47126624c490886e706222e4a4c4d3551525261e6208987101a420461d498787d632144c489870cae32dc14492110dce0c445e34c3ba2c608b25b1c5bb097e0d4c1d587c70806478a36bc66725750fae11682890cae18fc36b83eb02962d8c62346d7845a0a2432b863f0dae0fac5e646d78d1e14341f58cb7188e16ec2ec9163075a208c40f87d5228e083caf6959287d71704556907b1882207c997422d94320a2460485c10c7e1b5c1168aad190908b611686d7178e2afc1f546d7845a0a2460485c107d6298c31f862d0dae31fc9538bb9187611f623e8ba098ff17045568bac957f18b497646d794c60fac60486d70472028431783170106090c72146d78512170431f862d192e170426686d688fb136c968422d851230242e0868d07d6298c286862d18fe08b464d92a7190a2afc90383ad0bce4752116cc09051217647e680a104260c4411c921108fa08b27e6cc7f051230242e083eb14c618fc3168c97955a325a652c5551011325e55792a7154d31fe1448c090b82133452d86d787fe1b5ca064c3b87fe503440790a88eff19ac3bf4c098cae29821f5c65707d629823b8c0d50839)) (q (ReplayFast.packedGroup 6 0x107c5a340e18cba246a000c0e101c61ca440f9147236200040c5c6571435038e0c580e30e51062e39481a30002195c0c58aa8834720742f780010ea608b432e82890cae189c5d78255170e076435f4191890a109c83f418b90420004116818b000a197414486570c4e28e40c885530aae295c9a48a2b06ea286a0c8c8210f5e208c8ee91111f9e2824a278a2a81c7195c144822d0316001400080e30ea655fc0c840e390421ebc41191dd15822aa42af95eb1f9e2a14a278aa081c30004144822d030a195c52e8001045a197407089570d7503862a780e1054200043a9818b045a1974144865704de18fc31686271046208440f91dd0f9a451c42c81a301c60ef42629111155232042a9934923520dd461540e38002153c31688590cae28e4214863f04de0a24116818b0ea6000407082a11042208c8ee87cd103e451c0d1854f0e4e001432e86570c4e038c2a9825b095a051cb188a0914ae26bc10785a3081e1794900425b8cae0eb450d40e3903e1434ac68429228e20843d7882323ba1a0c34296470882162429184ad03e206840d980e304b5068e3d7865d0d1e14342ab8c2f21721a0cb238439088216243f9852303464e5438787190dd21d5407184ad09a5153e32b80010ea627d212ac0010ea6195c116818b000a19741448627289e2e545d185e3168e1214213907f10424d245e241d99046477485c91110aa6245a070c289045a061400087530cba195c31380e1098a06440ec8b310fa62bbc5ca88231746477485c9111178a154c1ba8a7a83b3195c116875300020a240c280e1098a0644000822d0cba0a2432b862d0c4e21645ae87d315de208c62a91dd21724444640855318560dd455441919792262c4c686e7190d0386144822d030a000432b8a5d01c200043a9865703222e1c59c87d3103e451c42d8147200106460708429045a000432e86b90cae064412a8b41168e0eb440f914703b10956144822d0c7e195c0c580050002103c3e9882310421ebcaa085570aa61c9c2e5862704aa165c2c783ad152a480461e425583221f4c40f914708521ae40ecc4ad028e4cf20c8c22d00021d4c32b863f16621f4c41087af2a8200043a986570fa6207c8a388210e82208c3be822d0cba0a2431385530aae2f142f491eb0a9207245ca836505b60aac2f19593075a060c1f94185ac4a0b02070c001045a062c0028657147228244ef944f297500063a9822d0316001432e86b90d1e0a24286826f0c7e18b42e092bb000203842a784d10d7e208c41088272c4a47743d7875d2c8e154c2b08563030a4c5c16d848f090a10e422087f30a4a095401681b30e220764490898910b228cc42985e90dbe555c0c893769313216451a492193fa2076316885883b3196431389e913de0c9445385e9124615245bd846b09aa40aa0c2c9cd0c5a21644ea40e18b8219740ec40018ea618b400080e1030a08b414485c10cba18fc0ecc55722a2208c41091dd0f5e591c99a418590b227ba070c001045a197495d82890b8218fc99a86bf104620848ee87af2c8e155c51940018c7e0a24116865d0b824cd42688921257627f431f8289045a19742e093350d7e208c8ee88210f5e591c2a9881f22d64844186962512420a8495d818b000a18bc31380010d0e0b5451a85e90b96103c90591eb16ce152450f943d03b2207407e95a0800308b4144863f0cba170499a86bf1046477441087af2c8e158c2b088250e161d4c347850d04de123c21c84410fe6149401681a103661c3c38886e90002038407186df032206121bac5e91de215240e48374924318b442c822d051217043a9818b000a197435c863f064e262499a86bf09a2208453a8921289e29da4c4c6b9064e08b414485c10ea6062c002865d0c7e2a8c99a882109a224844918b7b16f21354a2394529247513c4f348a79706513c5cf485982aa2164b184753845a19741448923114e248c11682a705e6062c00286b90512195c3138bbf0f5e1d4c1928b6516ba256c5a884851f9e0fc42ab89db26922dc24adc4d520791d4e35c82f3064e1d4a4a1c62d0c4e507a3a9c22d0cba255c5df8921045a18b432b8289031600144918753215e26ba3a9c65d0ea61aec411814714724294a2984bb17c2250c55049578cae52224a1c3a72ad9248e188863f0cae0a24116892303160014313865d26ea208c41091dd0f5e250c2a9855714ae17a48f58549039226bc1b295371435250e8888fcf141228aca278a39171a286a491d56114b924861168485084e43d248dc311114f4ccc90846c384664c622a7c22d0cba0a2431f85c12669062e116865d0916062c97343f18cba0b049cb9454831708b40c584e70512195c26584cd062e0fc437884cd097e122c32e81930d7e564441088250f5e1b648ad84f70aa6155c1fa8c81190e17a48bd43f18c5e18b497681551246248483e830886eb0d94a9b418b845a062c3e988210f5e5792171c31113dd074e4a181d283171ca440f916b228e20843d7822d0cba0a2432b862709161d1c8ad94550aa6155c48b818b06ea0b8c25f935a86eb2af42f48ac085c708b414487af0cba456c2ab85530916195c316862707e2585c5b3854b0a924b9c2658a7303b2229c5508a8515520dd417143f18cae2af20c5c6270cae08b439488210512207c8b587470cba1ebc245945522b6154c2ab89170c7e) (ReplayFast.packedGroup 6 0x1b644bd4291851e000432b8a65094613e4000822d051218fc2e0851f23ba200c7e788d2851f06442da85ab0b9613e4000822d0512195c31f828f191e25842e082910a3e1eb48ee8813100650347e7800518ae103ca3583df2632025ca7a8495032a3212148c0010cae0a3c64781910b6a172c27c822d051218fc1a5829113862622148c34b191e0c341489211102e1b643aa85b50b96270e20783d8851f06442da85cb09f2000411682890cae18fc14789c3081e262cad885c12766129a4e1c30d08520014a95831713861704a14966d172d270eb368bce851f0a3c144863f1326262a4cad52b2c41264e2e08aac851f06442da85cb09f2000411682890cae18fc62585c11312129c207881523ba56c428f419180020a24317828f0322264c4ca8c2d094e20348b3960b028e052c1848b96932b0a244c985c10c7e00040c88aad1475264e31f8657051208b400084f9051e064452b85cb0cb2312c4ca87a50f461ebc4c98481138632140af93b49387195c0008191189626543d287a30f5e264c647863f051208b427c828f14ae19643178309179e052c7ac8481081e172c22193b50a1605a47454995991e5804ac995ed179d264e39391dd0cae000431f8289045a13e43158629051e064452b8c4b1326265420785cb0c5e189c7e786830d1631bc32f866305aa32d45bb85e90b6e183c53f8521035e0a544e1914301ce043c1848327059929fe119858b262a2b2252bc0052a5626246259621191d0646147862b09f2000411682890cae18fc31690dd0ba617a40c880052a5626246258cb51592197c05086830ff61c1c0c99233030d2626a9580050b8250342668815102647743c587af2ae6456c34581af0c3a0b549d7844a832313e4000822d0512195c31f862d289e12ac1a581910b82147c3d691dd1026200c9088fcf25da0c445d24191989632d40c88c6e8957172c2078a76851f195c000828f14c90e9ea95961c851f18fc144800109f2172c2e0830d242220548ee851f0696295c2078a770522139c2f7920b051e0f62148c4c714750a3e14485c109f218fc1869211102a477428f834b07c64f5c40987af05220ef411683a70cc60a3a1d3c5c10a3e0d44ab9802d0d061a14247844506ea3aec6fc803b016a46f2147c5a9045a13e4144830d2422204c3d78fcf101a459c2e08291051e000431786270c3a197c53f961713120e9c5a18c21185a270c2559143028e59124c4c6270b52585c31f862f236226245af89c32286059cb224a7f987e46c46414a7787660f6252bc22d05120c34908952b000a133495449698b960f6221cc4392221255e1888b8889f308b4144855f000225a44c584f9181a255c6224969851208b42ab800112d230fc4c58289045a155c00084f912d2255c60349698cb2189c2f485530a9211ac27c87d30512262c1a984d1209513e6144898b0b8208b42ab85530002295c53f896914ee320c2f4946b000a133427c940c94ef25a4144898b045a155c0008aaf0bd229da557c22d0aa629fc4b4898b098e0a2425384f9902e1b642e5946b0c120014a9583f509f125a6144822d0abe00044c58a571912311426391b1045a0a242af800114ae32244b4898a954f1d1c94395e494ff29fc1168193000929fe144822d1316157c0008a7f14ae3224253880d22ce2a369038c4494ff29fc2a986590c4e172c2f491eb081e152430681fd08d62a6a541c0cd048129fe52b898b051208b42ab8001190629de2639639236230fa52bc22d0512155c0008a590c5a42940a38001045a0a242af86270aa6295c2a485e91586262c2e0862d25da14fc5e54a57845a0a242af800114ae297a53ac6612529295e32c846b0766172c1ec898b07ea103c14485c1045a0014a9584cd24a250324c5c657000229924abc6590512170426892d7102a1dd4b1583bd06a6255a4c4caad18ad255e825846b06c20d8c82b801d00ce0f9c0538e7a8fa70004505878f85121f4c2e086270bda1e3c1168957000a2624a1885ed16fa1f7c1888bdb16fe473a4c4c7d30f1e0a2426384a7101a459c8d890c716f1255e3e98921899a08b42458289122f4aa43a347d38f1e08b432b8627170e1f4c002952b150a064cb368bef122e136c24b8bd91f2e246e05093891ce9245e5428bd90142207640294a525fa02a471748059f264e2473947d38bda1f7c5f0943117de2f645d396008f1f000411686570c4e1f4c60985ed103a245c5f7878f0fbe2f849b28b3917b24d5c93c91b08f1f195c11687d30002304c40e89172a5600145f7863f100a064c3c7937e900b0c844028b38922f000432b87d3182617b4116863f0c4e245ca95957b26ca2f8459c93270f221fec36d4917a862304a40ec62d10b2000432b87d3182617b432c862f0c4e1bc418b91a7150a0c843ef8b3917c23284083891717b11f4e00086590cae18bc31686270fa6216c2f6881d0de20c5c8d38321098e29fc59a87df17b632840838bd1122f020c0508e0c90b721645f847d38002282c2f68289045a189c3e992d7102e1b643aa87df89b21b223e9c9fb045a17b4144862716fe4b5a3c7c14726711d560028753aa564762394c85916f11c662ab87de8e1f1214374c353161e1e3c974454f8aae512a291d5eb0873475c58743758ac6096e0f8957284ab41942808f9e83b32e541538b408347459c95e40e3ace6))) (q (q (ReplayFast.packedGroup 6 0x44d440a8813047247743e0878b0f5e221c247843a8ac3216c00081cb064208b406d80050512195c31389370ac21b4c62a8c67124317b4a1846d3800208b4144865709b219fc9668cb10abe1b4a2b0c50d1242136433f92cd19622af44f785bb0ac124de60f8c3d0bda1f7a42dc00103960c8411680db000a0a2432c86570a76197c2ab885b126e307c54a867f0bc215dc62182392c8641ca49bc92109b219fc3e7492188522e8c5508917842647e242dc22d01b6001414485570a7600040e583210cae18b431385790da631549538b3d17c21efc63446d38002189c14486590cae18b433f87df0aee16a43698811254e321c5548baf0b7608e4ad7821322624c52408cbef150a02845968ab08da7000433f822d0512195c1de83530f7e413c4a18c868af3000414486590cae18b460f8c2b0cfe4a9c4a1857724ba2f622b0c6930af1072e3138001045a036c00291ed0512196436691a709b2135c2bb81cb18a2155c81f41cb85121584000822d01b6001431386cd09b2469c8f6863f13262a1c60d81cb18311586000822d01b6001431386cd09b2064632b8a2a81b708b432b84e70916036c0c88561092e24845508193183e3ddc05093890da51ce626689168ac31ce44908001045a122c1448657102225b46158c810ac2321a408c73912420004116848b09ce0a2432b862b0c5217ac0a48aa9185632040c980a10cbe1b4c57b92d501562fbc04295108e732484000822d0916139c32b85ed02922aa461580a103261b4c05480c5294a3dda369ce5925fa388a2b0c65f0fdd0d461a885610a3d0646144822d0322308c3a345f78bd645ea0c8c0010642036c2fb822d0916139c00086590cae064440884971542064c050965110b50646116848b09ce000414486570c4e488c5548baf0426179c05081930e722fbc36986c70322321c2e5885b11a7495c885860e90b739d497e8e308323122c0c846d3a2ee1b4c6434811aaf6136c2f585ed102106462af819090231b4c3afcca90f9d17de00080db0cae189c60f8c2b09b645dc3698c4281b7000411682890cae09bc31f85f70ebe17042538aad01b6204a3afc32109161d7cb368b948ebf122cb1045f7845a122cb10885b045a0a24137863f1022036e25f848b08521e2c224835108961ebc8c485c1094e51b483d880d024a1ecc3f1916724a64d0425280bf01b6163c07d86fb0ebe101c2af85f706621a2a408c22d0916195c40891f090b712fc14486570f46204cb3993410e8e20460a3814b26722e52402c55710111f3e9668c3a8af3052c1d685790e9e1e943e747eb8472176ca21470983261c223ebc451090e125c73988050fb63e5478c817d1ea11ce628685c30e724872384c14b075a4324384914721361f3e25686232219153e330836d0bbe153a3dec2db0eab0284083957c8e7b030439645d58cc2443a27cc0a1102246c20c8c5bb0e7a0ffc3aa87ea8003195c0008a6505120644253800114760a2427c84390322484496b80010c5a175442d89568bab18b414481912422000418892ed13ed0dd611c96428323064427c8001045a204c40688170f5e459c36c8fcf0baa0dd43de8c9f2a562ea21bac7cf126e0a242e088150f8213e42ea8375045a204c3d784c70e7a00147e788d286eb08b440a87c109f20a242e089370e7a00142fb85f501824774ab981ef06ea18742ea863f0a3e0d4401688130f5e3f3c40691670f161a34000850d04de123c4a786e10e2e257c3eb83ad11a70004469495f83de067e0cf81b2929f253ca2791b112bd24de11683750c3a175427c88130f5e3f3c3c588150f824774000828904de18fc4b0848f126e10ee2e085f70bea0304ab981ef0a3e0d4401684390dc61e0c202848b0875123e24796270d152586000822d098e13340028c210002513c616443b8b8217dc2fa80c12ae607bc28f8351005a10e4a7086e30dc21bec3c18717080a13340d9844b000603ea1bac5d50512170427c863f102a477428f83512ae600b411688130f5e1f0440684390d1a000413796470d061a148ad848f08760dd498981a11312258489a85f50182262c341848f2a563f3c52b89c3289e253a52bc683091e459c4e1920712bd270e2fa80c1005a46fa4c5c405126e46ea4c4c22d10261ebc31f84f90d0654ac2ea8fcf101a459c0c887bc92c3064427c863f045a204c3d786832a5617547e7880d22ce1ef43e7c001152d1ef60008c6b289e2a3464445d58512170427c863f102a477428f83512ae6204c3d787c10f9a10e40c88001045a09bc60687d3180e197c2ea913f0d0617dc2fa81e7091e0304a4a419189f20a243de8439032110f632f84cd08790646000819114151ef60c884f900020a2432b862f182644443de916712c2262464790052cce051c3e78bce931318b442c81910cae000411684f90512304c88891dd10063f3c637863f051e00144c489438cb211acb35894293130a2400086570322304c1a9897b864e40b24b0c657000208b431f828909f20644609828f000a44448ee88031f9e31bc2da89612256323a4b0c1910cae000414484f918260a4688896030f790a3e88891dd1006122c265915b0c3a43ba0c8c0010cae2994116828f05220d2c255952b000a0a240c885b50b961704266940d102e1b641ec83f509e10a4627c822d051218fc1488005131617049d9940c8eab) (ReplayFast.packedGroup 6 0x121433080010512195c31385ed0f1e4d443748c43167a0014265878c831708b4000862d254e001406d848505121ce40c5419d845a036c242866100020a2432b863f0c4e2cf424793510dd20672247c62d0e51072e5078191845a036c24284270cc20004144863f0c5a189c0e5848f000a153c37484f90f2a1ebc22a868328aa0d942a993b70af2064488f8c7c8af32cf49538c0089f30a2411680db0396123c00280010c5a189c2d384f90c7e0a2411680db090a153c51944f98c7e0a2411680db0396170440986a5061a000431791a709f20c84041845113aa1ef44d144f9839618fc14485c110261a9427bc31113d1123e2428738839708b406d8657091e072c00284f709f115867558447202913de11680050326036c1168451092e12147cb800101b608b40028451092e17ac31f8289090a153c32b862709ee1ed45b3891b157913de06d863f051208b4242854f0c5a479427b82a907ea172c1d99091214913e622884dd155202843eb41cb8002123c2f5863f051208b406d84850a9e195c3138b3d19024d24392877b03962cf42f587e9175e2aa410985e701424c54118823303924c642a88bef06ca49b2247c63f051208b406d84850a9e198400086570c5a189c247800509f2157c3df85bb28aa0aa440192a70f8256bc55444f9890a321c490819c891f0a2411680db090a198432b87ef14b90dd62f387270efa08bc99b81c906ca54e2154c6570fa63012143c5df20fd072e32b80db084e08b4330848508a20a2431f862718562aa45ae9527264e179c16d879b0f2241fc3a287fb19020aaca138688833b32c42a78c42832300043c78be881b70a2411681cb000a123c116819d04a60bcc0e5952b000a064406d80010cae189c19181930551067606d819d0cae00040c881cb166208b4a95800503260a1c1ba872316b90dd632b80db045a072c002952b033a064c9318b4085531b34143cb4109b6498c5ae419d851208b40ce81cb000a0a1ca95819101b6000432b837509f21b0c15485232c422eba291c5eb06460522143c6630aae0a1c90a44f9831608b40e5952b000a06440ce80010cae18fc2918b6b0cc628e425f91b109f21e8c1b287af251a4eda291c0a10326207493184db19010dd61168663039654ac0ce82890b76157c55594548553195c5ca41cb8002064426c80db0c4e49dc1ba81cb05124b5c4069167102a1f04000819109b219fc0ce80db045a18b4abb92cd13b60aa461c920710b231f20e5c3750002064426c867f033a036c11682890cb2195c31f92cd0396276c6588ca92a824a4490a41cb8cae08b406d80010322136496685610cb219fc2bb86270d9216a40ce82890c7e18b42af85230af21efc40892a716ba0b6c0e545238abe16ecad781cb0fc60b6c8a391b116810dd60c8800101b608b414486590cae189c1ba84d90cfe1b2496685d30a46158491896428ac3197c3318b708a474b343af4375898e00040c884d90cfe067406d822d0512189c36492cd28ba174c29183750322000433f819d045a0a24abc8a3486eb0dd44ed45238cbe198c5ab4191845a158431380010a46064414485db167a216a2edca1f03220a2431f89931419158606d89d28a47036c11685610a46221c5a645618e8e148e144822d0322148c0ce85db0abe036c000863f0c5a55e411c8b33226a131c266856116891d1e0c882890c7e18b442c8c1b1326314a171ce491df606047b741cb8b76157c3f5419d81b6000411682890cae18fc31381cb033a2a845358aa7000a2cf41718a86833b000431391770bd608b4144867f2af60014a9589430e8e24dc406866322ce067453649438cae2a54b108aa8926f19fca9580050e8e10f42668813102e1ebc36c915b09e2154c1fa906b0c22117c88593b720ae39ec1f38a8e85c7264c54c41cb85c6036c0e58a9c910f094c5cf41cb845a072c00282890cae29c45538ac08397000411682890cae18b426c8ac115224b3455c85570872072c54092a71549216e55380048da71b4c5a846c396e6094c5e442e385c608b4144855f0bde036c00086590cae2a8436184d90f9d1b4e1298ba28d870014a958a730cc61fbc54a4561a54e0012171c0010ac22d2417189a28ac308b41448005091f54ac39c42e38512129c406916710261ebc116855f0c7e550406d819da40e29a206dc22d051218fc06d80050ac20b8c0ce848f1326268a247cb490001072e144863f132506762b082e3051218fc4c9819d045a158406d800505c60a2400081cb06421964313848f09b219fc3ef92cd0b3616a42bb86c318fa02842ab84391cfe2fac92b943d01551b0e33f85c11562051c29f88a713de155c21c448f833a08b42b080db000a0b8c00081cb06420a245a485e70d1a14345cc8c5304260c442f580a1242220543939587273a1b0c5ed419d85c6179c116856105121704150826f0c7e157cad782390fca1f8489a95bd2c861eb43d787210882197c290868b03e2480c0ce93db272910ee01f8ae085c708b406d800503960004190856105c618fc5438b8b04260c443a88b4918290b8e000863f0c5a189c26c867f0fbe16a41718a911722084c1888751096a309a171c62700021f7c2e984d9259a08b414485c104de18fc316855f0a4610ec24795af04721f8c89a916b2c86484432f82e2891f2a249538a7c8877157c21484c7094e)) (q (ReplayFast.packedGroup 6 0x270e6d28d391b251566137910889a7134c2ac481d841a43b22acc5591b1120462d285130b3a14542bb89c30c1d156667093d71039134e6c485a50b5a18e4289859d0a2a146428b862b09a644142ac90eb06c2532caa4806d07361e0440895d328d62cd40b681c1053a44cc9308d37163d20465948d888f0336741f38d928ec713f49f845598a2a441469383e714f9134e6c4851309a615642358d268ab336244a78d890a26145ca658b35166616b431b85130a2a2c346c98cf310221e041de815f0976284c50a802b071e02d401d85550ab24b7408e81291a0a36346c884fd0ec52cce289846b1b15134e6c484d314fa253c5998b3582d22042599c94f19ee55246cb84431b312cc609981988c0f144c28a860694fb253c69446078c0e46ca269c4d31a5a134c53e8d88965b36842298d0a94fb0fd453e8810965331fc8754a7d8c72144c28c862b02da05a46bb8cfb279a144c28c81c516523502269c3f51b12134c699881102be05a46738a7d21d52ca613e89b894fb0e742218d16902316b4289859d0a2e2042269c6370b5a051c25d8a0f097e134a3c0c5130a2e0d823b1c46309b9134e289851714fa051c1c180b50b5e18e42ce862b080a1e043b18b29061a0c2435884d306222792269c4d302962e52594c0b500ee10143c086ed011e060c0a383f50b5e18e4aa48b290612348c6bc8cc31a0635cc6ba8327019604cc0cc844309b252cc6784b298b5a144c2ce8517102205b4695844302de33a2586c51308d5237e15188de95ef366c1f38d9095c304cc9b74acf97de052c5c34ac98c6218dc022804908f52b1e50484cd13fd2aa62d6859d0c562aa2561d3c1193212fc6404ab19562290a554c16902d60f845544abf80864ca255ec13d0742127a558c5130a2a5012557c0e522792aae072949695531ac4378437b8a2a145c1bd4aa780e60232550c3c301252a6e05d86de953300fc0f686de952f036491c4a958ca219345274a8f816202f466b4a8d8aae155452d4a87950e05f40bf8cd29513145428c81fd03bd2a165428d208e6b1cd45944a879a02060c66a4a859b463472540cced19f929fe6938d1d0a7a34c253ec3bd06c129ee2e0864929f64b5a539ca7319f2111c6d04a73888a110467d4a719b0a147469d4a6d9a7e11146754a6b998a33242228cbc94d336d46c4851d1a8929764908d30928716bc31c894294af0e94a9a806908f928ce1d289c28a8f16942ce860b0c1e151c3f7c20d0fdd270e105847c9327167431586ae903b2074875498b874a11f24c4c1fd2295258627f8db292bf1404a0c49579a6a14746a4494f873643aa4a1d509061124de28a851908e64f52490cd251a35123e2d6859d091d119628c851708c9246e2ce862b02da1ac247ccd451ade09ec67f446588ca462a443c5130a32552a42dcd410a3a361a40ec5ad0a26167428b839b10230f7c1b0480384f209ec7d747ef874611f23f5c5a30b56182a3ebc4d90d991f4e0688f6c8f7b0e848e684a08f3700145214791a2264f2a3c7cf9d20d613bc831478d89da13ac82f477baa561a1a3afc6270c5a1ba23a4c00708391d1e73d8f1f03023e7239cd06520b20f9c73e472986da416224cc05900aa1262392c4cd11f10a4e2f182928e4717b433896168def015402c849c8dd30114024847e8d13114c7904659865e404a32bc0e5263d18a602494de84630ab4ac282308c2b04d49b745dda02e3ab4222901e8b23064c856422f85560cc40c44227845e1644113444b8bca112a2edc2e91fe9169e0bf8e5c8b1b45443e585dc86f70e541bd45798aa62022116c66b0459153e00086990b5a0ee4b1b4533884e199c2c644f988524b1a247c09507c111f628a85130af9112e3a4844b0c324f3a225c6bb0c2a1d2221ec5bd0d490dd62e493e686e3081c0e0435184d60864185434f9c963dc40c08efc855307fc9d6428980020a7414c820525f10a1e78181811ca108b62ef912683971a64af8419d800200d4019829a8323000402f803500660174ac4418b8ada4534299854a81b7171c3e1400184de18fc144822d01b61984213848503161a4400085c1098e129c9898815102620348ee878b0f2a1ebc8b383510892112c3438683069e03740938557240e109c22a86f706e100060c5822d01b61214213866100020a2432c86570c7e189c0c8819d0aa6157c65485ed0a96072475b8b670f221c943a687a30ff61a1c36d8b7326ca2b045e4821302964214256832b0b1e44a20cec1910cae08b406d86610c7e121434187fb0f221ff48a388030f82062c2138001261645fc22a8365033a051c0c1814b0396195c0c5822d01b61214213800105121964313828705522dc459885ed253a154418b940700da076a154d38113de29ec5e485ed04720dd20e5cb4127022e520ced593095a162462195af152906460c5822d01b6121421382890cae4a7c0c88bd9050e0aa20c8c0010c4e18fc11680db031617ac8bb8191090a109c3308659263251ac207820b0aa61a0c3fd879108aa0d940ce83b129962a6a0cec5eb28d64c64105840f0b96189c8f6862b0c5216dc1ec94cb073e0074011857d252e0c8423e41918946114426e418b8322072c0c5822d01b6121433082890cae18fc24784f90b821ba45e98557087a1a0c00287fd033a45ac18886a489f330f45ec8557289a42e2247c22d01b6) (q (ReplayFast.packedGroup 6 0x3f42225c04d10ee5544428920b108602f62628bba809b013405e8868809b21bc02680fd105a55fc42f404d809a21c221cc033006a3eac13e8ea4832309448c940bd817a0134416887112ae172455f883310de190c32e91ef05ba2a8c41087af25021a14432855323fd02f602680bd10e105e602f805d05e200cc01b88fb0e3a22c205ec86f105a0c74419830d0cba2a8c40f909b0fce0c6c41e404d905a05e40c8804d062e02f216cc035006e5822026c04d10664d5421c881e832305e4325804d0b7a20b444582d9107905e6026882d107208e40bc804d0b7a175c018803722ae208c3e0959d0bf105e60c881790c9601342de85d7123219741608613103e0c343fc844a832301345e38b0e82f301340bc88db11d2299c58741798c96064402685d7006600c495992db061a1344263890902aa05e23fcc04d087345ac10a4191832222040268b0f101a420421c4191809a1fe40c8921311b2192c92c4191809a16f40c847f9809a16f43fc8191862206423fcc7f9009a2c3c40a87c104722b44478488b809a16f42eb80bd061a064447d864b0cba184a3fcc04d0b7a23bc0c8954f061a112e05e88b488730b0445142d9a38645920c8c21308950136434804d0c96064443e88e90cba2a8c410881f0f5e45ac4578b0f094e236c54088e08323064405e830d05b22034840886f0cba2a8c8b188848323064421c880d21022a8c32e9163126110e616c831510650b6658793cb0f36482c421419180be017417888a310f6197416e888522c620843d79089090229ba026c8690ff2017c00682a103b619a43258035006e064445182d905b659643cd84ab110213442e2804d22a64b0c2a9889b2b4a14d477889410e1e10e4aee888a85b3172c2e38881112e1c3c21c888b0aa6155c778889a8323192c54382d9054220cc0c8883c85b3455c33482a100ba017c13782ed10de20843d7864b006600dc16c868709023a723fcc7f910a12c561278a5c9587131c3259604880342d48408400957f21c407e885e950f19a45de4a859fb60f046eb4a81806200dc473c3b32555238e2e38534915f00d401b88e311ce171c29a93fd0aa622bc3424a73862e255a538c5d1006200dc1d983e094db00f4937419184be0642535d093213e0a4a29cc5c70a71297628691ca9313060c7734957817a559a49bc1931edd232e45788cb05ae23a2457c2db05ba22ba3cccf27270e3b7236ec6dd2ce51db67c195f71d211c7616e8e9c8e0b19cc9df465586da44622e6c25d033916be2e0885e8a5f0b74805437ba50e1a2a1a6c67b000209740e540fd8caa173205ec00104ba0d32027d4e307ce1e62025c0c9072a52341bc400380f2134c001804b1a0205a4685844719c9013632e864b25861a12025c00300f202b40268169009634a405a939b19a9012e03c8003009a05a402781631a222a1c28c85132a96134c1a581690c0e297431c81630b5e05bc1848d230b3a18ac35885151312012c5478a7f01fa27bc58a8313194d013e001804d02c601e40b4816f0c6e16b425d8d2d09a6347c0608d29088234ac2ce862b0d6234b4596940a809b000c03c84d3009a057c67484471a59013600180790c6e18e407b804b009a18dc31c80f7017a000c01880ad0b5a246c25d837b016a02cc0278501074214bc30389570e0a060c68c470589a60d2c28a8ac30de2123c89e80491502111c269452f8306344a1bdc4d30096333c2238cdc817b29cc269404f83063452026ca871a21012e01885190a2e2afa001ca6b01722ca40018d5709a611046ac400396822ca4538837b0a5e01e405684d30696144c28a8607017a000c1508a89219e34046958d3114fe349c2298c5f110e2482001c989017a2d043038b2914e20dec29780790096013c02680ad09a624dc8678d2b1a3a29fc693833b08a60dcc382876d00061c7249bc0bd0a5e01e405690cf1a0102f65a08b290a5e01e453689371512181c538837b110e4984289851516da2dbc5a780bd138529b649b8a89150a29b48d04a718c6218dc538847a94db24dc544860700d604e49d2888706f62ccc53684d31a1211146724a6d9686134c2898a6d088a54ac67e947f0a3a31825a1cd6705463532599c4d30a2614545368b4323b62ccc6d24b4389a61114a95947f169d2d06594852f14d602ec03c80ad09a634a46cb81990272111467b4b338a3a2da2594c0ad0a5e4fc403c8d328a5f29ac03c852f16521404596c4fb1a5d2ca605d8d9e8a5f29ac05d86310c6e14bc23d8a8f1b3d14be53580b900f22ca45968b411666134c28a8d2b1aae13fc30389890a5e36848ed83c517b92d06269834b166b16b42ce83e09667134c2208dae965b29ac05d8d9709a611046cc4b298a2a145c1bf4a71872a4e92535ca7109a601e465f834b199a2cb459484fd14d52cb6269834b028229aa594c079197e02b40cc4a71999a01e465f8139015a134c6658441240a332203cc079016e02c465d9257198d01e6058807919c1255e0238a89236e24da05ec4d3069629c429e895680f301e48c380bc951f145428b95028c0f0e8c303436f86760dba05eca8f27ae02f258fc3870dc9134e6c4954909a52c3628985191a8e552c6a14aaf841a460253ec5130a2a157c2ad8974929f011455744d39b12253c26940bd817a02dc66044d389a6063428584d3220e1e6a50acb2d1b1d) (ReplayFast.packedGroup 6 0x210e34b8a208f971f2c89d42ab8e8a0aaa41ec1a52a964cb42e39530907300141d0919e831717a40c548338d1a4ada05ec64f017913e634884f882f304fc0bc482d8272468221dc02d087520a62e1962a8fbf192c64b47d78c962ab2110c08704411eee05d8aa08eff1914991444f8c9e113a2efc5df0efd1e5e32587ba8ea3170cadd45378c8614da21cc00121a50dbe08e843883cf0e041b741cf83ce073a382c4db0e091cde33987d68e130004b38468b80024bda32dc00125c919260009424852f000414b429d80020a7214cc0010531187e000865a8be3172c9da45d58c961d422e6c00121a116be32192208b0319345a9456f8d2217c2288c5111fa914fe32195608a6f19749de4535882a4f9228fcd5b09a512a626692c4889700141d2820b238d10e606c80fa87f70d04a65429f80020a7a1f6c2bb25090ed68b5909b04a250442c582f486f710ac22c93370efa1e5a199c2d3059603c4ac14157800a055c8c542fb9e3e060c73d42d982fe3822164c6772c2d0afe25f84cd12b90ace02a8049008a0164313862d26350a6e313862d08f50a3e6e78f8b07823e0a13fc12d02561a1a131c3a907f6027c1f7425980aa014c0cc425789d23e32110c0050432543a10fc2bf0c790856000829a833b118c9824179a752066207ec135291e0acc088811708e25022030c57123fd017e00294b880bb377c6f886811bd5016e09e954c809b13f4250403785924d3c166403587120e3c82040339efa0cc47fa40318002098c14e402788e60b3a007c64b098e49d4254400da6124954ac9400b803a0ed4a1e8d5d07c100262b78608800b009c00288970012228a002c027114605e43248027000a21f402f800d03b6002c43f804d2ad61ff4aa0400582f2002c013887f0622210c002825d033a228c16a86410012225c9088813101a1ebc85a92811136214417a861f0d0a154c007400982f2002c013887f0622001401a803727fa16e42e3800910a2016c8e74027804e002c41e402790de00c44148026806305e40028035006e16e49fe85ae804f05e432083110426001413780330062009c01a91cf0a7e204c406881900b61ebc85a875d046e08d417a824d0c3e095c12c819d05aa0cd43428687072204b437286e10dbe1bec38b86ed01f606cca418dbc80b700144068819216a1d7417a8333049a0b540ce400b94e60012004c0fd10d100160058871043e154c02d805f000a0924004884304fe017401a803700c208844408913120208e410a85bd102a1f04b3183ff121a0a3c48785370a6a189c2cd87df05e248d448c428f801208840028913043e157c48c4221843e154c00282d910d2217c2af886e843f0014434882d00b6017c002824904fe002c02e8239043e0bc44c782dd1fa1087e9fb82148013001402d8031006e017c10f800904922a12004c009000a24b411c8884843f0024002892d110a08e402d800500be0924002805b00c20ef420e8fde801320b4002800b10d221c41fc85bf00b6018400283bd083a09fc0198035006e1a3432680090d4a1a8c10f83c51f6e09f475a421f806600c401a8dc104fa374a004c3f90b7e179c1d4805b00c200141de841d10860024053827f001a017c40a880d0efa1f042fc85f50aa608841f68cd906ca324c9db821f03ba38da110c3f90b7e00cc006803500be08841118c931a9635f467a8d3d03b60ad413d8d6284ff0014464887b0472016c02f82490012029c45b80a11c850016419884300be0174178817910de0c5432682dd000a170490888151026477439b87af051e154c342851f0d16187c222827e851f001416e8035006e47a2002c035006e001447182dd112e016c00482fa800b0b74002867f051d0bee05392a112550a3e0198ea5006e3ff402e8061093a11148034005800a0b742a983150c9a54ac1bd93ca82f3002c438404d809a22ac2a985572bc6226a005c00b00ba017c4ab886f05e220cc16e84391fe1002e18e800a800b00144b540fd847220b2007c00d00be469caf181db056a1732005c00f10ca0c6c186844b00ba0184250817901fa017c02e82f1001600240ad88af117a21ec16e887681fb003402f81dd108619d402e82f1001629c44d28113059e18bc126863b000e1abc2d084bb10a2051c17d874d0f5e160422580fd112e224c14788a28b03112c07e886f000a0a3c462953f12ed0a3e3218839051e1752007c8430bda0c6c02f805d05e20c3422580fd00b601840cc888f001e55ec4458581115e23044498709112e21ec44f855f05ba403a007c84301fa003c030888b06ee4a72447c05d00b6066402f82f111ee23ec45a88b08bab1754482488b908617b418d805f00ba0bc4186800b0012222cabd815b115e230443d887f111e0b7462d48c1801600240ad805b014e22f445892a311e122f602e805b0896066400480a70e1223044a8892705ba052c0508e108e1322f49b08709216a22dc3ab9094917b22f445ac2dd126d22be22588a311f6290c498870912b1222e2e4805b0896210c43292cd0bda19d4007806109ba0ddc53885510836119c307487780c203f402f857d112e228c44d8557201d219602f805d05e2112c03084a1119629ba428c2131059210e02688769073157c2ab897e8ff317242f5860a889720b407e885f1aaa20cc32891ef00be01746aa82f110de0b7422588690472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba309c5e51355164e32790ab20090fe61fc8a108a8314740c844a99e6e3d342f98f5c86673b540c08e1c844f178c35d913b22a219a45a54191832228c4113833314a106460c889ed02aa055a252c19113da089c528886111b628c4199ca4d0cba1afc40f914702ae051c19943198002097c18c950082af06444f68157149e0c6c4a742738b12185c34f84a482af15040c889ed10c21d4c0c889ed10c2055c186887682af06444f6886110f6192c1398a3d032227b41138a5110c208ac5118a1302ae199c8b885e30c26208c2c485c526861df450090dd134e17a40509347149109ce1138a51095228c44868a01097e10a417c87a7094a163ca228a4f0b261a3c87489c112122934410865d091609ca254c19113da089c52886a91402503c25446a9832227b443086a90ea7236c52746a9844e29443b3880d210225621b2c65d2c21064611382f3064e0642199d593142506460c88a4f10c20ccc4f6836504ca10042a0ca31044e2944a1589588803055443d830a86670644527822714a20ccc526865d08010cce0c88a4f1922089c5288191149e0c4435483650e96051ca298a231426199c8b8881f0626270412e84d11402429431983330a82269a354c191149e28f4266903a88031aa42f289a68323089c528877b061a0c6c18e89ed1382100451186670322269a200c22714a21dec186831b13da10045b2895b146110061138a510ef60c6c4f6831d138228f4186819308021d5c3a9477b8ef644dc500477b844e2944526865d0ef628c411392c914a11dee3bd8a4d0c8a089c528865d0d1e218446d89ed127a20046c089c109aa094435f8a2326b220823bdca4d044e294451e952b099629ac509477984c207021b2c9d906ca270416b85da86cb089c528866906ca2cec99c8a31028e269c35f881f19461e5c50090e9149d1d4e19a82dd14991c363d7877a86f7190463d436592ce27b2113c227134d0aae05580a9003601940ed4227844e2932116c53b039a4c0c71d8f95015602a479a801900c603140888f6302fa3bba113c22713b20b6c5098227014208b47248f95015602a479d801900c603140888f6f02fa3bea116c22713b208b434b82e916ea00040548ce101fa38340838a2309b228f4867924e844f269c526822713da0c843f491a71496090c2bb82ab1491089e4d3822d044e293c1b28a3d2aa213645098a31144610ac48b4365844e293c4d38a4d045a1d4c51884db1426288c1b2909b293235544e043658cc21de43fe930f2c1e280487489c0844f0c4411383651479089e113822c86cb29340c9897f0f66133424584f2844f136426b8a23044e28c2116c22d13da25ac52692cd149219d48bb89a7149615dc61242ab8ab608e47f4422d845a276419094ae845b284c4d38a4d05b64b3452481cd0cbe0d945259439144608b408382ab0fa10d962ad880a845f3c849d5900c844f284c4d380a10bce10ac1d6837b0f4a1e8c3d487270efa1d0438683f306ca0db452486710bda15440e4895713b2041c337822f044d255e2f6891726ca27b21bdc9a70856284c1d684ad028e052c4f6837b0cea0c8499c91ed1382292c8fd8a4c86f710ac50983ad095a052c4f68147134e028434e845113b2041c337837b06ca0db452495450036007c10c80ab023258c466889c1152a255a254c4a9144525fe8b593ca8953064c4bf84a9149d25fe4c7897f063a27024c7c97f127a27024bfc6670d7e20843d7960f149925de128830f05e9153e1db854e901f13d440786ac92e710a448b496b93b2259e1298a4c8ea710a425f8753235a284a3a9c4e722ce1ec43a94959a6aa269a4abc24f0d2210ac39fc1070fe21cfc9b54951a1124bac9bd477b8c8a1dea3cfc79f24a5253e35986b50c5e4e12299c65304a214ca211c06b084524c687389312199250e103820d04292506b0b8982926f094452e49318ada31c2496c64f0ca62c62495c34106bd249e25d80eb02012466482829704c2076a1dac02901721b92189c3130769244e05f86870d0609fc96f490fa56a0be2486cb9b05f1242617c86bf0d821e9c9b6425b83f2096a482c25d052d2406101829685f320949ba82f88e5f03e416a829883f707ec39748fb8d2a17a42e485b68ae303fc10a407d80fa02620ebc1d70ae225ca3f3c33723ce1f9a47bc6912bb523c61e9809506ad21766e38deb08a6379a282c7d90a09214620b929a8d530c4435d881f213645ac35386190d5120c618b885090130db473347cb8f962022405c23910151496083915521850a963ca84272c6a0a9422c4281805a00ac418885d107619441288281005a00bc328852491df521413e871511d31bec1b74005800a253a471c0052a112386002894288cb001423247bd800a1ef22a7c0050a9d18a6002862891b700144b348d9800a4ae21abc00506ad232e0028c5891930014b2046e7800a1b9a462c0051d41230600295ac917b001486548b7800a55ba45ac005231922c600291cc915f00148e048ab800a545a451c005236d227e00292ee913700146b04897800a519a449c00528ad223e0029330911700149164885800a48ba440c005244d21fe002914090fb00148e347dd800a1f7243dc00520f921de002914490e300148a1486f800a44f2434c00521bd0096002802480df001403748658bd60ca242fc0890775214600289430cb5) (ReplayFast.packedGroup 6 0xd439c8404879f1fb41e7816308460f3c09e8bbb893a54945e24bb187420f8a510cfa30a823f62211c7ed293e0f3c09e8b4f24d217bc211815d093a0e945a68bba8a530f0c1df8dca850f0a1c7ba43cf8a524f5c2f787ed177e0e9424f85290d2e2d345a794c70afe469c2f6867102ce2ec412583cf14422dc21e7c3cf2182438c2a84bb1969e1fb403d8528975b2d3c04c45298fda2ec45d687ed0bde2efc1d2857f093e469c0bd82fd179615fc33885ed0a2a1a5c1f1852921822ef2294c3e30b9e14a4b258dda979713ec24b4bc5873a0f8a5dfc7ed293e125c5a68b4f09fa13ec5ddc5ef177d269e4d38fa0975b1fb42f78bbb092e135c58c94b5175a49145e28bbd874a546a5d6c49709fa1fb45dd85ef08461a5c5d686c517960e944088bbd00024f8c5d2864906452f2e3f68bc5892e17bc2118b4f24d22d3427e949f177f092c5334bbd863e05ea5d6c497175a1fb25ddc49709fa1fb40bd82fd175b2eb45d8cb4f24d12eb627e8bad0fd90bfe36282fe94cf2da44d38a950be6299a5d6d49f14252ea605880b71b752e9e1518f10974b12c4ac74b6faac610da5a4c0bb018202d46db4a6794ce3e3a3f6c7ed092e13f427d8b6f296604f424e839d16920f8a1a0c341086d2e86aa683e296df1fb424b84fd09f62e849eb8b4d0bde235c04b8b49292e04dca5483a516dd0f3eaa483ce97470f8c2e8924507be0ec41af4ba1892e13f40b948338c9620ca5b5cb6b04760cc46ef8ffd12b63cea5b5cb6b1f7d2e7e2f9903e9737166caba4b998bde2d1a543cd5529a604024f6ca87173205fc4f64b999c3205f47034b97865e40925cac32d20152e462608a388d8f1b1c2db4b8b9cde3d340c18f16950b10ac6d342fb85f63d62511ca21150928065b484a902fa288c3ab85f31e451fb62f78b8b140204f43f6849c971b2e1c7be4b8b940204f4a62849709fa17bc2118b6f169e02a25c4cdd71be217cc6f44b87a5323d125bfcb7f1d3528062f78a01092e2d3427e88d702e528062f78423092e13f45a78b4d0bde05cc9eb8b6f074a280409b8a7296df2da45b68b6f0be648da24fc4fd2345108e1d084fb0846127a5bfcec70be63af25bbc17f1cbd2dce8318fe50be641ca568ce2515a205fc0be8e0296e33f9474d84471fb52dbe91d84a896934f5c539ca731692387c0c08ed696872d0c0b94b6d96d212a40bf8e6e96d700fc1588dd71fb63f4479b81eb12b52d260bf817d1c191e4e3c98b4902fe05f46ff4b499c42060c76d4a879dc638a40c18f2c8eaf2a1c79b42d996921d5c16c8ee496d3435c7b4407b80f602625b3c323043a099ca094b5f8b3a16b41ec477985321de414a40f78c7218dc07b4b5791560a625a9cf651ee60cac7b54b4d80da2d325a7c06700c612722bfc3a50afe2d36034849c9697567ca664b498eae3b4a5a3c7ed20ee12725a2d569163114462888ff296874f5c22e4b41a75219245ba4b3f8abe156c5fb4397872e0df21aec39d06b92cee16b8b3e810b02140554b33a952529c0ad4b2d8472265a48cc91914851f4611c87d096532cb45948ea904f63eb2596cb2904f209dc74b43d7995a0f5c6534b299f4e3a7c13e8fea963f010401f803b1c6921be00d886e856300ac01780291b7d06ae0ff82b103552b8e2f78a4507fe2b8a58cc01d2b9d0bfe17f863c94df29bc7b34035870600d2437c01f02b500de33a803681ef03dc4374ad19c2a06047664abf82fa3d0a537ca6f1de52ab6a8c80249547011c0fe806e954303145984a959ed2390c0c08ef4950f3da40be8ef49427397c7be81811e151e663cc8a1294a302fc52847998f3205fc0be8df28f333a0c0c18df688bb11743cc4a859ed23f4c1968fd095032a04833838720a12a061c7838320b529ce7998e3103063baa538c797142529be0c08e4094cf39bc0c08f16931f3a4c4c78dfa8187010c061806e94a302c47374a4f8406082410a45b1873616c2526c195032e01ba4c4c239134516c606789888b3f167c2d883de949708e44d64a498472267a51ec239133928861198a2094633bec79d81831c91288e7a68f8f02fa3c5a510d22b065e0cac7b74a139bea3a240c08e80940315fc391806e93db060476849d983de42ea2aac55f0aaa29524e0c0d90211269e79181811cfd263e0c08e84905f08e44174989a94e53a24bfc5190b3a18e4996821492d7010458f4967828253024adc38923a125661618110843f4424000821e92af3f040f48fd0927b07e4b1748c984ca2322292c6670a49246652d840307fe2f5a3cccecb1e4e0604709445d8f3205fc0be8e00843f117410f4797922e1e5c0be8e0a922f3cc43cb8e2e9213180c125480b901624246f683bf1bc924261e083c3209521867218f3703063bd2405d0451bd20f1483147439bfa0f9c75c4231839a0db411845978296459c85a92fb2109017e09f80d300bd0ab62da85ab09ae54f2118c0a10bce0ab411887430b2e2ec2248c12308a612423fed40928d11f9e8cb814b2bf91f4618787e688af490c1008918825b46d419a811f025a115a3cbc17f13111e4e7078f2503023b223bdcfb31fe609ec75847678a1e19ac241842706da1fc43c99118835706ac0ef475782063b940be81811c351d4e7bf83c51b991aa61fb8a1687f3100c1fc469f9ede401c27790028cd31ec4279464fa13a4cba30bc0470402)) (q (ReplayFast.packedGroup 6 0x529412b406180c2076a0f1c5a323ed018603081e288f718ec23d4a4b9496296a23cc6270c5a11e2565caf315962cea596c0d914d92ace2f9840883c3078c0f0801b00ca029a2adc55b0abe2aca571cb2d138929165718a44960f125c7cb4ae389ce2b8c99d4af395962bca4a8c5e31ad121a60a389508cab19ac32a4669834619a2169cbf322d10b3616982cd226621a2566cb5b159a0b6c5834b158cde2c52647c40f0b960f7a5adc2dd16b53236207963a883f12b420f9162990f157c0c84b5b960e0b5c5ad4c83a0e23b14223904c98db577cb314245848a082caf146d38da631b210ac25d04290f5e1eb8cb294bb19842d746838c821a0a2ddc69304a2194c9dc41d983b2311a138c7af0c8e16ec2af827114b931fe908819098f71904a2f9382983330643074c799a1a1b02135c21904d606b260ec5a10b5218225b6cb6d1fad2afe55f8f7a8917122c60e40c7818e17241214c7583d607d47df4c71975202bc7184c6f800230f49494897912e12ea635cf6b1d2209ec7af4bb989162ee25d2c0f51749319e2658bdf8906122c5ef4afb8916120c57d4c6185160bc22b9c5750ae601ba62fc39b259d31761cd95a898b701d403b8dba98b3034c8674c5184ba0a6255fcc51157e3b2a32cc6591fad315e813832f1fcd31460be8f089483397478481811ef5177607380248ac315842ee43f993fe0fe452045618ac211042218ea6989b0d8c1b0806d2921312e2238ebe989307e48d54c45a0d63c7c2299056972310ac1d69320958f13345c88ac6988302dc0588db8987f019cab84c3d8002508a61dc0cf00f52a7e2458483153d30c61cd8395069130be2658c0e985b1974a1a868497e3190c34244ef9b5e36a42758d3289bf1e6c5f884de84af095c2774bf1913e2fc249bc693126d29ae265848b14d5137e26f8c2098533dec81a84eb2071193e128864e984b04044404bf189c60c9c5f8478f989a1a1a274c4e90f1d3086610907089df13bc7cc440d882610340374b1380d62c4a277d06109de41a23c6d03709d63df2274c78d1f2e13a47c74257984a095c7c94c2589d613b482e4c23819e01f2610cf9f09d641b260fc4df20e129a62d085a90c1d23e6269834b1a8a354c47c8a6903690f561ea860e983317a46038c40982f12fc2658bec902316942ce88110c1130560a1918298233c74b118f54981b3c44791853d1ddd2ab64378b1901da2ab2306c3a507421832604c3a12a25301e1d283a10c212ec61ce8bb09807134c1c583811b252b2e16d82dd15952fce8ce94fe97e3064c7bd4bef9cee05fc7aa480f8b8a133c1fb880e8d5b064c35643fda0f60ff440f858f0d811ab626684f30db24da2139c6ad04e61a9a5f4cbe906a631e23c8c7912ce52f860d187b097bb17040c84bdba2e61aba2d3c5a71e852f4e8858a729797118c5394bc5a0e241942768f9e95bb16a42cd8adc977f3e6478e81811ced2ef672f8f0b03063d121b9c33b07020dca48bc76906e51e5e3cb8e271dc2060c79547978f2e385c0c08ece8f2f05fc0be8e0486671e5c1998916812b264c04a8dae977758547cf4b3f967e0f8a04ac4650de1002e04a800a809f0e0c0274b1fa6062c7a5d3c0b901251e5e0a387969213082c4844491870a12422c9c4c50b252e8606894508a8719ac2a149c1823a270247dc51511f52e7e1d88c5c8e9349343a4404f8176013a5ccce7b1f3a05fc7ac4b979ec63bbc0c08e3a96db2e7c819445d864a11724b7c3272079254e1938a128c9f193c17b42bf857e25bc26389528d6f189c35b403380663f5a5b4cb69095205fc86d4b3fa48a0e745d1966a8a5327dc12989e085632cfc158428f8a520a3a3a9cdd907860f147fb41a7a8f6069c16545298a521d4a5b5c23913412c7e92181e304c20a5a538cead1d4609dc74c4a6f8b7606422bfc57f1f3d299e1e78f9c944348f4807457f9eb605f479043cf9ba20f147c342b198062fea01acb99092e0ac409e83cf006a05a4a6d4035892e0f3c158813d29b60ac409e849d073a17bc1e792cd0afe549424b839702ba52cc273938916e62e242548075006921c61f085b5035a21c22aaca211fc510465cb8f9c8563104409b952505620f3c2088137260a19d4364954d2b710ac620881372a4a0f3c58f84112b360ac400c80cb013110469f98a6707420f3c1588555082217bc9eb841d14de0f4c5384a67879e0ac42aa92cd0bde14249e993d714cd29c653881671c9e3e7a538c2d914e22d1e2238ad08aab17bc5a3855494030cac80745558562032c0a093f10a020f3c96685ef0afe0f3c5bf8b7320ca111c24e839d209e17cc7ed4411a16e033c28442b1882204dc5dd82b088232e642aa83cf0562125c0b98509082249a4a828a6f2436391a2aac2b1028252ac5d042b197320ac2252c55509490ac62f782b107422d3c20e42b185621f6c1e792cd0bde15fc5d382b1169e49a45004b1f8a12125a158cba7079e4b342f78397177a04dca4d93052a9a52bc15b82b105862c7c2bf8b6916fe04945b58b6c977b0f3c96685ef0afe299c5d3c5ef168e4e24a5585ef079e4b342bf8141093a0e741638b7316fe202c39c844717ae2f4c2ad904e971702e405d8fde969339b478a81831e95108e21186cc8fdb19d419144238d9e18d49b14405974e3f1a007c3ab001d00d65c58b8916920f0c04786f30f0e) (ReplayFast.packedGroup 6 0xc32445398006429a052c0030149147e00190fa8a3b000c86c4519800643c228bc0030b6d1456001863c8a2716f43eb44ef800206ec29c44198832296a269c7fb122513262d185ab0c11126608c81170032018c053448f8d86296a01bc623006d0bfe001869705fd11f69ba8ac488cb456450944458f321114568441999122d641538baa87af4bd47c943c185b6296a1ccc65d0d090e2e2d38f7a86f30e648d7405187120142030d10100c10cee1c78ab2848b019412242d38bca0b4a152c89722d908b62738ac683cf022c63841df89f63022092c3cb18b9046e150822c81ef11443aa40d98cde0a9203cc02b12b500de3358418805f0e843a44005a34e00da001c00500b2015400184a11291000e002847d0092010c00185a50b5a18dc289859d0a2a00bc03c84fd0a0236bc25a86c91326182467083d717d22bdc264892480f3001428b8124800b000c269834b0b5a1674315800500f2077c07b86b1123605ac1f080d9023503de00180f702820014a438cc483bf000c07b8141000a54d207bc079128a119403c80050006134c1a58aa880f3001403c80f7000605042d2859d0942468430640f794ae36b455880030282134c1a5851309420e845af8d9917d2147c20183f7186d01e600184d3069601e459a816912f101e6002800301ee36b44bc816b105a01e44668cb681ef368400184d312f205ac0b48ccb01ee36641e0952b140d03de30387ef196d001600184d30b4a16740178daf000a36bc01784650006134c2ce862b01ee11044a28cc902d605741e286b111c2345c6ba8acf0622131c5be40f7800605a44a24051878202eca5f91c9081100be00184d3069625845af40058a0200143048cbd1465001628a85130aee000c28083a51021000e269834b0a26145428c805100ae011c024847d000629fc698897503822482001c05108fa015402b8059000a134c1a585130b3a145428c802f12c6000c275932d094211f4024804709a6144c28a8d3f23b6025628e89748007014400286390006114424c402f80a211f402280431985000e23e80491806011400180470072134c0178d0b1a9e363c6d6811f03da0cec29e89170da9014600284d306960de404a8b5f0742520404a84d30696123c1bc8b5f07422cd402880050b3a18ac0ef93110942154c0a1813712fe03dc47181670d6232b465d41df89a64c444c5811b888e33f206cc4ef0f3501e6269834b10b6302a028cd2d00f20de400284d3092e5294988845113161e6c06c806f0c520e846c78d991b56010419d96531a16047c028804109a636b41c5802f06960fdc1e081e719961da436a81f703e62c346ac883d1a8101462698dad1a5a01e41a5859d0a324cb4269838b005e0d2c42d8d4106aa07cc02840d989a6262c6d6838b005e145428c811b027a050c09b8cfb1ad6342c06c81f914da0a8415181df1a9d13be26584d30a26145425f84ef08ca2f9a277c465182d0de600284ef0f35025604a80058c6218dc00283790a2e13ec2a346c988fa36c228bc4d30a2618ac31c86c9081e145c2688353000e25f2364c63908fa012402384d30c62169447c898114fa11048ed89408c732b2423e8049008e011428a8dad1a9e363c50a894686f3001423e85a50b3a18241bc45478dd21bda092c4d306962d7c02480451592241c50a81250a2f012423e8ac9120e011c28a891d122212148ed4379800a134c1a58b5f008a010c6d7837917d20efc66d437980860124269834b16be11f46ce8cdf077e1e04481400593260012092c441196900162a38cc5129236bc0028a8f0b3a169430588a3082e18c427d86c90c6e0e841bc9525110e2a8c23f8125221220c465f43798c6218e428a8519027a04dc443802715120492002c5ad0b3a145428b89c306f2270c27d863109a60d2c31b844719fe04f4a92847f091e00124e1c4fb0b5a18dc25a89c294672fa48ca45478a2a144c2bb89491466151a5f4c5150a260ac45fc8a8d18012f9e5f4855717cd331666285a50b3a18246d784d306962d7c23289c393864652662c9490b4a144c2ce85151466183c2bb4cc39a1e060466f4cb5877e365a54cc0e529dd270e289851507ae147c26884c717cd260626984411b4925e62698da1088a33ea4a4c4d3196a36ba47ccac908fa012402285130a2a25244bc8981151a270a092c4d3005e34cc6da8d5311f201e4092838b0e222a62451c0d50742228a660c20d1a0d32fe1938d7e997b0efc6cf4cbb89a6111c6784cb79aee35ac1958d58996b11046d44c0b8a2606424a2c94509a504ae1df944118150496092812b19dd32ce02c805308352516220844719f1241e2698513120e0d4c4a24cada7224f144e44ca9840e0a5a4b2c5c90d6124c60008047126222ac14b49478a7a251a4b1ca4312c6155c4b2447d80b2015c23e420184020b3a653c48b07ee2f7a294c52914c5328e2f58c32993f17ac2e592d5193d31d623884690cb5122e241848a92af31d44ab46c78d360c043634ca19d0e06046fe4c9f810a16da64dd2d9000d27b616c8ad1077e27b22fec5fd0c06546264cd62d0d5d30ce30893ff0c1d239e61988e6992f1374a8584e0992719ec1674379a1c20de2343c65d286a1a1a5f9cbf320bd25ae0f6896a8ee3566403687709923403c763827b1f792fce2f9906e96b73b0c805827b1f752cee90c8fd695e7))) (q (q (ReplayFast.packedGroup 6 0x383402a80151bfa23bc71980cb02663cbc0e190c51cfe14f484b95d9118e0c544c24133802e01641af8dfd008a3834137836f0df61e140238e3b11de38cc08e80931c6201247348057022a146c2968e7f03da14f41c383b50ad201c42f7961a8127024c0998e3300ae00540df4199865e01c2099c0471c76024c0228e0d11de0842049c05500ae024c6fe8133175229442d880ca826709bc0228e0d012637f41b786fb0056047c0248e69008e38ec00b896b1cfe04cc71993df0197032c732413384de011470680931bfa0dbc37d8715008e4e5471d409384de0114706811f01be39240248e69008e38ec00b8059051638cc0cc81331b764e5421d871307021bbc73294d5012504ce022818d026506660c68045175204ce0b18a7281bf011c0228e0d10b6087c13b80df033237f206fc2851b7600a410f80491cd2015400b805700b2159c71881e701be0e1c1c08383070a39fc7328e6f1cea0d6c9ef94cb077a38cc28d81bd0a6a54d206fc21f008e011471d8e0d024204cc06f832d1c3e059472845679b76087c023804510b638ec0f58e0d0242015408a816b02ba394470f80df1cfa042437f832b00e2468427f84fd1cde39d41c69402850b05a40b782851c6109de00a805704de09dc295c1bf1c6512461958070850b0cb47284277808a09ec13b8dfd1ca205ac124c16514e5087e0228e0d009239a42298e7508a21bda108d32b1bf906f60238e3b008a3834029805710b606f46fe932b04de06d438986ef174e092403841bd84f6066638089c0826707ac1518a6c8197111c73d408f871a04bc3704071826601c43ab8f690196023c43080c502720662065ce9b0eae3da4047813310c2031403893f101963f92099cfe50eae3da40ae8e9b00e2110c97e8fe08197110c7f040af81964fc2056c2850a29023e0478e9b026601c455081151c863f5c59894e5282e032c9d38fdf1bae3f4409380ad1e6e45e47f282c312ae02bca528fe0815b04cc0388aa11662505c7ef8e430196375c05686ef122502b60478e9b1fae01c4a7293a71fa2049c5988133282e3f7c0568aa1022a00ac37c893d0a5608447f48fa504de2dc42969492811f023c7e88d5f01ca04cc7eb94690cae43dc0b4821f0586375c7f08fe51f7e255c097803f092102be057802903791246014813300e22cc4a0b80ad018a3f7c72181bda3ea539a047c0e529da3f5a038c91b115e023c77a89151d36120403894b2811f246c0de89211d36023c5c58944811f139c0de89411fca1c0c7f089211d3611047ed8fdf071a04e479b89471fba25240b48dd7005201d4027808f1c861bbc3798043018a1e74a91878709220794204856723023fa24a4c3c31289251e7f287031fc2248474d84411fb601c4860494582d2375a4a0c15d1d3624867f28443115f3f84381c4fd1fcd06f627f8fe680e33f947f084411fb63f846af87571ed204e40388ef501ca195c87b91090c9205ac234842f0a063f5c1cd88af29da0d7c091c1bd120901c63ab8f6902ba3cdc09c8fe508a2040c09180df10c23f9c7eb84d912424b54a6493d71fbe00640388dd702022e2c1e19631011e0c9437782a10e05248627f891b8eae3da2488c2b524851d5e488818d152a3e543ab491788be4302488cfe712223f8448d846908e2245c6af86570c92442248dc9111fc252cc48bce9b122b110c7f24913a9ce3f92488cfe7293e525c79b801902fe02ac721490789c23082481c1930f3523e60c682e3065a0a1a39ac73515a9238e268914e91c31f1c3d1878b286609f422748cd8cde1e0239fc66f0e7d228e20b82409113442431e81729107222445488ad1122428c4414897808a29ca443c0cd28a1216e71d82a31c1920b60838e0c8abb135c58c84d906ed09fe13f82e106690da61b4855d273d20a6ad2939726e91b1e022921e87df0fbc3be89868a67445c41444ada18a064218cc5332b2a0c6450381912afe267218cc53313f60c6418d8bf48633199c35f88210f5e296c18c960d15d10c66333891511b62fac35f842b103e451c18c814717aa12b2299c6c70a6620b49f385c9140920b6363882d0a6659d46438a06905b27ec333912d10421ebc7e78a068a6726dc4fd830f0a651b1e4fd8667170a4dd441087af0d8e355456b46c7970a1b1c84440ef823203bc4164669885219a22cbc42b0b2d169e2d382e887830f044ed45af85ba1a1a2adc34b0b5d0f461e88a8d1572157c55d43d1956e156c55a43cb87a20f2c28b4843a9362eea039c07300a120f631782ca90672d746458253175d20c60009564905b195ca2c82989023571caa595b5052d1ff62e385730c111fee18a89bc8fdf15f43044781849e0c5441947698b8a27f23aac3170d151d263e386e98f4e209499746d5931228d2364ca3d14091b1e5c2848516f51b0ea8f8bba8c2f0b3c0a286168007000c63a46b180061b1a2fdc0030bf517f600185fc8d0b000c64f40c78006031a162c003058919ae0018c6e8cb7000c6114649800630f231ec00315590f5600183d48c73000ca5b463780062d0210fc003043d18c600187fc80fb000c03e40fd800603f2315c00310850d36001834c8397000c0e546298006376a311c0032249183600195188c0f000c86e45b78006196a2d6c00327c5169e00194b0851b000c14645a5800651ca2cec003281115de001935e8a8f) (ReplayFast.packedGroup 6 0x14c02b8059166602d400a41599276131c4a64015807213fc10f80110d72014c0238043008a015c02c841d002a2e5c45180710446220a05ac1b5007213fc02b805500b2014c599821f0022051c35c8043008a103c272845105d60c5c14380b50d420564263895482b30044997881f0e061c5205ac01112ba02d449a8159265d0bae02b805500b2014c59980110d7200e427284fb08f606d427f821f00aa011c021804500ae0bc464982e304b72c9c2638acc843f01540298013063635542cc8c24836b41c401c805500a6537402180450e8d02d601c840f0b32263204ac053021200ba008c095016a00440da41cf820e3bea008c2eb0022135c59e8155043d0046175867f0072103c12d80130022056c3f481ce85d719fc01c840f04b60bac3f483b5039d0bae151821f22ed0a8e01c84ff05450b2627f8a728547010c44b41cf8e4621541518985126a25340e785428547211442380430e3a223492d88a484b7015c02a8d5505e2096c01c8053008e011402c841d249a1664313862f059e042415184ff24ed042602a805909f60422151c72304b6016401c8053083a015c02a8d55248a005c1af801302021664125857b2aa2015c02a805900a62ccc17880470086011474e86f9088a1e4c43383311ec1096eaa892450e461a5c01c80530022005c02b8059081e17ac2e483bb0a2e15f412087ea83a70bc43894095816a074c021801504b6025449a425b8072014c02c84210bd6106c3918057248a15f4120955683a7074c021801508fe24a20e9c4cd008600e402a8045282e1d1a01cc039036b074c0298057049606d2112c4c72561074e4978043002a028445041cf915226140e688ec836b20bc0384121a0660f9c81841098ebe127204ac0a1115100e601c8095016b24e40218015014222b204ac05700b21c8c651805700a6090201cc0390b924f9c04a893311722fd418d859511e502562e493e7248a016400b835f002601540808043002a012404a83e70e86410c2239056812b02d400b805906be3cbc82280951f7102d6021801500aa012402b80590e0217a416482ed093a1d8c090905e812b01248288043002a011c02b80590afa419c1aa80948073010c00a8047008a015c02c884722c6208c410881f0f9a1ebc08481b5039e00e44be80b507ce3c5c7e482a311da1c042be82ef130902d60248047008a101438c88ed0e02261201cc65d23ba178c3478043002a0124023804500ae01641b480b50aa615f434187010bd20b2409083e7071a36547e3840503d6239441585c1007104860248047008a414478b8fc908a6237a05ac5e30d1e010c00a8049008e2a042a6886312ea14342e0825b007241447e483e905d6089444e40398086005402480470072011405a83e707ca3c447e3840505d6048411281d286d31f34021801500ae016429d857d05de010c00a80a111310d561f3853d1f910bbe2ab871907ce419a0dad163104e1d7441087af0bc6010c00a80550092015c3b181b506aa260c38082ee86ab010c00a8049008e011402b80590a7615f43088c0d046657320dac043002a012402380450cba06d43208c2d0aa618442a682330672219c0c08c0c836b0124023897d17e24a042a9854d130904268b188230f9a04244c883550c8a06d21aad43b130a011c02282d505b60b7447688cf04ba324c3cb857912990426a1d88670212073e3ab88a48213458c40f916b10421ebc41187cd0086005402980570c8206d408487970482154c03882230b1906d62f18c2d0aa61e5a084d27306d21994a1d851b0086005402287970aa61f2c9cf86830b1a0f9c1b5812f1e2e584415181b51f72533c82281090ec22c3c1aa41098dfe1c6c9fa8108836b06d49ec81ce8f2f014c02b82410c211d8e80183e71ffd1d5e021871d8142005238ac92520f624d223dc049008a18d423d471386be1c72381c84d09aa1f5c42a447f81422252153c049008a08ac216944f108211fc48e82a70cf62372380c049008e17a4a9c46f98092010c02287968def1764adb45c582ee518c0bd45b18486565c03845678ada578a29ac2db05ae271a295c0cf013110ee9e5879a87df4fe4a6643eb98da52621dac4d7097212dc2d4863328610e162f5860687030fdc9c742b9ab7e4dca145c7b721610a1636c937c84ef135c59e821f8fda4582108c5e301420fba0f6d25f07d620320f3c763206d070e0a387b8837b3e1473181811e1d037e7be8b771e89032e5258070801f1714007409381da4bca048c50b0a121464a6340158126024400a8e51008a29cc50982fd1081024e06f8e4900a6433c00a8e5102d637f473d80931cf9024600a8e51012205ac6fe8e7b1cfa0964049c4fd088639d2048c04505e6037c724805500a6015c02c8a731776284c59984b105de037c724805500ae338c15c864905e100560658311002a024c71880911cf605a46fe815f00aa014c02b88412c62111c1208e6500e220bc2d881e310d504ce9188070819700546aa8872802b024c718809102d237f40238e3b008a383400a805711de14aa048c0cb265636ec0498e31019639ec0998e65078a057470f8c5b01be39240238e3b04de0a2c0488e328267024c71880cb02ba387c62d8dbb01be39240238e3b002e0164099826f051638cc1ad83bd012104ce99580cb9b760c3406f8e49009239a40238e3b008a)) (q (ReplayFast.packedGroup 6 0x17641ff86f70fc21c843bb9121262906c658d92451655067e6579245197102365e19245179d022e007808d0b62067c045840f0b960f6404b8a69048e3072045c51b011a16c4007819f012e440c045840f226e05b428595b30046172c8c7800b0852272c89b830d0a1a298c4fb821d136223ec2dd865f14b1022e4e58a650b82022a0cfc00f011a16c428d85f0811b1e6c50e899514c5022e18a87df1439003e505800f13ee57fc0cf400f94160a440cf808b11c2003a045c50d200a1d442c987a30f160234227400f833e0a4443a8879001e299418d84c50a36051ca0381c51f5e13141a984290b860eac328850d01160f243b9878b089e1124046c27509f219f4531408b828e21d443c800f14ca0c6c26283530b860eac045808d078e1dcc3c595e9089d023603a81b10ca20e3c05d808d0dde1b8c0f996030f11003e26283530b860eac32883150d56003c40a881323ba1dd43c5933f079254340f981b100ea0e3c05d91d285230a44505419f833e2bb20f9c429098a0d4c22781290891067e2e184c506a60eac46888d50a1a1f1c148918928661e943d187a70aa607cc1c887750f16205c1e39379089e0fd405d81290dbe1c440cf88f70ade174c592853d094e2caa29ec5c90c1114ee0ea81ac8a2f0ca487c44f195ca16b40ba40c78b92031c052860e89df121c3564273898609ca1acc25914ee592c1ac809700890ce60c6833889bf0ad448243d18bde08e41e8447fabae05da23dd67323e61bda22bd52b2cd9114e5c0859515cd112e589941680df09942bb82cf034a01ba222c67b0c91108628f810088271f6428543af8c820eba004c5e9082a0022206c2db01ed10161db84ba80bf078c02f87ea88030c549b9920921150ebe16d83ae87df088c619430f848601c2052c0c901490b4e128830f05a50fa611c80708023004444443e580221ff202fc01100bd0f760088572854b004415243d58022137a1e5c01108190eee008863c875300445ab436b802221c21b4c01114990d5e008840086ab0044478433380222aba183c01110710bce008844a85df004440e42ed80221ef2175c01111890b26008854e857f004437342b38022236a153c01111b10a8e00883568537004446542938022232212cc0111179089e00888b6844700444584221802222aa10fc011113d074e008889a836b004444941598022223a084c011111502d6008888480df004443f4061802221f202cc0110fb9015e008887a80ab004443b4047802243b2012c01100490116008806e8087579c0c8403998521e6a00bc3170022097c02180172a1617ac3398001111e1a5cae394390a3a4d9401c95b50aa2115c9db4043802217ac9b2825f0002172c34b860b0c1e0e8c2098043287219cc442862b111e147428b83d5079610bc306887f09de011449882970aa24392022c011041a4be440e817a808700442f593190b96182c30783a3008645848f691a7060e1ffc31993ef008e52845cf8221192d010e2f593190b96182c307825f26ca000434b80430a2a1b140228047041a4be4024cc210f35011e008825f05320a5c10380ff081901161f78abd0531010e00885eb263218cc8bb889309b9005e008825f0bd64d942e58017280e0c2403095c7102216d4ada8567052e080c120840d07ba533c30440178022005c12f80010b9617ac34b8301116a145c1d880390ce243542d6843680731a5c2f585cb0602145c1d8860d04be4d9400885cb2b8e56d414c829701ce080c0128241081a06ec03387ee802f097c2f5936523da469c18387ff28f218cc04380111022571c94495b506fa0a645cf85dc802b17ac28b401397c213c2008c0b5002a004402180450026005c4a6804705f6056426384d128e20a9a00bc015002200e402180450592010c01c80150022012402284770a020cca009c109016a016402a849d1296004c00b80571aaa491408081d31175042601c81090b920baa084c0150072012402286af02120a6a05ac015002200e402180450592004402180450666005401c85010092011404ad06d0d124162023c01500220a8a00ac0110086011412c8a72802306d400a80470022355404a405398ae3e7a008c047002a06d400888c31166055425f88be802302d402380150072014c02c841b0b32004447988fd0cba0a4c16e870d1041025610f8094816b06d400a80b5043f055415f40b5808e00540da80958e4a23fa023c09505da17440a380b50022087c8ce882705e6005402a8049008e005c022805700b20bc492286af226e0d7c313862f0566059c5cd82230aa20b3c11342ed802a32cc01c40b59aaa02560088147160221ca00ac015012a02d2175c05300b2174420e40958072025402980590a0e05845fa9137083902d600a81b50072010c02282eb016a0bb44a640b5898e00e40218045016a0bb63638501177502d60a380111276055405a42a78022242c15389fa85d70bac0aa814700220bb417786d712490bbe008913b10461f04177803907ea16241d683a91216103c4aa966311210bbe008913b103e451c01c83f528de084444842ed92ba2e4449a42eb802a00e4021804505da29044af82ea85db004435c832685d70124022902f1e12114c81a421fa6f620da00ac01502aa087a111c8f311721654499421f807213fc00886b9008601144a940b591ea2c044a6401580aa) (q (ReplayFast.packedGroup 6 0xe8c5118b7505de05c2052c0530cea097c144815d01fe0c24a03941700de0c142d1805f0fd607ec654836880a71a6c000825f0a2a014c0da917680a7005c34d800104be145462f804700a6168c2e386050c020c24a1f80f5086e008c1a280b50262029451140b5838220c2052c04701de005c61d825f053a081409880a5009a01c4197928b079e27ea052c4110aa9014e02380010d36014c05281350c710296029800112ca005c34d825f0a2a17ac02380b50de2316407580a5177d03ae0238001002e1a6c12f851509ba02d68bb91ed245213fc35880150436127a029c69b0002097c28a801712ca011c34580eb086e0d1c00e801500de14ac02981090de1014e02980b5021345dc27f8a22816b2c4ca0b817680a70c040ae8510808f097c00080530c56005c3398159016a50fc08480470d16057422f8a22808f2dd4102939925f2011c440410984be000414b82a90359014e1cd825f029a0c24029829d00021a6c222862308da129c0db8108894f088ca0b89070f3511b634d844504be0c2487c84df035b06b4084c15102110e6e28b814d80de00041498329029907ee03683a307364cb487f8296829b4c7410d8219021216d4029825f029a009461881fb01a604c402241fb8436086498e814d004a0554029800104be04242da829d0d3607ec20b85070a3a1fac0198333069107ee27086591f3d04c60ae8439040a0a62037c25f01aa1184120405384be000403780b50cee086c10c8109052616d4031806902624c74183813f275a3db43f594cf029a00941a4846d00a504c6037800105260ca2037c06300d6097c000869b21f20c2409884a70652116c33d84df00de07ec2d28c9521cd129e12f806b00c604c425385168263097c18490f91e0204c4345430781fe1a2a14ec25f060e0a640a1829d040a0bb2183c13d05da097c09e830709a61fac1068ca889a704f41d084ed09a61272276c25f061243e40ae8065027a0c1c1d0832908b6288a269c67f0941129e22d8c92860f1184183449f8a5605da230c2091201117e06a945088b70b941738044805700f40158a9684fb3acc13e8fb488a72434269444f8aea20c2224c16106150fb62e883b317ea593c0b38c9887b31e243c59081242d017627f805d0c222e2452d427b9b8609ec6ea43c99912022c655425590063ea413e8fec82570954838812b20990f1e061804c8757408c760827920110e3e5008070827704ecaf043899dbe3ba42a08ed8802b1a5c00a42bb857629e21adc7a90f4e467441287a126ea2e121acc45317f5003e0078bfe867713642f786e90b610bce286850f17ed0b46196804c8577110c5f142878c4a3c12090c1211cbd0a0e897835b0736140a138c67b02b109a6a9592628463082c428824083e30c7c656804c83d715443b5854a83cb50b4aae861083bf173c1ac41d396d6289a0bec5a30461049e322892c823f1eb4138411191ce5932072c2130d79030e7618279201502de17981d30a0502be313883c809b00b48108079022100b605b811f1eea0394273804d1e0601e4757811d005600f4143817d1e7e404c81380af24d640740389025024e077c19886e30dca3fc43c186fb088e050c1b7901904de0e7401694ad1f6240a4102833b01860f0c6f041df823e3dd40268f0302fa3cfc057901d204e0e0c1c4901b122e4062093c1e903ea07bc7e18ff112223ec208fc0b709fa409a05bc0b712063dd205bc0791d5e40942239019073a5082057c04d2a3e0a1a03cc0af02ba3cfc0268f03030601e2057c04d1e063dd40578127204201347818f75023e00f4073902502c6378405b82872a3e49ac80e8071071a0f0c1988ff1280227647d841279eea013478180af024e40641ce902703be04f40b1845b0b8a127481380e7009a118426a85b701020a1a093cf75009a3c0c093902703be13ec80e9025077e0e247ba80e5009a3c0c08f803d1af637840bb85c500020a1c935807106623fc41418091205207dc85d41df8f3604f47ba902509da521c80e412782c602be0be8f3e809b01348134079a7123942026c1e5009a3fc40ef8f3f05a213f42318aab292e3abc093923f20360104a4e901d03d601e40578de083d73fc40f581f503f207c47e18fd3205209a47d8407980f2259c80c41df83ca527c0ae81de8223044475741ff857607fc1f6801f03b507967ba82d1293e3cfc0268ff102fe525c7288019230e0cc4038404d809a0792168c04d2966077a0f2d3ab20250136026846303bf3abc810811188864092072c0b7016237849eb8e50809b04c407284691af604442229108805b0e7402683ab0059013694184fb203a0e3c1c190292036117ca63402d9e060b4422881431d5e00b41ce83c7009a3dd40ef83c903ca07bc0228fd3019a05ea1e4cf03023a2cb415095c3050d01360a1804c878f050c1ce804d02e90eae1ce949f08c6127c0ba846300b50b461ce82d1027a1272168c39d093e3dd40ef927d1d5e06bc7f8920d05a223a20efc0bf016e02c480e8de11ca20f4c0ef42918a4e0dc2134c1a504d20a447f89529202509a614f82031af603ac134429185aa006401083a928f504a6094802b071a2a6a13ac4c509a23202103c2070a5a54549ef42318b5601f2030c1fd00c108761628322806f08c4083836d006d07ce2628533236106066e38dbb030237420e2c0a10472) (ReplayFast.packedGroup 6 0x26dc0c883491409022e52d8749140d003e6aa8181081e0174922869d0342022c007808d2bfe06c20d0c181081e0fd402e924504f607cc0d08b8112a22e3a0d0d24500ba0604207827b2aba06844f141f3970a2f040f98b9284f7060420783f500ba491413d8191140e07cc50c427b8302103c9228191248a55746aa805d0b2a26dc0d0c4c5103506066aa924500ba128c13d805d1aaa49140d083f514de060416089f30322197421486910abe569c3f287e30f5a1ebc08f914718e646c456c42c1a26e0c345b2805c852f128c13dc3c914b60a5c4f841a1aaba0684262827b209506861fa800f03420aee52d8b830b2a2ba213dc3530321068600783591646281a0cfc2bb14f2312c82341818116064202ec05d248a35540c0831b0b322fd451b819f16062c2c4db8bb31609067e0c88a3b05ba14dc51a418180ba27a402e8a3700ba355451d8595137903962e48c18818704f4543405da48a355402e85c9000e0394933956926e216a40a680b72a3e030c283884302270ee42da862f0552125411181d72a8e1adc087853b004902de284850314d230740a080b681cb135402e8bf50b92067c07282f51aaa491415983190226557420b84ff0342299c160816524d20f540c083c512f506060c086150736377c03481c704f50f563a386150736402c0348331048201c219fcffd078a377a160c4ff0b922fd40d08d55193205cc912910914e506860b383cd1931044e26a82f50632172492281130a162d340598c1882272fd42e4816102da0cfc64c405d833e044c06184d509fe0172061d26702c2200202ec2f5063249140728d55034205840ae815f100213f4405804d06c650b4626806d22662ca4b0d80c3078601720d0c2f506324914160816d03421abc2d084bb17ca202a0d0c62d067e12ea089c19f248a0bd40d083d528a605cc18c93d70226142cb3589ed2b3600645d64113834205cc9eb945305ea14ac3ec8019022629ca1ead245033e0bd40d083db09aa0c641f09245033e0bd407282b303420f6c26a83ed028e30ec0bd830d1aaa0f521f8c06d00ca10721f6c319028e0f8461d817b061a27c4128861318f10f861f0850a87d31d4c6ee8ffa87c359ac5a7888102ce202a1edc2b312dd06860d0926702ca20020d0cd552212491417a84d506320684af082c1124e05bc19f922514e50cfe19f880a834304f420940e59aaa271c17a8d55248a0acc4db81a107b62fd41868191136a26e428685c301ca265a1edcd5513890bd61f682b30ba20ecc64c8147226e0c341de8d55248a0bd44e3808f13890bd617a83d5811e193c4f942f594b6165416e8829114d067e0cf82c1061a514c6aa92450566064428689cb13ee28b453184270cc216ec4d842c18d664d3435a419f833e3554159829b028e27dc1a989cb0a52298c9bd874f23ba4444a0e90b90aa6297c52c85c90bd2075c30488a30c150a6e9228190833f355415992450d3a0a6c5e18b1b17fe1744a2783b3033e318c64c8661090a21a214dcd55248a0a6c57691370ba2513c1d989c715fe3264330848502ce17c41f0855b16490a6e1598a0b13ee1744a2783b314c628b464c8661084e051c49b8bb685030d8ca9081e48477090c36a8070842f266c0e5c24307d106cea2984d50536072a0d0c1910a7e023e0c88a6f0c86157c14082c1282a2c8c1f885371046207c11e823b05ba477484d89b5106a14840478717042e06cc0d082f4879f190c3238b1687374dbca59817286933be489642ef85de1db47c084431d190d1e8dc86be868b0834a66407580ea014200aca6903c6172400a4307869a0aa20edd45b0a15045e08b811900d2008400f81db03d50c161b680a11ca9034e1288a84805b00b426b80d2860318cc95341a78406069a14dc63b04ce03cc14d42ef8eda11042238e8e85531354115861b064a40f2049ca6305b62782016c4d505de142426a809322561684ab4945302a608ac0ae8161055200b435a8cad04420a22177c0930bde1354a2782ef032e1404879847685df44ac91284d501262eea154c4d52ad210b49f084772a06140a049c5ef09aa513ca298093223a14148bc429d83a601c214bc5951389072e33d81ca851b0c4432086930b0e42f48e741fb82960c442cb880d239e162c0fd421b8aba4a720fdc5892141070618b815d036906de0318100836b097c14441ad94b627c412989da83470e34a9140ad800202b20b8c3db29850536a1791c50c1504760c8808b14750426073828c81d713645ed40e388061aa2009c65d09ce10a4071952b0c8a068c33484530025034e01a8506814b0a5c106883081230244052402b823a00aa048c0d3180e097c023861100021a6c075829902860244a9a40eb827a54d409e849d0a321422069c0a5008e097c000869b01a603ac28c8bc50f3503ae06984970149034e052825f008e1424230825f0d36000428c80b3969e0902052c04700bf142c274879a808f017c0298047053a0f5428384e5036a2162037c0b3154d017e12f806f082a0da4230813106121fac02f8ca880df034ca0b90cf060d014e05280530cea19c4319825f002e011c14e80eb0212039c09a86c528b643e4a3c85b5043601bc3f58025069255749e3844e826b141c024410980a619d412f829916ea029400b888081d7014c33a80a504be17ac00b869b0612168c03787eb0cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x4451f9245140e290c5148191254a2862027c00d1aaa002402e8a3f0f3649145fa8281092e2bec0c9804f160d01766aa89c700ba272c4dc8a6b136d022ea9584cb25cd00366aa800d14b600444e2400d85663554045808d0166003456c808f15ad02ce5c28b93011f16fc0e2899a811b0024521801115b5022e9228d550116064404689c713721efc4db408d94de00441f589ac811735540048a4500222462034c3f901c627e41ff8a0480c30044531405d8012290c00889be80430c4484d916b22d21864353400f8806064c007401580121e6a008c009001a1e6a007c4c121664992006c0092a560034137800902f2595c9fd400d83260b740048f6f25fa54ac80340098042003c9228d552aa20054038801114b60f3c02e823b15c60024a6b936503a619844f880d3135500260079551002208ec00483f50042166c8c789f1142e00344d5405d8042004402e859b231e06b202ec00f1aaa004401094d7248a0054038955105d20f046b8823b03a610ac52d8ae305d20f3c4ed83c1049e35b439f402f827a5492008cd55001e554400386270b9217ac00484170d2a103c03e918f22ee13fc0088c9b018e005433f802f0c5e49143fc841517ea49c402e806119820ad40b9855d0aa10186124861680bb5284100857c802b00240078d552aa21a5406a82430b922fd42f580071936103c8c786270c5e119c03e917709fe00449388f6d059d002600a8243002a003c92285c917ea19fc2f5853d0416017400483690166142a02ec57d22fa0e7c285804f82d6067a00ac021001e49146aa801500e2296c027913700ba2e8c1f18b3f00da44cc1cf83930a16071c9db8ae302d64614648405d94b601c40b681670a12142c26c8b4d27ae445457182dd1e7639240bf8f6e809f003c00a8071009e1b24010800f248a3554aa88ae314b60b740c8835300ba131411d405da016412c89993a92a65013e007801500e21b24405802114b649146aa8ae305ba2cbc80590030786377a010d2451aaa0174045819509fe023c0b58169020244dc01083611016013c51e8070809f022c047816b226e01a402e84ff001e35540b49245032a04040108361101627ec0cb80610032029c0ae86b5011a17bc273824b121201b41228377056221745a4905b009e39fa047c5ef048601840cf800f00e24914030808b00ba13fc2f7846b011e2dcc5bf844317e5023e1cf951a811b17bc8848ae1048601c40cf81d31496055c1a5848514b9022e03480610bde3554285808d2212022c3b890770191022e007806100d2142c046808f1aaa4424922955100e2022c2e885990016030c0b980ed02b503261cd80c387a6067a047c063019e0e6a046c061001e142c02e85ef248a3554046806700c6033c0648c3f14e6269caf084a502f60c6c10d408d8bde0c3c030800f0a1601742f792452aa2022c89b8599081602340b28b190aba086c1af951b094a41cc82784471d8d022e030850b0bde35543ec83f1083a0bc4045408d80c2142c92285d100160af4539408b80c2003c2859245072a0e8c9db84a51441017600792cd0bde4914121805c80d3003c03092451aaa1364075867308f218b4884847508d6067a030c00f0bde491401a84d904864b3402ec07107a21f3a017c4fb001e54945a787d9286e00ba006c14b0019003e045924500d244dc5fa86b50d66166c313808f0632003c2498061140a28f4038952d00b9018600780691aaa02342e2405d89fa01842a582b120e9003e02e8069226e023c214808b063249146aa8bf5001e1a4428585030186067c0ae894f06b20aec997833b1042047432e811f136d030e1b1806d2c361b24038408f80d249146aa8bf5009a1acc31386b50b42166c89b800f011e202c0b8966b06c650b42a4850b00da44ccb0d838f03222a342528a52811f01a49229137001e02340b48197013200741b0808f09fa067a047d07120ca0efc826408d80d2003c6aa850b011a4ea40668a22811b44dc061888080d301a4007808d0a1612040458d5500ba023c32e86bf10421ebc84492c9136d023e007808d0a164914034966b03023554007808d0a16023c88a8069248a059c9e180e526ba296c46b8b6881cb2a0c072408f801e0234285924500d259ac0478167024e06064058a06824f023c0b3800f011a142c92280692cd6120418d830d1aaa049c045805d10162d944db8b790bc616ba047c00f011a14242858b4d08c601940548a7280d3003c04685090a160c6c6aa92450ba249340058b3f02ce025c0478b4d014e118c2858b4d00d218bc3138181064e00cc16682e8830330540fe8c9308b9023e007808d0a162cfc04b8241011a023c007850b167e059c18d805d248a03949ae8180811f49142e8800b001e0234284850b00ba128c04785f102ce025c27280a71795023e18d830d01163554922808f01161974007808d0a16120418d830d1aaa01749ba88210f5e2d948448ade811b0c6c186808b001e355402e924502c205b404685d10be20f7c1f18ba30762532c036961b0302023c14b418194b612a40a589f2811b063418d830d0116355402e808d06b6047484189b6823b2e14b008bd6811b05b4045800f00ba49140468281101502363a492d314b5022e6aa805d0946491408e400f8116003c18d8bf50b61022e02e800f063616645fa808b0cba4b2432e8d55248a) (ReplayFast.packedGroup 6 0x12e16386750ce64e2c36281e1027219c418780351e423d6c04a81831cfa012c281430fa2ea276a019d47524d600ca163c6750c6a04ac33982c70617119406f42c78616078431a82c709fe03441218241041613242248302858f0b1c211430b8cea19cc1858033271618d4095830f1fea0c6e29a8020861f07045de430b8c6a04ac33a867305d25164509830983824ce2163c16125fd0ae606f938b17790a8e31b8a2283f70ae484441e18f3607840fd8483027107ee83686c5206d0786339849683670c5c04841398ce619c433a89d31452046e16d89d3144a26840e68a0d0142046c7e081e11c9104ae96a8f950615048e18a89ba806f07342f08036820b064ca3640e983660aa205dd43d054502d600082152b0253aa03ccf1d20aa41a202ac055032e42da02ac16902d605749f88055076a13f4074805b0a020f8c09c8b4d093a0b1c1d280b500f2202c4fd8427024602ec0824123806a13f40c6867522ee04aa082d399201902ee28084fd065601c4885873917a2055c5bc81fb17ad02d600094072c62097caad85a30a6202d202ac05b27e2140427e813902d6057424e82c7074a52cc1f18079101627ec5058055024641946f78f5b1e4241d482c80bb297a092c414810518921bba02ac3110dae278c02a89fc81d305ac0ae93f10a0213f409c80790202016c074849d054a0e945a68309099209041f1807120ca41d42f9880b14090a06140830e8633131c2688bec85f30e940a1804485eb0c5cae042d382ce0d3a14bc29713cd096e25782c8819713340654007800e096a095c007025509d60038274859b001c24741d9800e0762160c00710650aee003847c8567001c36942b1800e2ee2116c00704590ab60038c2e854b001c656429d800e1cea14dc00728150a5e00393ba8503001c918427b800e488a136c00711d5099e0038b5c84ab001c5a84251800e2bd2127c00714c1092e0038c0e8493001c6234245800e2f3210dc0071915083e0038c548403001c64041fd800e31a20f9c007188507c60038ac083bf001c60941c7800e29920e2c0071791070e0038c2a8363001c65841ad800e2b4a0d0c00715f9061e0038b088303001c4e44171800e2c820abc00717b1053e0038b388267001c5754127800e3012091c007123d047e0038a08823b001c4d74109800e28aa075c0071435039600389f481c7001c5fe40e1800e187a069c05706a20a9418583b7077209b401240cf800e28e2065c0072b45032600393a2818f099c3b240c3818619fc12180070cfe04ca061c9a50cfe136411d84c720e102f6186821e81671b3c36685a92a75029612a8a7081371c2400085cf03be522c091408f881e17ac98c820b0bed023633a8b3c80d30ab41c2406182ee05ec5d2810880bb495c9c4850a80a7026c82b874707ce13fc831402180c2276c010805d13c10086003805313a6008403489d700c2276c4ee848513be13444e784c713aa12ac1a584270c9645c4414882105ba0b7c3c587950f5e26cc226932514ea3f3c15f836f070e273437d80e10f0a274432a856880bb001c010806913ae014c4ef84d1098e273cb1489d480a7001c4ef802100d2275c15484c713a900864e88999000e277c02989e122c6207c8b5802126a6273418683151366087c99e81c313a9014e03489d700a6275426b907080a7001c02989cd13be0c444ee95ef06f5014e00389df00ba014c046804d062a26cc0e0809080a7001c02e85eb00d2275c4ef808d280e013418a89b30122097cb188053032a065c26483e506e20292046c31713662774174852e811705541da406980d226644e880a103263e749c48e7a80d3001c26689de80c317bc02ec9db0396266201ec00703e10056003831e8023001c183822b03e1003e2ce959a8013090c0654007801e001c00490e90b321e6c00889c7146e28644f983ad097e1f9a008c007001200444de84571369003e0078015140e28140088375136d005602e800700121e6c00a8375007a28dc05e829a807b132c0038009002254acb2d89bc802b003c0038009146a296c034879e801f003c0088007002a28dc50c84bf07fe1b72007c061000e00244de89bf085200f400789b6807b018400489bf000e26f401e8b611371018600390e9063a4f9c25685b9002a01843e28b63146d01862f7800713fa1b2423d89f880bb00243cd805d00c20be43d386d92ce6286400483a680c301740038009145e28dc008865d137a43a404589fc80bb017403089ca80bb001c51d8009148e12fc21490e9141649248b387b1074e298a027c243053901060ac8147121d00f687489c6801b010401e8458800f00243cd800d009e355400389c703262c444dd848716220ecc2e88009092e44dc4b88c98800f00340278b11076617441598d55002227cc50c8a290d26094402e83850bd6001c64d820f226e491464c814d0c5e18fc8718977084e1d9c0b381910222053c1b5874d162a295419e953913b9017600882b313e6064c52d87d11359013e0048d55009e00444df804f1aaa00440068009193a051c0c989b900ba4dd4412870b2192265a02ec0111aaa272a027ca631aaa271c159804f17260b4c549404f8012290c0c98d55138e003464e81470566458c40f882521361c2c9bd81870142266a006c00d009e017400480111486298c5038a190bc6132c1c0405d8012)) (q (ReplayFast.packedGroup 6 0xb7419a80030eb245ac14d9382802728dc00989a3000e0c844f48213141e000c346803d0476151c33f8425143e19841468621004a27f43b48a8b2115009633f85eb081e023c98c85f704822d3c11840138042004c4de8a37006228bc01e823b006e17ac0128a1e80630b5c00191a4804b198c326800326e610040fd87410e8a27f4243875b100e172c6468a2e8027008400989e904a628da009c003062e0132001c30d0026026c01280030ff628dc12f8031000e0c8401b89a30042283c041840d143d00c604d8003146e004c51d865d0c821fec12f8025061a00c402381b3032e01044d1963110ae057409888210d1609043d782d5211a1842018c09b0476000e1fe800300622872034c1b300a7070499e403180060094009831501b200dc4dc8a19141a005c92d89f880070ff401280130d360c541868031006e272c000825f098e581c3eb8a0b0b7216f452f9071008e06cc001851d287a53240298e7a806f19fc06c403187fa0094009831500d200c44e389cb24b603640038321136e17ac2e5899711a6008429a80f68063004c12f83fd004a026c0188007025626c4272915e80630ff40348025002602f45318321006226b4010803714a902f6009825f07fa01a4012809b061a496c05e83211362020c27280a1098e39da05ec02105b602f42728107045d02f612f80d9002e020c07b899c80d300940098a2d1452048c00383210062046c01040258f360094267809b0326581c51b8043a61a205c36c952b09e50096012809b13fa27fc0828a06804b004c05e809b004a005c09c8243001208ec01080710cc60b6c3e48bb4804b026c14d80248083011c0f1402580261a6c05e809b183e01a422284250cf6097c000830d004a28dc0208a62804b004c05e825f0002026c34d830d183e114403482a10cf61114149846d02b210bc21881af02a200940cd81bb034a06440218fcb14f6158c2ab81d10e3e1dbc1b990570a3a41c2034c30d267a07040488f9d00d254740cc40bd81360c544e3829d020a26f204dc0bd002501a65ca8f9c802701a49c88311061a27dc00989f10b7a192c0d889eb038a0c1c4f3866722e24cd441084d10f2a278c04d8021264e4e8204dc09b032206144f941c58622004c4f8864b00d227dc2eb85bd044a13da0d8c311002627c403489f701b72f1c61a401380d20c444fb939101b6279c00989eb060e27cc21f84f6802701a418889f70026278c32581ed13c9004e18880db0362279c0349391038a27ac009834d065240ea009c31101b606c42f7883f00d227dc41d84f700264e820e2c31101b606c403489f7124613dc4f98429211d06c626684c709a227ac4f4892313c5036e3258069062227dc9c8830d0dae27a40d889eb01b613444f989e309560d2c8b88aef104200843c587af04ba02ca06dc31100d227dc36b89e9036227ac333864b272200044f980db13c612ac1a583d90efd036e587870f1026036c0c841b180d20c444fb84ef274101a6188806913d6064c0d889e3099e2c3c0e28817050a279a0d8c1b10b960c4403489eb03264e44000830d0c9613340e289e724fe4df44f487b50f660ecc3c5879522d61f5424d86a3069600845ee896928ee1c241e541c5862201a44f5819303624e440e284f728da4e820e2c34d0a4506c60d8831113e101a600381b1062227c42f5867f13ce07144f1808f00d251ac98c89f313d2154c15386c513ca0eb42ef928f13dd071618881b113e209dcb0389e8836317bc188821682ef1844148860e814f5864053411782d205b462840b3890a5694213872f089902568a3916b04e5001e39b80950bd647b490780070fb63e549c48b8c812b02540e691a70e6e06c4059811718a62a9463e89db06da028490794af038a4e2427f8176838b07141cb81da838b39a47c487db1f2a2e1a0d8c095039a02cc6134095839a025439b91a7039a06c4263903a836307cc0fe81f1036207141d68c4f24aa58ca0bbc59b154a309c0bb80a121821fdc72d8e571ca60efc5f5417798a62a94613830518f902b60b98177015a04020e6c0b304860732003c737057240ec18580b30c6a05840ae8289000e176a059c4d701650736038823b0502144c52441c9abc205ea09cc32101b24e040aa8243050208ec0388bb5098640ea06cc281012a16f4045824304761f5c5248070812b030c025808b012a03641908265270204ac79481c9027207345488aa50a862ae20e6d2ad142d04e61218a9d1836074c71e40d9811602544ed80d9022f314c5528c27006e31f206cc9db012a0a0408b8a91153a2ae4903854306da03643d14117898e276c08b8c1b1872041c0e68139062e03bc58f8eec822f131c4ed866d01421e0408b825f062e03bc58f8083105a31940e68e38822f2c7401b8af8812b012c2f69365022e00c404a4139983623345784095839e013a018c5ed26ca012c045869700020c5c2db956316de07ac28f92430061012e339867503c20b1c362804b0a0e4c1428486c30afd012e02582c70cea19cc9c586c503c204e43388247082a14041be8094848f0b1c33a86730d8a0784338830f28ea070417482470a050c3e0f0819700960b1c36286750ce219cc0f1963105d2140c9c48247872e1ce4565900c83c7078c12384c880970b1c02586750d8a078404581c105d240340039070839f0ba44ed83c1039d) (q (ReplayFast.packedGroup 6 0x1c404a8de3017200a402c830d0cb23df40049037027e433c62c80c52066045472f806f0dde1bac37986ed0dea1e1c81e809b0242028409481a31d662a6478540a19b0607bc0fb81e91f6a40fc7e2829f0a8a4fbc0d5851c81370e3403880b90052028c11c82351676101c0d181ff07863c7a04ac059061a19647be8009206e05a47598443207501662488ff480af19843378b3680a7284ca4f80de809f035457940098012081497e84fd0282013c1b4839d1905002697e850100ae124c0298059032e0da422d820d0c22030c01e822b050216c411d843f0011014e97e849300b21404154834505d2025404d80c300a60c9204dc00706122db481d82cd098e106202bc09b01420abc0a08057169a0bc202bd2fd032e173402b40a1a5fa13f481e409b82822d2a04ac3450c21024e79e8eff03063932047c0e302ae049c402824a81074684308405788b60b9412083a1073a2ec4603807110161b22027c20518c1011e158879a80870584026404184fa013201bc301286100c61fb905e804b08c4a3540238642001a009c01300461a64001864b00624f2c4718c7f087a00dc0128a471416297cb27804d27ae059c02190a5190a29cc3168633001d0096001801300624f2c471864b006e10f40128a0513f6199c8b88427140e208457784850f2a008422a867914060db44fc4025800600c400993cb0c961a9401b8047213220843d7878b103e161421e868d004a051c0aa874b13ce27c433384272c9e12ac3f889f302ce0d2c126882901660102012c0030062004c9e588e30c961a942c180372132209c3ae88210f5e208c3be87270b12162c21e804f109621245068a291342197413f8024809f004c02390a5086a18cc212862d000600c49e58c7f0c961a942c180372132209c3ae88210f5e1e5440f85850b7210f4908868d0cce04b43f8804f2c9e12ac1aa90c10106015c2b694f28107199c319862d0f5e1e5450c8aef105212148a493250b5e008416a80f9020626e406380b480af015c7e787cb14a9015e207855329d6221c308404f8f5e1e5450b8a5b105212147e782df229229d42d7865501ba03ec1b386fd0ad1011e0018031087500de008879a8063004c011881710321b643ae8031006e064c266937d145a064c00980230006011c0268015066a0d340494047a81e282c8588a1c806f00c400980230006291c0268037060e08ac00a4037800600c40098023148e013443c88130f2a20543e08a2d143a00dc02383f509f613fc02b84d11416103c52f85bd0bb217e42fa81f7047a020c047819f02ca013c49f408fa1820f4c945885d031e42ec1c8838720a5020e5168103264a298a02bca4709f628b4835804f890a298a023c013004600c440988150f9a000c0268037008e142c3258795145a2874240865514b21ebc53186db004219e42d84047943a28b40cb819502d605840b684fd033e430402384d114164294b25964f27da18cc2e78a5f03220fec652854914b1011e8318c4520ae029c1f38e7a806f004c01180310006013434c907109a2282c96894710c5a18cc0b085090a0e3e7ca8f800f2c2900c640690810026458c8b8803114220044506403190321d7440b86d9101a1c1c84088130f16192c0018193099a1ab49979355006e0cd419b848d09121afc06081f50c3a08fc399872b00621cb201bc193099a13d2009c013006e28ec02380370c96004c51d884f10a6005c273800311c61a9421e858b0b06162451b92bf0cba1aec41188210e4e1df43d7827f141e268c012d3150142084411a8237004a0fca023c80d2102458c5074043881e065c0ca816d27da0f9201bc01307fa000cb1f40178026005c52383fd145d005e009819300060a6c00b8853109e28ec06d93690d5a4f2c24684890db2203440c84f521021d749aa8335066e07d439e40178006025440f8193279651b44069167210e163c3608a628027005c0094031aa4600ec0c4401380261e6c0c9803128da2862018c0030f22004a00bc013002e036400180310b7a072c3ef899e806327c450b89731355005e33f80130006005c506864b098e492c4fc840f0bee28642a984850cc231ea00bc0170026000c26387df240e162c3d385d5102e4e0c4f94017802619fc00380030642008401889a1158619bc4ce8781002e265a018c0130bd6000c05085e7248e0fd43ef858b0b7257d45aa4025870646f2009c013004700c401280230006064c01b842d09b60d34968804313c6133c8a788190eba010419a404380860c4c3d980cb0b022674858899e8087265c4db84cf051626e2020c9b505ba27ca01bc02303260094001803725c6279a01bc0230c9613349f58b9c8063008c01b91df004a0c8c0108023006e00944b6938b22ba00c201bc037031a0084011800325c6136c0128031004500de0118193099a3e72018c9e7075e28a2012c02300060afc01281931372203c4db940f25c626ea012c155004a0c8406940258c9a05540118003004216443ad87590e8245ac9b9925f0d4a015c01285eb0c0e08a44fd4025a68a2c4402740238046022c3cd40238f360bac26b8277076a008c96689a51f2a0dfc012899f13421ca44d440258396285c5298809144d004e11d8013004a27a451b952b0c8228bc14d8b9c804b009451b8013145e064c00b89fd045a010a012ca37002628bc0c98003137a) (ReplayFast.packedGroup 6 0xbc60a80e101f6009c191402f82ce036409c82a300f50086005800510de058c003816508fe02240d58b190d2e036430680d306ba13ec07380810186526c09e86c5005e066caa58101174a01842a38021051e0b441f4402193f623e41c48107004100be00584fb017a035c0518a228053061424e400b81ee0c8c003400581b2001401b80c309ae02340058507169e0ed4982956905061424934802f131e06f42238bbe8017036400294310c6618d4313808d076a05740b082890116135c003869706360a942d38fee800b00a401c80432792002c0b084db15c253940ae803101b2011c00286cb0c6a012a023c0290072002c0b080310962020c0f040438052002c01c816102a653940ae84b109b6036402f80430a8e0a641d482950c6a09843bc804702ee516c5cf844a808700c4152800b008600a202fc637219d011e0a08778805300e400584db0132036402f951f0052483c18540298072002c02384db096200c434b86c5005219ac00a40298016026402f951f008e05943a3802908861cc2041c5470645011e04c803909b6002c25880310f36011c2a380ef00be547c1918287069e000c158404783c200c60aa800b8072002c15f808309b60264081879b063600c4076938b146100c69c492570d3d002e01c84db01b2002c907803127164e245de40318f360364907803909b603b424c8b8c8017002c01c84db0f3600c4266819300064d4c40b86d909ea329c2794031814200e436280990072136c0238083200e1e6c25d906b04b6021415680ed05ba112c12880310265028601c86c501321e6c01c862d09b61a5c09f879b00f218c40cc400b8072136c041869701aa073c05090a50c5a18ec31980f90f3603b419194e52aaa18c41678b670352002c09081dc8107052406c920f056a19d404c879b010604fe076925700bd020e06c813f18b24f2486794e50106019c31b81a506f215420ccc93f1e363d4c9c48d6480f3319c03c41498332073caea8b7527ba05220ccc0990f362dd49cc90cf083613a20a4c79b01db03b4219840481db29cc01c84db01da52cc04c817329b2064c17740ed813213a203cc48b17be0a2c54f403981ee00e403c81df01b20c8c076411b8ce207aa076c14920f22afc24c838a80f300e404c84b7097251c487e8435077251a43cd94c91822319c7a88f19030639ca025c28903c100e604c80d900f21b4483c8635009606fc076803902ba0a24152901081db1e6c0b082572a3e2902065c003056501e60fa815f037e05540a9811b03320584a72815d01da1e6c04c81f702f2433c97c854700ce4b3c8d78561052e032c03c41f783ea05540a9816102ba55a41d481e082370364a0b8c59023616d4a9d8b668237046c58941f5837e03b43cd809904ae495c1eb8bbf099a0ac20dfc0ed01ee4562076c09901b21a5c0a4842d0e0a597c07681f500ce018c8bc8959058a03840df834283eb03640a480990e0a10b4b2f879b0d2e2cc40fa815525e208720fac3b32596095a04cc497085a136c06c81490ce652940fa811b25fa07dc0fd81fd07720b2404c85c483fb53dc24b41fb892e446c17e8497085a0b2400a41f78452125a0fac49709b610b42da84b483e7005446041f1ab8a05ca0a0c001028103de33a80f683df48940c441ed84662d4c19795aa83d329dc27241e78632086c262824a83cb4d5415d41e382aa0c9a0f0c2a50099077e02580f6829f053c61d80bc83b7076ca8f82e9177600f4081815509c9076e28594ad0286460c05e40958bde0252041c08301290096012809483af078c04a417782ee02520e9c969012906ce0d9809480d301a404a41d18bde0a02046c08d012905360a68094816f02dc04a4113822602520e7c385012907360f280948397132404a41c5ac9e02520e0c3ef012906fe2b38094836319e404a41af87ca02520d5cc8f012906966518094834717ec04a419b8bfa02520ccd64d0129044608880948143028404a418fa9e602520c6cc1d0129062e1ee8094831329a404a4185980e02520bec851012905660eb809482af219404a415185da02520a7d557012905060c58094827712ac04a4139a6320252098cc85012904b69c6809482574c1c04a41298be20252091d5430129048664a80948237181c04a4115a8d60252082c2230129040e3f4809481fb169404a40fba876025207cd1ed012903de8bb809481c7181404a40df8c06025206ec6010129036e2ff809481b317ac04a40d58b960252069c5c7012903462078094818f105c04a40c5882a0252060c609012902f63088094804b009498c40bb89d6402a05cc161026102d6259885e8167055417a40a78b6605f2051c20d05f1028634b86848137173c0dd80ba812b004c1404091812a3e540488bba812b15fc048c2b7201901c6004804c80df19743338a2880b31e3481d4041829e077c29289fa8053328474a40098052442c004402980823df41968ff5005200046c18a1301fa40f2020c00902ba3acc81d80d10886079c81e40298082057401440419efa0cb47fa813b00530a947598009061a00a40208ff504f2000c0c04041861a00240149479000608240df8041030100a6119868b23221f4c0484009812a378c02c830d0cb23df40148197207a139c03880b9001240dc09f84ff207640cc1e187bb071a1bcc3c3840916da1104199902c8053)))) (q (q (ReplayFast.packedGroup 6 0xb647838e3f03da0bf4020407182ba0292025c04b04de0c6c2ed406d812a001c00b406987ea03ac06793090239019e23194f900710016009824f0aa6019c002402f802e1a6c06880d52c96087c0aa92ed27ae05b43168633005d015e02b801680cf4dd49cb836480cb191432989c680c30184067406398ee0112030d2d30059017e0a580e480bb0eb420f4059898a00d2022c1e50059007612e84950926116c022801d02de05a42308a2280af00e40954023a7ae0b4a002c0050045015600281e880a7001451d4051800a01a2027c0050e69012e0028328809300141924041800a0c9a01cc00509c900b600281c6802f001400b804909c600b415f834d064a00e49c4804102c201c2020c00509c653f45de847104b500e6002804909c6005c01682bf069a0c94920879a805b001400b804909c610b434c879b005a00e464e804b010a29cc231847109d2010458983cd021e02b2025c005002e53f401cc005005a012400b879b02aa054c19380ab00a60162016c017005a05540b081e0805b001400b8c9d089600b40b694fd00720edcae8818c805b00b40264049802e012402590fd000a012400b804b25fa3274028879a809705540a9816102ba057c5a2804d044e0a94130843907524bf40dd93c9033e04440e64049800a005c81e81e3000a012c5dd80170f3632740248b13026e095a024c005002e1e6c024804f193a012c5dd8055097a16842d4805704ae106c036824080af54d4a0d80c08093012c5dd8049026e061425040558d3218b4319842d0c71012e00280170d321e6c88581ef009632742bf84bd0c5a18cc216800f00a301e4836404b8f3649a4a8f8af2808f2efc0b08c1080730f8c01c40438c8a01bc3c7831b05b600041338255098a4a7c3e381910f46034c3e1404186360ba47b780bb200d00e64058034806f09141249601043500d6009811e80631314099402d800a0a9410f802d09220a74aaa91e0805b00b40bc82e909c2024481e402d89c24032015c1c5000d009e284949f0a1500360d0836d02e1001e009824f002600b4005802709aa01bc00986bf10421ebc3ca88230efa001c21384851052003484482df05c203ac3d78fcf0f2a29d41c39325090a109c57786450f16178c32a803103620104136802a8063218c093802b84c600ac370844d0f560d4c2b4402d801613540844029861a087c1524027800e008e00981c68037548405e400b8036002c4b7401b8016006c1139569032a45bc0aa80b30aca12dc25c862d0b52168405b8283020a51dc194814d03aa09aa005c01b032a089c003808b01860ed401a800b0a06057402682a504c210e405c81bb04b255740cf401d949e250c05e401b803603a4ab4912b044e1424283849501c2044c0dc81508037089c00d8509057a00745dd4021864a00b4003401d844e007cacd8506800b004c00281d1000d00160028017802e1e6c0758193049e09a4067400b876a135c0b08506800f002c011800703be030c00e8021033a195c8ac81190a1604c40b980190a5500860d9802305d20c6c171401d8046030c06c80a922160aac055806700ca018c00e811b0381001e003800b03be008c06180d9032a065c9c5938909fa13fc01281af03ae009c01b831b05d200c401080291d3900de18b81b48063030c005819703be13f401184ff03ae009c18d82e91d4a110c803402981c22f9417f4027a712008c9c5815d2c620c6c1748a3080433bdc72281831e71002e01081970186002c02a815d02d252cc0ca800501b2009c014803103ce12140cc403193f61344262820e805303440d78128804f00840cb800b02ba05a40ca80070646030c02a94b309ce001406c86970cea03dc27f805d035e038428f84210a8e0d0401380291cc239ac03a8db8805301dc0c18f131b8a014478640279e8e372470d80731e91002e0058021032a065c27e80d909fe06bc013802509fa065c0cf824100da0d8a013c021000e009c05e84ff0051009e06c81390042065c0ca818b285a009c0cf402981ee0c8a013c0c312be531405e402180160084013817327ae05d400386c50186001406c86970052045401880cd002a07c4053807d0002007403f80fd01a6142c007835d05b22d1c3cc4031822a02f42958015003a006421b866b14e500a634b80d9000e002c0108027005205cc9eb81750d8a030c00a80010062018c31c8a728063000409c807d01ba00be285800f14e500a60b9820b1505009e01080c3296629cc061910b24ae142c09e80288043002c002802702c60084285869702622c6405a800702ca11fc04380fd01861b1434b80611445009e00580c30042009c098800701b200bc5d28082805f07cc0a7801502f5009e003800b0d8a1a5c00280d90042142c06e86290262000431783bb018605f42858b19016a068c043815b01ce031419181db0c2d008601780210016009c0bd800509f621bc00386c501b21a5c0188177002a00042d6808101ae028c10a83228063005406f80010c5100be010800b004e05ec0618005163252d427d8147000e1b1406c8115017a03040f980d306ba2e9400080d90182034c9db8115061a001413d80c30d2e151c28a824d1016278c4fd82f305ee109c02b874f0e9a1f343f9864b011d009e010800b000e1b14002869702ce2b9427880f301ea0004002800709f6030ca4d886f0d8a) (ReplayFast.packedGroup 5 0x6e00b80d10035006600b81c527ae032400880212696032c2428286802b005c06a80d1287a00040d583e30b3e0ec40c680b7031208841cf820b06d204c40b9851900b5003e00b815f004e008a002c0170d3200440e290a502de05b43198b43001e04c2001c0150006005c1378015005a00a4002824f023a4dd432382dd0bca208c41386870efa1d742408069017a142c1198338802b09bc01e80170d36006400a8011043e00ac066801f02da09045a6850a8057005c04a802a803f01e400b4015802e09bc00c80152b8e460c002801f0b5206341e68125022a00d40f382dd067d007e00b80192b8e001400f803b006a045400b81ab009a2b740b68bd30a12019c285403b846600541de84d103ce00b416e865d068d007e00b826f002a571c8c1869b0096001406880c701b6038ca24803503ce119c32d815905ba0cfc13a900f1f8244143fa4019802e005400280bd01a200d403684d100c2079a00ac04b008e005415b903a802b011c1379109078e005c00c9257002a007c01d82fd20e213fc5cc403b8096005400c801f04ca0d5c025826f0ef651ec165867b007240e200fc01700823f547f983311ef213fc81c4019800a02f400ac017008e01cc00a8197003205ac120820316b50066023801500e601c42ac8046802b0064002804700e6012c137910b026a007c00a869b2b8e523c01f8f6b1f363e4471681f9025e1a0401d8f79058a21b403a809f013a2a4a01fc017003204d4023800504de442c00f80150096571ca47869b00e601dc7228e791ce238ac0fc86811cb60b0c1628e3910da00fc03a8c41017e39ac03cc0d101c6036c32d4075812a0e4403a4077812a011c0258005007605fc0588f391eae3d047a781f9025e1a041c882c510da01d62b5851b01c1005600a82a51c9a3cf40bf8f72803f006409a801f04de00f200fc04702aa012c002803908de19ec0c784690a7201cc03a80af003e08642394075808e01cc17e807502c6221c052407585fa011c02581550072043413781c8803f011c0aa804b007219ec132807304de0c0c0d381650ef50066023801908c641c200cc0472b3603c400c801f026e4dbca59807304de0e6c0f8952f012e429463594d100722fba039c26f2c79011e039804704de5722039c01700e601d483884ff0e8d01d600280bc80e709bc02393a90151011e039804704de4f5c9c480ab015205cc00c81b680e73e54023c747008e01d2038cba10149011e00b819500e613fc08280471822080c038407580e62e8400281cb00ea058417d4075809609bc052815d0126554c1524073802e0014039807509fe02f203ac073008e30440ae83aa80e7)) (q (ReplayFast.packedGroup 4 0x17cac94015804200d400f8045103e451c0678003030200540a39592802b005c00d80d1002a025c00e845b022e04c2011c003005a007c4e3821b006e10a4000805d00a2097c18b814704e1008603180ce803f007c029806f0d7e20843ca8013041e086c02b8485006a010c0d882010caa070a00fc013005a01bc02b803508521afc40f914700b2492200cc0210026033c00b801f092a004c00c8035005a01bc9644019802e007c0a18019027a008c10a812d01a2081c0e995c70311008e00b8003002604b42a9802d003e12544e381a104a253c47e74021802e007c09e8143092a006400584fb00da03540968055040e0854017803c803f004c0018181002e00640ca80ff05ce0514085825d0ae257cc384806b003e00e4283401f812a005c00381c50276034404d81671256429200cc095002e065400f802501fe008c15f800700320082011c017002600b40ca801f004a06cc09882c1006a076463b91628043025400b82bf0022001c0e280212696008c5a14025802e000c02782e90636271c012801126ea005c001864510421ebc1cc80130aa6061c09680312015009600189c70636013c41489ba803f000c240801f009e271c3228013262e06b200fc017032a04dc09e81430eaa01245c680331425006e00b80d10246006c1cf95b90049) (q (ReplayFast.packedGroup 2 0xafc020800500122ef2002c017012a001c0e280d10082013400780048007004c00b8003002a271c008802d034209449ba882910420c6c3ca81b1001a29d200ac01301d6000c00b8021006a011440f914710421ebc0118015003606b4032831b05d255047fa855302ae045200dc015008a207c8a380510582) (ReplayFast.packedGroup 0 0x12a005c00a800b0022006400381c507664f5ca7c80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31616 : (runProg 6 (evenMask 217) (s31616,get4 s31616 0) p31616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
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
  intro h15 h22 h31 h32 h42 h47 h64 h78 h86 h87 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31616 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R Z7719 u110 110),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R (R Z5132 u22 22) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2039,Z5698,Z2039,Z2039⟩,⟨Z2897,(R Z6908 u31 31),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z212 65),(R Z4206 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1313,(R Z5254 u87 87),Z1313,Z1313⟩,⟨Z2242,Z5830,Z2242,Z2242⟩,⟨Z3072,Z7037,Z3072,Z3072⟩⟩,⟨⟨(R Z490 u106 106),(R Z4470 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1487,Z5390,Z1487,Z1487⟩,⟨Z2498,Z6174,Z2498,Z2498⟩,⟨Z3424,(R Z7254 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z710 15),Z4696,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1822 4),Z5526,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2718 u124 124),(R (R (R Z6597 u31 31) u64 64) u128 128),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3690,Z7463,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R (R Z7762 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1132,(R (R Z5158 u22 22) u86 86),Z1132,Z1132⟩,⟨(R Z2081 u103 103),(R Z5724 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2927 57),Z6934,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4240 u87 87),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1341,(R Z5283 u87 87),Z1341,Z1341⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5850 u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3178,Z7123,Z3178,Z3178⟩⟩,⟨⟨(R u4 Z554 4),Z4506,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1592,Z5410,Z1592,Z1592⟩,⟨Z2582,Z6306,Z2582,Z2582⟩,⟨Z3536,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5064 u22 22) u86 86) u87 87),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1862 68),(R Z5556 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),(R Z6674 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3735,(R (R Z7488 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4136 u22 22) u86 86),Z7801,(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R Z5174 u22 22) u86 86),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u42 Z2147 42),(R (R Z5747 u103 103) u124 124),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2947 57),(R Z6979 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4286,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1381,(R Z5308 u87 87),Z1381,Z1381⟩,⟨Z2350,Z5982,Z2350,Z2350⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7167 u47 47) u110 110),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4598,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1694 65),(R Z5462 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z6386 u110 110),Z2635,Z2635⟩,⟨Z3575,(R (R Z7366 u31 31) u110 110),Z3575,Z3575⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5082 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1937,(R Z5574 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2758 53),Z6742,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3778,(R (R Z7587 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4168 u22 22) u86 86),(R (R Z7837 u47 47) u110 110),(R u68 Z167 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5190 u22 22) u86 86) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,(R Z5804 u124 124),Z2221,Z2221⟩,⟨(R u57 Z3002 57),(R Z7012 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4338,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u32 Z1413 32),Z5339,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6098 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3352,Z7195,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z681 78),Z4648,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1763 u106 106),Z5488,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2680,Z6494,Z2680,Z2680⟩,⟨Z3632,Z7418,Z3632,Z3632⟩⟩,⟨⟨(R Z968 u87 87),(R (R Z5101 u22 22) u86 86),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1975 u110 110),Z5678,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2819 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3826,(R (R Z7681 u64 64) u128 128),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R (R Z7727 u47 47) u110 110),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R Z5136 u22 22) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2056,(R Z5702 u124 124),Z2056,Z2056⟩,⟨(R Z2906 u128 128),(R Z6913 u110 110),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4212 u87 87) u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1327,(R (R Z5260 u87 87) u103 103),Z1327,Z1327⟩,⟨(R u42 Z2253 42),Z5834,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3076,Z7053,Z3076,Z3076⟩⟩,⟨⟨Z517,Z4482,Z517,Z517⟩,⟨Z1498,Z5395,Z1498,Z1498⟩,⟨(R (R Z2504 u110 110) u128 128),Z6214,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3462,(R (R Z7262 u31 31) u47 47),Z3462,Z3462⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z4712 u124 124),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u4 Z1831 4),Z5531,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3707,(R (R Z7473 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3903 u22 22) u86 86),(R (R Z7768 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1151 u31 31),(R (R (R Z5162 u22 22) u86 86) u124 124),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z5729 u103 103) u124 124),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2931 121),Z6940,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4248 u87 87),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1364 u31 31),(R Z5290 u87 87),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2319 u47 47),Z5858,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3182 u64 64),Z7131,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4528 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5416 u124 124),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2600,Z6326,Z2600,Z2600⟩,⟨Z3543,Z7299,Z3543,Z3543⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5068 u22 22) u86 86) u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1874 53),Z5560,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3741,(R Z7518 u110 110),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4153 u22 22) u86 86),(R (R Z7812 u47 47) u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5178 u22 22) u86 86),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u42 Z2157 42),(R (R Z5751 u103 103) u124 124),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2951 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4298,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1388,(R Z5312 u87 87),Z1388,Z1388⟩,⟨Z2356,Z6010,Z2356,Z2356⟩,⟨(R Z3258 u128 128),Z7176,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z613 15),Z4608,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1706,Z5475,Z1706,Z1706⟩,⟨Z2660,Z6418,Z2660,Z2660⟩,⟨Z3589,(R Z7384 u110 110),Z3589,Z3589⟩⟩,⟨⟨Z917,(R (R Z5086 u22 22) u86 86),Z917,Z917⟩,⟨Z1949,Z5582,Z1949,Z1949⟩,⟨(R u117 Z2781 117),(R Z6775 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3786,(R (R Z7622 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4174 u22 22) u86 86),(R (R Z7843 u47 47) u110 110),(R u68 Z171 68)⟩,⟨(R u121 Z1277 121),(R (R Z5211 u87 87) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z5812,Z2228,Z2228⟩,⟨(R u57 Z3012 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4358 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5359,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2465,Z6110,Z2465,Z2465⟩,⟨Z3359,Z7200,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z689 78),Z4660,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1771,Z5494,Z1771,Z1771⟩,⟨Z2689,Z6515,Z2689,Z2689⟩,⟨Z3642,(R (R Z7433 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5107 u22 22) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1990,Z5682,Z1990,Z1990⟩,⟨(R u117 Z2833 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3830,(R (R Z7687 u64 64) u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R (R Z7738 u31 31) u47 47),(R u65 Z24 65)⟩,⟨(R u53 Z1036 53),(R (R (R Z5141 u22 22) u86 86) u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2071,(R Z5706 u124 124),Z2071,Z2071⟩,⟨(R Z2910 u128 128),Z6921,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4224 u87 87),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1333,(R (R Z5264 u87 87) u103 103),Z1333,Z1333⟩,⟨Z2267,Z5838,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7078 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4496,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1504 32),Z5401,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6234,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3489,(R (R Z7277 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4724 u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u4 Z1838 4),(R Z5538 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),(R Z6642 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3716,(R Z7479 u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4125 u22 22) u86 86),(R (R (R Z7781 u31 31) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1155 u31 31),(R (R Z5166 u22 22) u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 Z2125 121),(R (R Z5735 u103 103) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4258,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1369,(R Z5296 u87 87),Z1369,Z1369⟩,⟨Z2334,Z5864,Z2334,Z2334⟩,⟨(R Z3206 u128 128),(R (R Z7141 u31 31) u110 110),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4542 u103 103) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1623 32),Z5429,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2607,Z6342,Z2607,Z2607⟩,⟨Z3559,(R Z7304 u47 47),Z3559,Z3559⟩⟩,⟨⟨Z879,(R (R (R Z5072 u22 22) u86 86) u87 87),Z879,Z879⟩,⟨(R u117 Z1903 117),Z5565,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),(R Z6702 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3758,(R (R Z7530 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4158 u22 22) u86 86),(R (R Z7822 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u57 Z1242 57),(R (R Z5182 u22 22) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z5791,Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4309,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1392,Z5323,Z1392,Z1392⟩,⟨(R u42 Z2365 42),Z6033,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3263,Z7182,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z633 78),Z4622,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u42 Z1726 42),Z5479,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2665,Z6442,Z2665,Z2665⟩,⟨Z3595,(R Z7389 u47 47),Z3595,Z3595⟩⟩,⟨⟨Z941,(R (R (R Z5091 u22 22) u86 86) u103 103),Z941,Z941⟩,⟨Z1962,(R Z5655 u103 103),Z1962,Z1962⟩,⟨(R u117 Z2787 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3792,(R (R Z7642 u64 64) u128 128),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4182 u22 22) u86 86),(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),Z175⟩,⟨Z1290,(R Z5218 u87 87),Z1290,Z1290⟩,⟨Z2234,Z5818,Z2234,Z2234⟩,⟨(R u121 Z3036 121),(R Z7027 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4378 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5369 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6130,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3378,(R Z7234 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z699 78),Z4670,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨Z2699,(R (R Z6531 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3671,(R Z7444 u31 31),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5111 u22 22) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2002 u47 47),Z5686,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2865,(R (R Z6883 u64 64) u128 128),Z2865,Z2865⟩,⟨Z3835,(R (R Z7696 u64 64) u128 128),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R (R Z7747 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z5145 u22 22) u86 86) u103 103) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2077 u103 103),(R Z5720 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2918 57),Z6926,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4232 u87 87),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1337,(R Z5277 u87 87),Z1337,Z1337⟩,⟨(R Z2290 u106 106),Z5845,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7091 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4502 u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1533,(R Z5405 u124 124),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6278 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3496,(R Z7284 u47 47),Z3496,Z3496⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5058 u22 22) u86 86) u87 87),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1854 68),Z5551,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),(R Z6658 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3722,(R (R Z7483 u47 47) u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4130 u22 22) u86 86),(R (R (R Z7791 u31 31) u47 47) u110 110),Z88⟩,⟨(R u32 Z1191 32),(R (R Z5170 u22 22) u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u42 Z2137 42),(R Z5743 u103 103),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u121 Z2943 121),(R Z6967 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4272 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1374,(R Z5303 u87 87),Z1374,Z1374⟩,⟨(R Z2345 u110 110),(R Z5872 u124 124),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3211,(R (R Z7157 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z583 68),(R Z4552 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5452,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2611,Z6362,Z2611,Z2611⟩,⟨Z3568,(R Z7349 u110 110),Z3568,Z3568⟩⟩,⟨⟨Z894,(R (R (R Z5077 u22 22) u86 86) u103 103),Z894,Z894⟩,⟨(R u117 Z1917 117),(R Z5569 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2753,(R Z6727 u110 110),Z2753,Z2753⟩,⟨Z3762,(R (R Z7556 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4163 u22 22) u86 86),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u57 Z1254 57),(R (R Z5186 u22 22) u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2215 u47 47),Z5798,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2981 121),(R Z7004 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4314,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1398,(R Z5329 u103 103),Z1398,Z1398⟩,⟨Z2433,Z6077,Z2433,Z2433⟩,⟨Z3337,Z7188,Z3337,Z3337⟩⟩,⟨⟨Z645,(R Z4638 u124 124),Z645,Z645⟩,⟨Z1750,Z5484,Z1750,Z1750⟩,⟨Z2670,(R Z6478 u110 110),Z2670,Z2670⟩,⟨Z3615,(R (R (R Z7394 u64 64) u110 110) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z958,(R (R Z5096 u22 22) u86 86),Z958,Z958⟩,⟨(R Z1971 u110 110),(R Z5661 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2809 53),Z6831,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3803,(R Z7663 u110 110),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4187 u22 22) u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1300,(R Z5228 u87 87),Z1300,Z1300⟩,⟨Z2238,Z5823,Z2238,Z2238⟩,⟨(R u121 Z3040 121),(R Z7032 u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z440,Z4396,Z440,Z440⟩,⟨(R Z1471 u31 31),Z5386,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2480 u64 64),Z6150,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3415,(R Z7245 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4680,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1814 u103 103),(R Z5521 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2714 u124 124),(R Z6558 u47 47),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3682,(R (R Z7457 u31 31) u110 110),Z3682,Z3682⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5127 u22 22) u86 86) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2033,Z5694,Z2033,Z2033⟩,⟨(R Z2883 u64 64),(R Z6897 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3854,Z7707,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R (R Z7722 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R (R Z5133 u22 22) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2044,(R Z5699 u124 124),Z2044,Z2044⟩,⟨Z2898,Z6909,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z213 65),(R Z4208 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1317,(R (R Z5255 u87 87) u124 124),Z1317,Z1317⟩,⟨(R u42 Z2243 42),Z5831,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3073 u64 64),Z7038,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z493,(R Z4472 u103 103),Z493,Z493⟩,⟨Z1495,Z5391,Z1495,Z1495⟩,⟨(R (R Z2501 u110 110) u128 128),Z6194,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3425,(R (R Z7256 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u15 Z716 15),(R Z4700 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1825 4),Z5528,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3691,(R Z7464 u110 110),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R (R Z7763 u47 47) u110 110),(R u65 Z33 65)⟩,⟨Z1135,(R (R Z5159 u22 22) u86 86),Z1135,Z1135⟩,⟨Z2082,(R Z5725 u103 103),Z2082,Z2082⟩,⟨(R u57 Z2928 57),(R Z6937 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z304,(R (R Z4242 u87 87) u124 124),Z304,Z304⟩,⟨Z1349,(R Z5285 u87 87),Z1349,Z1349⟩,⟨Z2295,Z5852,Z2295,Z2295⟩,⟨(R Z3179 u64 64),(R Z7124 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4508,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5412 u124 124),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2584,Z6310,Z2584,Z2584⟩,⟨Z3538,(R (R Z7292 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5065 u22 22) u86 86) u87 87),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1863 68),Z5557,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),(R Z6678 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3737,(R Z7508 u110 110),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4142 u22 22) u86 86),(R (R Z7802 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z5175 u22 22) u86 86) u124 124),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R u42 Z2149 42),(R Z5748 u103 103),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2948 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4288,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1384,(R Z5309 u87 87),Z1384,Z1384⟩,⟨Z2351,Z5990,Z2351,Z2351⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R (R Z7169 u64 64) u110 110) u128 128),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u68 Z592 68),Z4599,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),(R Z5463 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6394,Z2639,Z2639⟩,⟨Z3577,(R (R Z7367 u31 31) u47 47),Z3577,Z3577⟩⟩,⟨⟨Z914,(R (R Z5083 u22 22) u86 86),Z914,Z914⟩,⟨Z1939,Z5576,Z1939,Z1939⟩,⟨(R u53 Z2759 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3780,(R (R Z7596 u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4169 u22 22) u86 86),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u68 Z168 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5191 u22 22) u86 86) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z5806,Z2222,Z2222⟩,⟨(R u57 Z3003 57),(R Z7013 u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4346,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1418,(R Z5352 u103 103),Z1418,Z1418⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6100 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3353,Z7196,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z683 78),Z4652,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1764 u106 106),Z5490,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2681,Z6509,Z2681,Z2681⟩,⟨Z3633,(R (R Z7422 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z5103 u22 22) u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1976 u110 110),Z5679,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2820 53),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3827,(R Z7683 u110 110),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R (R (R Z7729 u64 64) u110 110) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R (R Z5137 u22 22) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2067,Z5703,Z2067,Z2067⟩,⟨(R Z2907 u128 128),(R Z6914 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z228,(R Z4218 u87 87),Z228,Z228⟩,⟨Z1328,(R (R Z5261 u87 87) u103 103),Z1328,Z1328⟩,⟨(R u42 Z2254 42),(R Z5835 u124 124),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3078 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z522,Z4484,Z522,Z522⟩,⟨Z1499,Z5396,Z1499,Z1499⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6218 u110 110),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3465,(R (R (R Z7264 u31 31) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4714,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u4 Z1834 4),(R Z5533 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z6630,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3710,(R Z7475 u110 110),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3914,(R (R Z7773 u31 31) u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1152,(R (R Z5163 u22 22) u86 86),Z1152,Z1152⟩,⟨(R u57 Z2095 57),(R Z5730 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),Z6941,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4250 u87 87),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R Z1366 u31 31),(R Z5292 u87 87),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2320,Z5859,Z2320,Z2320⟩,⟨Z3183,Z7132,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z563 4),(R Z4530 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1617 32),Z5417,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2601,Z6330,Z2601,Z2601⟩,⟨Z3547,Z7300,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5069 u22 22) u86 86) u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),Z5562,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R (R Z6690 u47 47) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3743,(R (R Z7521 u64 64) u128 128),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4155 u22 22) u86 86),(R (R (R Z7814 u64 64) u110 110) u128 128),(R u4 Z152 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5179 u22 22) u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u42 Z2159 42),(R Z5752 u103 103),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z6992 u31 31),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4302 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1389,(R Z5316 u103 103),Z1389,Z1389⟩,⟨(R u42 Z2359 42),(R Z6014 u110 110),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3259 u128 128),(R Z7179 u31 31),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4612 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨Z2661,Z6425,Z2661,Z2661⟩,⟨Z3591,Z7386,Z3591,Z3591⟩⟩,⟨⟨Z924,(R (R Z5087 u22 22) u86 86),Z924,Z924⟩,⟨Z1951,Z5583,Z1951,Z1951⟩,⟨(R u117 Z2782 117),Z6785,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3787,(R (R (R Z7629 u64 64) u110 110) u128 128),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4176 u22 22) u86 86),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),(R Z5213 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z5813,Z2230,Z2230⟩,⟨(R u57 Z3013 57),(R Z7023 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4361,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5361,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2467,Z6114,Z2467,Z2467⟩,⟨Z3372,(R (R Z7201 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z690 78),(R Z4662 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1777,Z5495,Z1777,Z1777⟩,⟨Z2692,(R Z6518 u110 110),Z2692,Z2692⟩,⟨Z3644,(R Z7440 u110 110),Z3644,Z3644⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5108 u22 22) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1998 u47 47),Z5683,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2834 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3831,Z7691,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R (R (R Z7740 u31 31) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5142 u22 22) u86 86) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2072,Z5707,Z2072,Z2072⟩,⟨(R Z2911 u128 128),(R Z6923 u31 31),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4226 u87 87),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1334,(R (R (R Z5265 u87 87) u103 103) u124 124),Z1334,Z1334⟩,⟨Z2273,Z5839,Z2273,Z2273⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7079 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4498,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1507,Z5402,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6246,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,(R Z7279 u110 110),Z3491,Z3491⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4730,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u68 Z1848 68),(R (R Z5539 u103 103) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z6646,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3718,(R Z7480 u47 47),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4126 u22 22) u86 86),(R (R (R Z7786 u31 31) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,(R (R Z5167 u22 22) u86 86),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z5736 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4260,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1370,(R Z5298 u87 87),Z1370,Z1370⟩,⟨Z2336,(R Z5866 u124 124),Z2336,Z2336⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R (R Z7144 u31 31) u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4544 u103 103) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5445,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2608,(R (R Z6346 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3560,(R (R Z7306 u64 64) u128 128),Z3560,Z3560⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5073 u22 22) u86 86),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1905 117),Z5566,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3759,(R (R Z7535 u31 31) u110 110),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4159 u22 22) u86 86),(R (R Z7826 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u57 Z1248 57),(R (R Z5183 u22 22) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z5792,Z2198,Z2198⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7001 u31 31),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4310,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1393,Z5325,Z1393,Z1393⟩,⟨(R Z2372 u14 14),Z6034,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3317,(R Z7184 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z634 78),Z4624,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u42 Z1729 42),Z5481,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2666,(R (R Z6446 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3596,(R (R Z7391 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨Z942,(R (R Z5093 u22 22) u86 86),Z942,Z942⟩,⟨Z1963,(R Z5658 u103 103),Z1963,Z1963⟩,⟨Z2806,Z6800,Z2806,Z2806⟩,⟨Z3797,(R (R Z7651 u64 64) u128 128),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4184 u22 22) u86 86),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u1 Z176 1)⟩,⟨Z1291,(R Z5220 u87 87),Z1291,Z1291⟩,⟨Z2235,Z5819,Z2235,Z2235⟩,⟨(R u121 Z3037 121),(R Z7028 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4380 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5370 u103 103) u124 124),Z1447,Z1447⟩,⟨(R (R Z2477 u47 47) u64 64),Z6142,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3380,(R Z7235 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4672,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1789,Z5504,Z1789,Z1789⟩,⟨Z2704,(R Z6534 u31 31),Z2704,Z2704⟩,⟨Z3674,(R Z7449 u110 110),Z3674,Z3674⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5112 u22 22) u86 86) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2003 u47 47),(R Z5690 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2878,Z6884,Z2878,Z2878⟩,⟨Z3837,(R (R Z7701 u31 31) u110 110),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R (R Z7753 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5146 u22 22) u86 86) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2078 u103 103),(R Z5721 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2920 57),(R Z6928 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,(R Z4234 u87 87),Z281,Z281⟩,⟨Z1338,(R Z5278 u87 87),Z1338,Z1338⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5847 u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z546,(R Z4503 u124 124),Z546,Z546⟩,⟨(R u78 Z1536 78),Z5407,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2560,Z6294,Z2560,Z2560⟩,⟨Z3498,(R (R Z7286 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z811,(R (R (R Z5059 u22 22) u86 86) u87 87),Z811,Z811⟩,⟨(R u68 Z1857 68),Z5552,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),(R Z6662 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3724,(R Z7484 u110 110),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4133 u22 22) u86 86),(R (R (R (R Z7793 u31 31) u64 64) u110 110) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1200 32),(R (R Z5171 u22 22) u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u42 Z2138 42),(R (R Z5744 u103 103) u124 124),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2944 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4280,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1375,(R (R Z5304 u87 87) u124 124),Z1375,Z1375⟩,⟨(R Z2346 u110 110),Z5954,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7159 u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4592,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),(R Z5457 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6374,Z2613,Z2613⟩,⟨Z3570,(R (R Z7352 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z899,(R (R Z5079 u22 22) u86 86),Z899,Z899⟩,⟨(R Z1919 u103 103),Z5570,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2754 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3763,(R (R (R Z7563 u64 64) u110 110) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4164 u22 22) u86 86),(R (R Z7832 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1256,(R (R (R Z5187 u22 22) u86 86) u124 124),Z1256,Z1256⟩,⟨Z2216,Z5800,Z2216,Z2216⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7005 u31 31) u110 110),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4322,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1401 32),Z5333,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2439,Z6078,Z2439,Z2439⟩,⟨Z3339,Z7190,Z3339,Z3339⟩⟩,⟨⟨(R Z651 u79 79),(R Z4639 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1760 u106 106),(R Z5485 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2671,Z6486,Z2671,Z2671⟩,⟨Z3616,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3616,Z3616⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z5098 u22 22) u86 86),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1972 u110 110),Z5672,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2810 53),Z6833,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3806,(R (R Z7666 u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4190 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1302,(R Z5233 u87 87),Z1302,Z1302⟩,⟨Z2239,Z5824,Z2239,Z2239⟩,⟨(R u121 Z3041 121),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4410 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1473 u31 31),(R Z5387 u124 124),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2485,(R Z6154 u110 110),Z2485,Z2485⟩,⟨Z3417,(R (R Z7247 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4683 u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1815,Z5523,Z1815,Z1815⟩,⟨Z2715,(R (R Z6568 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3683,(R (R Z7458 u31 31) u47 47),Z3683,Z3683⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5129 u22 22) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2034,(R Z5695 u124 124),Z2034,Z2034⟩,⟨Z2891,(R Z6898 u47 47),Z2891,Z2891⟩,⟨Z3858,(R Z7708 u110 110),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R Z7723 u110 110),(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),(R (R Z5134 u22 22) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2052,Z5700,Z2052,Z2052⟩,⟨Z2901,Z6910,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4210 u87 87) u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1320,(R Z5256 u87 87),Z1320,Z1320⟩,⟨(R u42 Z2245 42),(R Z5832 u124 124),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3074 u64 64),(R Z7050 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4478,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1496,Z5393,Z1496,Z1496⟩,⟨(R Z2502 u110 110),Z6206,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3430,(R Z7260 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4704,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u4 Z1827 4),(R Z5529 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z6602,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3692,(R Z7465 u47 47),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R (R (R Z7765 u64 64) u110 110) u128 128),(R u65 Z34 65)⟩,⟨Z1141,(R (R Z5160 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2083,(R Z5726 u103 103),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z6938,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4244 u87 87) u124 124),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1355,(R Z5288 u87 87),Z1355,Z1355⟩,⟨(R Z2316 u47 47),Z5853,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3180 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4524 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5414,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2585,Z6318,Z2585,Z2585⟩,⟨Z3539,Z7295,Z3539,Z3539⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5066 u22 22) u86 86) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),Z5558,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z6682,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3738,(R (R Z7511 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4144 u22 22) u86 86),(R (R Z7807 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R Z5176 u22 22) u86 86),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u42 Z2151 42),(R Z5749 u103 103),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z6988 u110 110),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4290,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1386,(R (R Z5310 u87 87) u124 124),Z1386,Z1386⟩,⟨(R u42 Z2353 42),Z5998,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3256,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨Z595,Z4600,Z595,Z595⟩,⟨(R u65 Z1700 65),Z5473,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R Z6398 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3579,(R (R (R Z7369 u31 31) u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5084 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1942,Z5579,Z1942,Z1942⟩,⟨(R u53 Z2761 53),(R Z6760 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3782,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4170 u22 22) u86 86),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u121 Z1274 121),(R (R Z5192 u22 22) u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z5807,Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4348,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1422,Z5356,Z1422,Z1422⟩,⟨(R (R Z2453 u79 79) u103 103),Z6102,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3355,(R Z7198 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z684 78),Z4656,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨Z2683,Z6513,Z2683,Z2683⟩,⟨Z3637,(R Z7430 u110 110),Z3637,Z3637⟩⟩,⟨⟨Z970,(R (R (R Z5104 u22 22) u86 86) u103 103),Z970,Z970⟩,⟨Z1981,Z5680,Z1981,Z1981⟩,⟨(R u53 Z2821 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3828,(R (R (R Z7684 u64 64) u110 110) u128 128),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5139 u22 22) u86 86) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2068,Z5704,Z2068,Z2068⟩,⟨Z2908,(R (R Z6916 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4220 u87 87),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1330,(R (R Z5262 u87 87) u103 103),Z1330,Z1330⟩,⟨(R u42 Z2255 42),(R Z5836 u124 124),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7074,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z529,Z4486,Z529,Z529⟩,⟨Z1500,Z5397,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6222 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3467,(R Z7268 u110 110),Z3467,Z3467⟩⟩,⟨⟨Z758,Z4716,Z758,Z758⟩,⟨(R u4 Z1836 4),(R Z5535 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z6634,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3712,(R Z7476 u47 47),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4122 u22 22) u86 86) u87 87),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1153 u31 31),(R (R Z5164 u22 22) u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 Z2121 121),(R Z5731 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),(R Z6942 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z334,(R Z4252 u87 87),Z334,Z334⟩,⟨(R Z1367 u31 31),(R Z5294 u87 87),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2321 u47 47),(R Z5860 u124 124),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3184 u64 64),(R Z7133 u110 110),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4538 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1618 32),Z5424,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2602,(R Z6334 u110 110),Z2602,Z2602⟩,⟨Z3550,Z7301,Z3550,Z3550⟩⟩,⟨⟨Z859,(R (R (R (R Z5070 u22 22) u86 86) u87 87) u124 124),Z859,Z859⟩,⟨(R u53 Z1885 53),(R Z5563 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),(R Z6694 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3749,Z7525,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4156 u22 22) u86 86),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1235,(R (R (R Z5180 u22 22) u86 86) u124 124),Z1235,Z1235⟩,⟨(R u42 Z2160 42),Z5789,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2953 57),(R Z6997 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4303 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1390,Z5319,Z1390,Z1390⟩,⟨(R u42 Z2360 42),(R Z6018 u47 47),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3260 u128 128),Z7180,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4616,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u42 Z1717 42),Z5477,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2662,Z6430,Z2662,Z2662⟩,⟨Z3593,(R (R Z7387 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z935,(R (R Z5088 u22 22) u86 86),Z935,Z935⟩,⟨Z1954,(R Z5584 u124 124),Z1954,Z1954⟩,⟨(R u117 Z2784 117),Z6787,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3789,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4177 u22 22) u86 86) u124 124),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),(R Z5214 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,(R Z5814 u124 124),Z2232,Z2232⟩,⟨(R u57 Z3014 57),Z7025,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4364,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1444 u124 124),Z5362,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2469,Z6118,Z2469,Z2469⟩,⟨Z3373,(R Z7223 u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z692 78),Z4666,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1782,(R Z5496 u124 124),Z1782,Z1782⟩,⟨Z2693,(R (R Z6529 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3649,(R Z7441 u47 47),Z3649,Z3649⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5109 u22 22) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2000,(R Z5684 u124 124),Z2000,Z2000⟩,⟨(R u117 Z2843 117),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3832,(R Z7693 u110 110),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,Z7743,(R u65 Z26 65)⟩,⟨(R u53 Z1039 53),(R (R (R Z5143 u22 22) u86 86) u103 103),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2073,(R Z5717 u103 103),Z2073,Z2073⟩,⟨(R u57 Z2914 57),Z6924,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4228 u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1335,(R (R Z5266 u87 87) u103 103),Z1335,Z1335⟩,⟨Z2275,Z5843,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z543,Z4500,Z543,Z543⟩,⟨(R u32 Z1513 32),Z5403,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6270,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3493,Z7281,Z3493,Z3493⟩⟩,⟨⟨(R u78 Z797 78),Z4732,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1851 68),(R Z5540 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),(R (R Z6649 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3719,Z7481,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4127 u22 22) u86 86),(R (R Z7788 u31 31) u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1187 32),(R (R Z5168 u22 22) u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2128 121),(R Z5738 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),Z6964,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4266,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1372,(R Z5299 u87 87),Z1372,Z1372⟩,⟨(R Z2342 u110 110),Z5868,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7146,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4548 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5446,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2609,Z6350,Z2609,Z2609⟩,⟨Z3563,(R (R Z7331 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z888,(R (R Z5074 u22 22) u86 86),Z888,Z888⟩,⟨(R u117 Z1907 117),Z5567,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3760,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4160 u22 22) u86 86),(R (R Z7827 u47 47) u110 110),(R u68 Z161 68)⟩,⟨(R u57 Z1250 57),(R (R (R Z5184 u22 22) u86 86) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u47 47),Z5794,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2977 121),(R Z7002 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4311,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,Z5326,Z1394,Z1394⟩,⟨Z2428,Z6042,Z2428,Z2428⟩,⟨Z3323,(R Z7185 u47 47),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z635 78),Z4636,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1735,Z5482,Z1735,Z1735⟩,⟨Z2667,Z6454,Z2667,Z2667⟩,⟨Z3613,(R (R Z7392 u47 47) u110 110),Z3613,Z3613⟩⟩,⟨⟨Z945,(R (R Z5094 u22 22) u86 86),Z945,Z945⟩,⟨Z1966,(R Z5659 u103 103),Z1966,Z1966⟩,⟨(R u53 Z2807 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3799,(R (R Z7656 u31 31) u110 110),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4185 u22 22) u86 86),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1296,(R Z5223 u87 87),Z1296,Z1296⟩,⟨Z2236,(R Z5820 u124 124),Z2236,Z2236⟩,⟨(R u121 Z3038 121),(R (R Z7030 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4388,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u31 31),(R Z5371 u103 103),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6145,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3382,(R (R Z7237 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4676,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1805,(R Z5506 u124 124),Z1805,Z1805⟩,⟨Z2705,Z6550,Z2705,Z2705⟩,⟨Z3675,(R (R Z7452 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5113 u22 22) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2030,Z5691,Z2030,Z2030⟩,⟨(R Z2880 u64 64),Z6885,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3840,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R (R Z7758 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R (R Z5147 u22 22) u86 86) u103 103),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2079 u103 103),(R (R Z5722 u103 103) u124 124),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2921 57),(R Z6929 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4236 u87 87),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1339,(R Z5281 u87 87),Z1339,Z1339⟩,⟨(R (R Z2292 u106 106) u124 124),Z5848,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3158,Z7120,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z548 4),(R Z4504 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1545 78),Z5408,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2576,Z6298,Z2576,Z2576⟩,⟨Z3505,(R (R Z7287 u47 47) u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5061 u22 22) u86 86) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z5553,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z6666,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3727,(R (R (R Z7485 u64 64) u110 110) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4134 u22 22) u86 86),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1202 32),(R (R Z5172 u22 22) u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2140 42),(R Z5745 u103 103),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2945 121),(R Z6973 u31 31),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4282,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1377,(R Z5305 u87 87),Z1377,Z1377⟩,⟨Z2347,Z5958,Z2347,Z2347⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7162 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4594,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),(R Z5458 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6377,Z2623,Z2623⟩,⟨Z3572,(R Z7358 u110 110),Z3572,Z3572⟩⟩,⟨⟨Z905,(R (R Z5080 u22 22) u86 86),Z905,Z905⟩,⟨Z1924,Z5571,Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z6734,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3775,(R (R Z7566 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4165 u22 22) u86 86),(R Z7834 u47 47),(R u68 Z165 68)⟩,⟨(R u121 Z1265 121),(R (R Z5188 u22 22) u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,Z5801,Z2219,Z2219⟩,⟨(R u57 Z3000 57),(R (R Z7006 u31 31) u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4324,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1407 32),Z5335,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6086 u110 110),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3341,(R Z7193 u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z679 78),Z4644,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1761,Z5486,Z1761,Z1761⟩,⟨Z2674,(R (R Z6490 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3619,(R (R Z7397 u64 64) u128 128),Z3619,Z3619⟩⟩,⟨⟨(R Z966 u87 87),(R (R (R Z5099 u22 22) u86 86) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1973,Z5675,Z1973,Z1973⟩,⟨(R u53 Z2817 53),(R Z6835 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3809,(R (R Z7672 u64 64) u128 128),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4194 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1305,(R (R Z5247 u87 87) u103 103),Z1305,Z1305⟩,⟨Z2240,Z5828,Z2240,Z2240⟩,⟨Z3060,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u78 Z472 78),(R Z4412 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1476,Z5388,Z1476,Z1476⟩,⟨Z2487,Z6162,Z2487,Z2487⟩,⟨Z3418,(R Z7248 u31 31),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z706 15),Z4688,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1816 u103 103),Z5524,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2716 u124 124),(R Z6577 u31 31),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3684,(R (R (R Z7460 u31 31) u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5130 u22 22) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2035,Z5696,Z2035,Z2035⟩,⟨Z2892,(R (R Z6900 u64 64) u128 128),Z2892,Z2892⟩,⟨Z3859,(R (R Z7711 u64 64) u128 128),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R (R Z7726 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5135 u22 22) u86 86) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2053,Z5701,Z2053,Z2053⟩,⟨Z2904,Z6911,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4211 u87 87) u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1326,(R (R Z5259 u87 87) u103 103),Z1326,Z1326⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨(R Z3075 u64 64),(R (R Z7052 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),Z4480,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1497,(R Z5394 u124 124),Z1497,Z1497⟩,⟨(R (R Z2503 u110 110) u128 128),Z6210,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3460,(R (R Z7261 u31 31) u110 110),Z3460,Z3460⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z4710 u124 124),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u4 Z1828 4),Z5530,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),(R Z6614 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3696,(R (R Z7467 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R (R (R Z7767 u47 47) u64 64) u128 128),Z35⟩,⟨(R Z1150 u31 31),(R (R Z5161 u22 22) u86 86),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5728 u103 103),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2930 121),Z6939,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4246 u87 87),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1363 u31 31),(R (R Z5289 u87 87) u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2318 u47 47),Z5855,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3181 u64 64),Z7129,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4526 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5415 u124 124),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2599,Z6322,Z2599,Z2599⟩,⟨Z3540,(R Z7298 u31 31),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5067 u22 22) u86 86) u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5559,Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3739,Z7516,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4148 u22 22) u86 86) u103 103),(R (R Z7811 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R Z5177 u22 22) u86 86),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R u42 Z2154 42),(R (R Z5750 u103 103) u124 124),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2950 57),(R Z6989 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4296,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1387,(R (R Z5311 u87 87) u124 124),Z1387,Z1387⟩,⟨(R u42 Z2354 42),Z6006,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3257,(R (R Z7172 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z599,Z4604,Z599,Z599⟩,⟨(R u65 Z1703 65),Z5474,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6402,Z2659,Z2659⟩,⟨Z3585,(R Z7373 u110 110),Z3585,Z3585⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5085 u22 22) u86 86) u124 124),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1945,(R Z5581 u124 124),Z1945,Z1945⟩,⟨(R u117 Z2780 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3784,(R (R Z7617 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4172 u22 22) u86 86),(R (R Z7842 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u121 Z1276 121),(R Z5201 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z5809,Z2226,Z2226⟩,⟨(R u57 Z3011 57),(R Z7019 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4354,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1423,Z5357,Z1423,Z1423⟩,⟨Z2454,Z6106,Z2454,Z2454⟩,⟨Z3357,(R Z7199 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z686 78),Z4658,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1770,Z5493,Z1770,Z1770⟩,⟨Z2684,Z6514,Z2684,Z2684⟩,⟨Z3641,(R Z7431 u47 47),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5106 u22 22) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,Z5681,Z1984,Z1984⟩,⟨(R u53 Z2822 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3829,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R (R Z7732 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1023,(R (R (R Z5140 u22 22) u86 86) u103 103),Z1023,Z1023⟩,⟨Z2070,(R Z5705 u124 124),Z2070,Z2070⟩,⟨(R Z2909 u128 128),Z6920,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4222 u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1332,(R (R Z5263 u87 87) u103 103),Z1332,Z1332⟩,⟨(R u42 Z2258 42),Z5837,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7077,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z535,Z4490,Z535,Z535⟩,⟨(R u32 Z1501 32),Z5399,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6226,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,(R Z7269 u47 47),Z3488,Z3488⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4722 u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u4 Z1837 4),(R Z5536 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R Z6638 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3713,(R (R Z7478 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4124 u22 22) u86 86) u87 87),(R (R Z7779 u31 31) u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1154 u31 31),(R (R Z5165 u22 22) u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u121 Z2123 121),(R Z5734 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),(R Z6943 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4254,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1368,(R (R Z5295 u87 87) u124 124),Z1368,Z1368⟩,⟨Z2332,(R Z5861 u124 124),Z2332,Z2332⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7136 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4540 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1620 32),Z5425,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2606,(R Z6338 u47 47),Z2606,Z2606⟩,⟨Z3553,(R Z7303 u110 110),Z3553,Z3553⟩⟩,⟨⟨Z864,(R (R (R Z5071 u22 22) u86 86) u87 87),Z864,Z864⟩,⟨(R u53 Z1888 53),Z5564,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3756,(R Z7527 u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4157 u22 22) u86 86),(R (R Z7817 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u57 Z1239 57),(R (R Z5181 u22 22) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2161 42),Z5790,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6998 u47 47),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4308,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1391,Z5320,Z1391,Z1391⟩,⟨Z2362,Z6030,Z2362,Z2362⟩,⟨(R Z3261 u128 128),Z7181,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z632 78),Z4619,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u42 Z1720 42),(R Z5478 u124 124),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2663,(R Z6434 u110 110),Z2663,Z2663⟩,⟨Z3594,(R Z7388 u110 110),Z3594,Z3594⟩⟩,⟨⟨Z938,(R (R Z5090 u22 22) u86 86),Z938,Z938⟩,⟨Z1957,Z5586,Z1957,Z1957⟩,⟨(R u117 Z2785 117),(R Z6789 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3791,(R Z7639 u110 110),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4178 u22 22) u86 86) u124 124),(R (R Z7848 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1288,(R Z5215 u87 87),Z1288,Z1288⟩,⟨Z2233,Z5816,Z2233,Z2233⟩,⟨(R u57 Z3015 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4374,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5366 u103 103),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2472,Z6126,Z2472,Z2472⟩,⟨Z3375,(R (R Z7226 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z695 78),Z4668,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1787,(R Z5500 u124 124),Z1787,Z1787⟩,⟨Z2698,(R (R Z6530 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3651,(R (R Z7443 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5110 u22 22) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2001 u47 47),Z5685,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2859,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2859,Z2859⟩,⟨Z3833,(R Z7694 u47 47),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R Z7744 u110 110),(R u65 Z27 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z5144 u22 22) u86 86) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2076,(R Z5719 u103 103),Z2076,Z2076⟩,⟨(R u57 Z2917 57),Z6925,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4230 u87 87),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1336,(R (R Z5267 u87 87) u103 103),Z1336,Z1336⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5844 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7089,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4501 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u78 Z1532 78),Z5404,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6274,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,(R (R Z7282 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5057 u22 22) u86 86) u87 87),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1853 68),(R Z5541 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z6654,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3721,(R (R Z7482 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4128 u22 22) u86 86),(R (R (R Z7790 u31 31) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1190 32),(R (R (R Z5169 u22 22) u86 86) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2131 u106 106),(R Z5739 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2942 121),Z6965,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4270 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1373,(R (R Z5300 u87 87) u124 124),Z1373,Z1373⟩,⟨(R Z2344 u110 110),(R Z5869 u124 124),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3209 u110 110),(R (R Z7151 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4551 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5451 u124 124),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2610,Z6358,Z2610,Z2610⟩,⟨Z3566,(R (R Z7342 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z892,(R (R Z5076 u22 22) u86 86),Z892,Z892⟩,⟨(R u117 Z1914 117),Z5568,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),Z6719,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3761,Z7540,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4161 u22 22) u86 86),(R (R (R Z7829 u64 64) u110 110) u128 128),(R u68 Z162 68)⟩,⟨(R u57 Z1253 57),(R (R Z5185 u22 22) u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2212 u47 47),Z5795,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2979 121),(R Z7003 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z384,Z4312,Z384,Z384⟩,⟨(R u32 Z1395 32),Z5328,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2430,Z6054,Z2430,Z2430⟩,⟨Z3331,(R (R Z7187 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z644,(R Z4637 u124 124),Z644,Z644⟩,⟨Z1744,Z5483,Z1744,Z1744⟩,⟨Z2668,Z6474,Z2668,Z2668⟩,⟨Z3614,(R Z7393 u110 110),Z3614,Z3614⟩⟩,⟨⟨Z952,(R (R Z5095 u22 22) u86 86),Z952,Z952⟩,⟨Z1969,(R (R Z5660 u103 103) u124 124),Z1969,Z1969⟩,⟨(R u53 Z2808 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3801,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4186 u22 22) u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1299,(R Z5226 u87 87),Z1299,Z1299⟩,⟨Z2237,Z5821,Z2237,Z2237⟩,⟨(R u121 Z3039 121),(R (R Z7031 u47 47) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z436,Z4394,Z436,Z436⟩,⟨(R Z1470 u31 31),Z5383,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6146,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3413,(R Z7244 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4678,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1813 u103 103),Z5508,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2713 u124 124),(R Z6554 u110 110),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3680,(R Z7456 u31 31),Z3680,Z3680⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5114 u22 22) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2032,Z5693,Z2032,Z2032⟩,⟨(R Z2881 u64 64),Z6886,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3841,Z7706,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R Z7759 u110 110),(R u65 Z31 65)⟩,⟨Z1130,(R (R Z5157 u22 22) u86 86),Z1130,Z1130⟩,⟨(R Z2080 u103 103),(R Z5723 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2922 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4238 u87 87),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1340,(R (R Z5282 u87 87) u124 124),Z1340,Z1340⟩,⟨(R Z2293 u124 124),Z5849,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3175,Z7122,Z3175,Z3175⟩⟩,⟨⟨(R u4 Z551 4),Z4505,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5409 u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2581,Z6302,Z2581,Z2581⟩,⟨Z3506,(R (R (R Z7289 u64 64) u110 110) u128 128),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5062 u22 22) u86 86) u87 87) u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1860 68),Z5555,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3733,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4135 u22 22) u86 86),(R (R (R Z7796 u31 31) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1205 u22 22),(R (R Z5173 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u42 Z2143 42),(R Z5746 u103 103),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2946,(R Z6978 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z352 4),Z4284,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1379,(R (R Z5307 u87 87) u124 124),Z1379,Z1379⟩,⟨(R u42 Z2349 42),Z5970,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7166 u64 64) u128 128),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4596,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1692 65),(R (R Z5461 u103 103) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6382,Z2634,Z2634⟩,⟨Z3574,(R (R Z7361 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z5081 u22 22) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1935,Z5572,Z1935,Z1935⟩,⟨(R u53 Z2756 53),Z6740,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3776,(R (R Z7577 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4166 u22 22) u86 86),(R (R Z7836 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u121 Z1268 121),(R (R Z5189 u22 22) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z5802,Z2220,Z2220⟩,⟨(R u57 Z3001 57),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4336,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1412 32),Z5336,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2450 u79 79),Z6094,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3351,Z7194,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z680 78),Z4647,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1762 u106 106),Z5487,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2677,(R (R Z6492 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3620,(R Z7407 u110 110),Z3620,Z3620⟩⟩,⟨⟨Z967,(R (R Z5100 u22 22) u86 86),Z967,Z967⟩,⟨(R Z1974 u110 110),(R Z5677 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2818 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3823,(R (R Z7677 u64 64) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4198 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1311,(R Z5250 u87 87),Z1311,Z1311⟩,⟨Z2241,(R Z5829 u124 124),Z2241,Z2241⟩,⟨Z3061,(R (R Z7036 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z478 78),Z4416,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1485,Z5389,Z1485,Z1485⟩,⟨Z2489,(R (R Z6166 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3422,(R Z7253 u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z707 15),Z4694,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1817 u103 103),Z5525,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2717 u124 124),(R (R Z6590 u31 31) u47 47),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3686,Z7462,Z3686,Z3686⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5131 u22 22) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2038,Z5697,Z2038,Z2038⟩,⟨Z2895,Z6905,Z2895,Z2895⟩,⟨Z3860,(R (R Z7717 u64 64) u128 128),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31616 ok31616)
