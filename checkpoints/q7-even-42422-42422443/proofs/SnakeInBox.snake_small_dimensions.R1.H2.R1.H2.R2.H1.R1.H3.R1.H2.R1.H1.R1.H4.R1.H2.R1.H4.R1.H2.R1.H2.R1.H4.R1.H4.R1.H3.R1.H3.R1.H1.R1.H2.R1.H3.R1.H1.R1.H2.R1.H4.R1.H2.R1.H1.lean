import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s37503 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211609) (lf 8560181050895361425440) (lf 90117)) (node (lf 12148088997) (lf 1008905279020367900) (lf 12148088997) (lf 12148088997)) (node (lf 1515681) (lf 117655797940278) (lf 1515681) (lf 1515681)) (node (lf 129757942939812) (lf 8560172032700990390284) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1812062219) (lf 3506559) (lf 8560172052492199690288) (lf 1812062219)) (node (lf 33538124849165) (lf 783720901215895596) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 1008926169741606988) (lf 44535388872717) (lf 44535388872717)) (node (lf 974965) (lf 5903633724897170210836) (lf 974965) (lf 974965))) (node (node (lf 46732801187861) (lf 95666438078510) (lf 8560262142076933308496) (lf 46732801187861)) (node (lf 3691405347) (lf 8486313017503677579310) (lf 3691405347) (lf 3691405347)) (node (lf 134705007206549) (lf 139646433460344) (lf 134705007206549) (lf 134705007206549)) (node (lf 2089087) (lf 122060555845652) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025429) (lf 1035945568885194759) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576050203) (lf 8264979113515059462196) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 6789068428839538032652) (lf 1794139) (lf 1794139)) (node (lf 3440941) (lf 999895884634652698) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3490145) (lf 990893084097576996) (lf 1597579)) (node (lf 783718705347707014) (lf 963872580610506780) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 11953868503918762827780) (lf 139646433460278) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1108016365787996358) (lf 990873291411587086) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 80999653353768227677749252) (lf 116557158711324) (lf 990896383974686776) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 94566321930284) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 963886876543598676) (lf 6510223437) (lf 6510223437)) (node (lf 2023635) (lf 8559982885914686996500) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238889312262) (lf 102263507337270) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 93091568025198314593337364) (lf 7896044228741662457902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 972865487086747680) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293443) (lf 7674584207470803320854) (lf 3293443) (lf 3293443))) (node (node (lf 14966841505) (lf 119855089664005) (lf 14966841505) (lf 14966841505)) (node (lf 1548349) (lf 9371900851529957670964) (lf 1548349) (lf 1548349)) (node (lf 123709890978005) (lf 6789095450437302304780) (lf 123709890978005) (lf 123709890978005)) (node (lf 3522871) (lf 7010501426313609642016) (lf 3522871) (lf 3522871)))) (node (node (node (lf 581639) (lf 3285391) (lf 990893084231794726) (lf 581639)) (node (lf 11342766245) (lf 981901273039798300) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575462789254) (lf 8265105217603160948794) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 892971) (lf 7969714093854136991758) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 139646903238684) (lf 7674737350748855124028) (lf 2214731789)) (node (lf 11142112670088899674150) (lf 8043735273822407524396) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 6107586627) (lf 981902374564741206) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 7674584206371291693076) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 963872583899070522) (lf 5972959257) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 954858786836348974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 120958628094008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 7969840199041750106134) (lf 3162383) (lf 3162383))) (node (node (lf 999903581216882830) (lf 139646903238776) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 103916332548268) (lf 1035926878395613236) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332287299617) (lf 6493992581253686394892) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 7674638256163890004000) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1384583) (lf 3473785) (lf 6936804530807277813808) (lf 1384583)) (node (lf 11745468587) (lf 1144034160575987740) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 9371981919621785370682) (lf 15638012103) (lf 15638012103)) (node (lf 1024109) (lf 990888684574605326) (lf 1024109) (lf 1024109))) (node (node (lf 1204243) (lf 1144008872278605868) (lf 1044956072580546622) (lf 1204243)) (node (lf 26941189365801) (lf 8486511174787770613804) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308436063486623812) (lf 9371954915616207143002) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 66527500640313) (lf 8560117993903508357140) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738724379) (lf 8926462028) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813337) (lf 1035923580129165358) (lf 31339772813337) (lf 31339772813337)) (node (lf 103972048106303450790821912) (lf 5903597691702104670220) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3490077) (lf 6125039693076896153626) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 1144008871808172060) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 119852807847990) (lf 12819325103) (lf 12819325103)) (node (lf 15101272273) (lf 7674674273965792755724) (lf 15101272273) (lf 15101272273)) (node (lf 3342663) (lf 7969840204539308245024) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 8560226086891635212320) (lf 155659)) (node (lf 30239724216359) (lf 102258474139676) (lf 30239724216359) (lf 30239724216359)) (node (lf 97322144410151951708749891) (lf 119854821228598) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 990906276626694156) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476770955) (lf 94560953008135) (lf 999913478297354288) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 6862999537914772619308) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124496039062568972) (lf 1035951066443415628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974947) (lf 7674521155976508391444) (lf 974947) (lf 974947))) (node (node (lf 83418980840616371656237060) (lf 98964972601396) (lf 1044956074325377112) (lf 83418980840616371656237060)) (node (lf 12550824099) (lf 837765192095285294) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 936825694951440396) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 210015244730430) (lf 990876590483390486) (lf 210015244730430) (lf 210015244730430))) (node (node (lf 33537319477261) (lf 117655797940231) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178115550791936065562) (lf 9371783757939645825076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 7674512144379207122956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522863) (lf 7010609509406131847194) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7674701308757696561188) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 102262634922012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 954873085387358340) (lf 1008908577555447866) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 7674521152677973508110) (lf 1908841) (lf 1908841))) (node (node (lf 94567463469188) (lf 123154362794012) (lf 990906279579484216) (lf 94567463469188)) (node (lf 8707655931444491223180) (lf 8043618180232095678508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027391120) (lf 981901275053113428) (lf 14027391120) (lf 14027391120)) (node (lf 1728691) (lf 6936696429023057936404) (lf 1728691) (lf 1728691))) (node (node (lf 14429659287) (lf 117653515976711) (lf 14429659287) (lf 14429659287)) (node (lf 101716973740181) (lf 837765196524503086) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 846766896543399972) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 7674593214670058078230) (lf 3383707) (lf 3383707))) (node (node (lf 12819062927) (lf 123154362990688) (lf 12819062927) (lf 12819062927)) (node (lf 33539064438813) (lf 963869284357554228) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832845012) (lf 990876589812301836) (lf 14832845012) (lf 14832845012)) (node (lf 3277113) (lf 8560027928508030550048) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1630343) (lf 3457393) (lf 990895283255083046) (lf 1630343)) (node (lf 11879653541) (lf 116556554731548) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 9371909862027747311674) (lf 5436416071) (lf 5436416071)) (node (lf 13355992207900459745322) (lf 6125057700878335901710) (lf 13355992207900459745322) (lf 13355992207900459745322))) (node (node (lf 5436088337) (lf 810742499852582956) (lf 990910677894496316) (lf 5436088337)) (node (lf 105015240155303) (lf 9371900847131911159852) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916739) (lf 1008923972329013334) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 990883187419037716) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393367) (lf 102262903357445) (lf 12416393367) (lf 12416393367)) (node (lf 31339772796967) (lf 963865985822670894) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 936852083230507068) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178773) (lf 990896381692985366) (lf 3178773) (lf 3178773))) (node (node (lf 1297054836503805968) (lf 139647037456508) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 69823216705583) (lf 1144013269855305780) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025212121) (lf 6936723446222775697420) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424579) (lf 8560081971703559094304) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1384581) (lf 3375485) (lf 7231970450385677025328) (lf 1384581)) (node (lf 11745452195) (lf 1144037459110920220) (lf 11745452195) (lf 11745452195)) (node (lf 14564335817) (lf 963886874261880908) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 7969840194643703595022) (lf 8389500973) (lf 8389500973))) (node (node (lf 10134659219) (lf 837765192095219717) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 3288702993) (lf 1035922480349102124) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530437) (lf 119855089909850) (lf 119311307530437) (lf 119311307530437)) (node (lf 1024123) (lf 7969840197942238478356) (lf 1024123) (lf 1024123))) (node (node (lf 12550627475) (lf 139647037456460) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119913) (lf 837768490630168628) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441764553) (lf 6936615359831718608908) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277089) (lf 7010483408616565243930) (lf 3277089) (lf 3277089))) (node (node (lf 12013854883) (lf 963865983540641820) (lf 12013854883) (lf 12013854883)) (node (lf 1564861) (lf 8322121782) (lf 1564861) (lf 1564861)) (node (lf 8302034753247350751392) (lf 7231970430594467725324) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457357) (lf 7305766425083811184672) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 122060555943968) (lf 1138821)) (node (lf 56628540203047) (lf 119852807667740) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 123153356161078) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 122060555780108) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 13624270987) (lf 98964972404764) (lf 122060556075056) (lf 13624270987)) (node (lf 97318390292645) (lf 9371756731943835041836) (lf 97318390292645) (lf 97318390292645)) (node (lf 1504246260973486094) (lf 126451891093580) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 811059) (lf 6125012668180596998164) (lf 811059) (lf 811059))) (node (node (lf 954846693886673028) (lf 1008905281503756340) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538930286629) (lf 981880382318624814) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587207) (lf 720657310883774484) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114718399) (lf 6936696430122569564182) (lf 17114718399) (lf 17114718399))) (node (node (lf 10805797015) (lf 117656804884566) (lf 10805797015) (lf 10805797015)) (node (lf 103916399648923) (lf 1035926877187440692) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439131) (lf 5903633720499123699724) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260721) (lf 999902481704517658) (lf 3260721) (lf 3260721)))) (node (node (node (lf 565253) (lf 3211625) (lf 1044956070835716132) (lf 565253)) (node (lf 3825541159) (lf 117653516156956) (lf 3825541159) (lf 3825541159)) (node (lf 6912925767) (lf 1144016568389828666) (lf 6912925767) (lf 6912925767)) (node (lf 8121032777) (lf 7010456380421731205134) (lf 8121032777) (lf 8121032777))) (node (node (lf 96216999387275) (lf 8926461980) (lf 999917876880801848) (lf 96216999387275)) (node (lf 1433647) (lf 837764097012875308) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1008922873085821012) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 7969714097152671875092) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677910037) (lf 8926494774) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 981880382318805038) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 936839988602601510) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 6936768487716607623190) (lf 3260681) (lf 3260681))) (node (node (lf 14966513807) (lf 126451891093511) (lf 14966513807) (lf 14966513807)) (node (lf 68723570810925) (lf 8486484157588052852788) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321435) (lf 6493974566855176880140) (lf 15101321435) (lf 15101321435)) (node (lf 3440955) (lf 7010510433512864399392) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335889) (lf 3391859) (lf 999903582021468198) (lf 335889)) (node (lf 15637815465) (lf 1035945568885194780) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 981886981670387770) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 6936723447322287325198) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 94566926090284) (lf 1044957171957956668) (lf 11879456911)) (node (lf 105015105872015) (lf 963864886311043116) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1035945570361720918) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 7674638249566820237332) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 1144016568860000314) (lf 14563877013) (lf 14563877013)) (node (lf 31339772698647) (lf 8486484154289517969454) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 1044938474623098940) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326229) (lf 7674737329858134196246) (lf 3326229) (lf 3326229))) (node (node (lf 1297089471455625232) (lf 94563100622876) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1432213954964701230) (lf 963872580610506806) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123710025179297) (lf 6936768482219049484300) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260741) (lf 7674674284960909033504) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646737) (lf 3473789) (lf 990895283926171696) (lf 1646737)) (node (lf 12550758539) (lf 8322482204) (lf 12550758539) (lf 12550758539)) (node (lf 630859) (lf 116556554731596) (lf 630859) (lf 630859)) (node (lf 16040911023) (lf 990896381156114446) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 963865986695086126) (lf 7969930297422576746566) (lf 10403111059)) (node (lf 11879702673) (lf 1144008871808794668) (lf 11879702673) (lf 11879702673)) (node (lf 121510599237829) (lf 1035951067919859808) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089211) (lf 7674701299961603538964) (lf 2089211) (lf 2089211))) (node (node (lf 14698373275) (lf 1035944471454072916) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 1008905279020384308) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622493385) (lf 990869992742436876) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260709) (lf 8560009910810986151962) (lf 3260709) (lf 3260709))) (node (node (lf 10773096719422698307588) (lf 95665565057052) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1564849) (lf 1008922871206674486) (lf 1564849) (lf 1564849)) (node (lf 16443613417) (lf 999902480764993548) (lf 16443613417) (lf 16443613417)) (node (lf 3457359) (lf 999903581618815008) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 6936768495413189017636) (lf 1138823)) (node (lf 96218610196643) (lf 8321941532) (lf 96218610196643) (lf 96218610196643)) (node (lf 46734412161093) (lf 126452159529014) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288167) (lf 6789068429939049660430) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42333143932939) (lf 9060139036) (lf 7969840217733447778360) (lf 42333143932939)) (node (lf 97318390243469) (lf 981879282806997036) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 139646433427532) (lf 6510223437) (lf 6510223437)) (node (lf 2056437) (lf 7010456383720266088468) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 98964972961844) (lf 1237015) (lf 1237015)) (node (lf 64325255864357) (lf 95665833558062) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419557713788950) (lf 846761398985261082) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2080992) (lf 7674566193072293806102) (lf 2080992) (lf 2080992))) (node (node (lf 10805764239) (lf 1035947767908483077) (lf 10805764239) (lf 10805764239)) (node (lf 9224227824150620029082) (lf 8265096207105371308084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 8559964867118130970636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424565) (lf 990906277566218266) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3359083) (lf 999895885439959078) (lf 1613957)) (node (lf 7046766629) (lf 8053686300) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044291) (lf 954865383637680186) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257833) (lf 6789122473134578204686) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973581) (lf 8926494748) (lf 7969849227131725791292) (lf 1140973581)) (node (lf 26941189316623) (lf 981879282807177260) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933395) (lf 1144030862041350228) (lf 5704933395) (lf 5704933395)) (node (lf 7852433461) (lf 6493992585651732906004) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797333) (lf 139646903238710) (lf 2214797333) (lf 2214797333)) (node (lf 103915996881045) (lf 1144009971320061998) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 936845487771353136) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 7969822184643240591382) (lf 3195149) (lf 3195149))) (node (node (lf 999887088542466190) (lf 8322482181) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12685107381) (lf 8486511179185817124916) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 7674566187574735667212) (lf 14967070935) (lf 14967070935)) (node (lf 3277117) (lf 8560036935707285307424) (lf 3277117) (lf 3277117)))) (node (node (node (lf 598057) (lf 3375481) (lf 990910676418101286) (lf 598057)) (node (lf 3959791659) (lf 1008926169741606940) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 1008908579434659898) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 990883187016384526) (lf 2056363) (lf 2056363))) (node (node (lf 14026940557) (lf 1035922479140667397) (lf 999913479236878398) (lf 14026940557)) (node (lf 8781505959783715651726) (lf 8486484153190006341676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1744981) (lf 1144031961553010774) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 7674674278363839266836) (lf 17114783959) (lf 17114783959))) (node (node (lf 7969822190145161576596) (lf 119855693643852) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93696104703966975552176150) (lf 8486511175887282241582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426865689) (lf 122058542178366) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 990906277297782806) (lf 3277079) (lf 3277079))) (node (node (lf 1843361) (lf 1008900880973791260) (lf 1843361) (lf 1843361)) (node (lf 17114325179) (lf 102262903357494) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961569) (lf 990888684440387596) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211591) (lf 8560118000500578123808) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7379454317793767374980) (lf 3383707) (lf 999903582692556848) (lf 7379454317793767374980)) (node (lf 26941055131661) (lf 6862972516317008347180) (lf 26941055131661) (lf 26941055131661)) (node (lf 614411) (lf 1035945568885194828) (lf 614411) (lf 614411)) (node (lf 202317388120144) (lf 999913476015652878) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 14161240211) (lf 1008901980485435399) (lf 8560262136579375169606) (lf 14161240211)) (node (lf 1466419) (lf 810743595539005486) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1144037459111149664) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020088513050675347516) (lf 990906277163565076) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18143888236565) (lf 1144030862511161428) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 1144013269854765108) (lf 1531963) (lf 1531963)) (node (lf 1008925627905638552) (lf 5903624713299868942348) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227943) (lf 999890387076431898) (lf 3227943) (lf 3227943))) (node (node (lf 11611185315) (lf 98961147199516) (lf 11611185315) (lf 11611185315)) (node (lf 1548465) (lf 1144030862041055286) (lf 1548465) (lf 1548465)) (node (lf 16443580581) (lf 999903580276637708) (lf 16443580581) (lf 16443580581)) (node (lf 3408215) (lf 7969876233336327274528) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 7969930276531855818784) (lf 155653)) (node (lf 12148121765) (lf 98964099989532) (lf 12148121765) (lf 12148121765)) (node (lf 1450145) (lf 117656066375734) (lf 1450145) (lf 1450145)) (node (lf 134155989450916) (lf 7674737324360576057356) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 2885804043) (lf 3539327) (lf 7674737344151785357360) (lf 2885804043)) (node (lf 59926403915789) (lf 783720901484331052) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124497688531386436) (lf 119854821228620) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958563) (lf 6493929535256949604372) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 95666438111278) (lf 122060556337232) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 810743598491795502) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406084) (lf 138001326563388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210015244730486) (lf 1044956069761974292) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 33537051025421) (lf 1035945571099918422) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 8486340042399976734772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1558312547387064394) (lf 6936642381429482881036) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3457325) (lf 6936804518712649908250) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3514795) (lf 8560118002699601379364) (lf 1335443)) (node (lf 8486285992611741450374) (lf 981886979388424220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495683) (lf 954865381221695546) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365787996326) (lf 5903633721598635327502) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81000833945388945089052676) (lf 116553869918215) (lf 999903583229427768) (lf 81000833945388945089052676)) (node (lf 130304812884109) (lf 1144008871808253996) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448785) (lf 963886876812034132) (lf 5436448785) (lf 5436448785)) (node (lf 2023603) (lf 6125039689778361270292) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238822162438) (lf 8926101558) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93091568007182266614972436) (lf 8043618181331607306286) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804653084887) (lf 120957017284640) (lf 135804653084887) (lf 135804653084887)) (node (lf 3416479) (lf 6789149499130388987926) (lf 3416479) (lf 3416479))) (node (node (lf 10403111055) (lf 119855089664007) (lf 10403111055) (lf 10403111055)) (node (lf 33539064504365) (lf 8043744285419708792884) (lf 33539064504365) (lf 33539064504365)) (node (lf 123160135155924) (lf 6936669403027247153164) (lf 123160135155924) (lf 123160135155924)) (node (lf 3178809) (lf 7674584212968361459744) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1171591) (lf 3375473) (lf 8560118003799113007142) (lf 1171591)) (node (lf 11879653543) (lf 1008922871206674460) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575395639430) (lf 8486466146488078221370) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811083) (lf 990879888481452046) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 139646432673799) (lf 990906279847919676) (lf 3288473613)) (node (lf 11142112670088899674126) (lf 8265096202707324796972) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 6107586579) (lf 981902374833176662) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 8560027921910960783380) (lf 8523817079) (lf 8523817079))) (node (node (lf 5973155865) (lf 981886982274367546) (lf 5973155865) (lf 5973155865)) (node (lf 9002857884217955877012) (lf 9371900848231422787630) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 855787289937690684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211535) (lf 990895282181341206) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 139646433427463) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 1035926878664048692) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 6789140486433576091660) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309887) (lf 7969786161343779700768) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1646727) (lf 3539321) (lf 990893084902883376) (lf 1646727)) (node (lf 11611234467) (lf 1035951066443415580) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 102262903865402) (lf 14027399365) (lf 14027399365)) (node (lf 893005) (lf 999895883829346318) (lf 893005) (lf 893005))) (node (node (lf 1543675923) (lf 810743599364210734) (lf 1044957172092174398) (lf 1543675923)) (node (lf 3288719405) (lf 1008900882584829996) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623764) (lf 1035947769116541018) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13872496543863466164312) (lf 7010609506107596963860) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738707987) (lf 8926494796) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136309) (lf 95665834098734) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297584074776) (lf 6124958620587021942796) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178785) (lf 6493974574551758274586) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 95661135872028) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 123151745384502) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709622460577) (lf 7969822179145682452492) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375437) (lf 990895282852429856) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 990910676015448096) (lf 286731)) (node (lf 56628540153895) (lf 5100716060) (lf 56628540153895) (lf 56628540153895)) (node (lf 13356277955) (lf 119855089664054) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238713586335814) (lf 999913475881435148) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 13624254603) (lf 94567060045852) (lf 8560226095687728234544) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 7896017206044386557996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436432455) (lf 123153356161100) (lf 5436432455) (lf 5436432455)) (node (lf 974931) (lf 990874391325884436) (lf 974931) (lf 974931))) (node (node (lf 117110136283283) (lf 954862085975212084) (lf 1044957173837004888) (lf 117110136283283)) (node (lf 12550824083) (lf 95662612332590) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 138003474382860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783983) (lf 6125039690877872898070) (lf 17114783983) (lf 17114783983))) (node (node (lf 33537050976269) (lf 117656804851798) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124557991190806554) (lf 954862082686812212) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350227) (lf 990873291277369356) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178801) (lf 7674692296060883664922) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106501) (lf 3457383) (lf 999903581887250468) (lf 106501)) (node (lf 1384489) (lf 102262903357468) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1035930175722324026) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 999881590177972238) (lf 8121032807) (lf 8121032807))) (node (node (lf 94567664820356) (lf 126450682527749) (lf 999913478834225208) (lf 94567664820356)) (node (lf 8707709976289488486540) (lf 8264979109117012951084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15034097808) (lf 981901275321548884) (lf 15034097808) (lf 15034097808)) (node (lf 1126035163149123762) (lf 7010483405318030360596) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 14429642899) (lf 119855693643830) (lf 14429642899) (lf 14429642899)) (node (lf 103915996995749) (lf 9371783754641110941742) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415255) (lf 936838889090973732) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 7969741119849947774998) (lf 3178761) (lf 3178761))) (node (node (lf 14966546575) (lf 1144037459580928096) (lf 14966546575) (lf 14966546575)) (node (lf 68723570860077) (lf 963869284625989684) (lf 68723570860077) (lf 68723570860077)) (node (lf 15034196180) (lf 999883789067042828) (lf 15034196180) (lf 15034196180)) (node (lf 3309881) (lf 6494001599448057430048) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598023) (lf 3482023) (lf 999902482509824038) (lf 598023)) (node (lf 12416524453) (lf 1144030862041055260) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 8265123232001670463546) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 7674584203072756809742) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 94566925910060) (lf 999917877149237308) (lf 5436219409)) (node (lf 97318524477583) (lf 8043744281021662281772) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 1008923972597448790) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 6789194534027151147028) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877015) (lf 102263507877946) (lf 14563877015) (lf 14563877015)) (node (lf 31339772796951) (lf 963865986091106350) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426882133) (lf 972880880249536572) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 999903580947726358) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164750401552) (lf 810742494416699420) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216672815) (lf 1144013269855338548) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321437) (lf 7010510422517748121612) (lf 15101321437) (lf 15101321437)) (node (lf 3178821) (lf 6936804522011184791584) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646725) (lf 3391869) (lf 7305757426680649449520) (lf 1646725)) (node (lf 12550791339) (lf 126451891093532) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 1008922871206674508) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 990895281644470286) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 837765197128482862) (lf 7969930296323065118788) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 1035922480617537580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530389) (lf 1144034160576233562) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040507) (lf 990895282047123476) (lf 1040507) (lf 1040507))) (node (node (lf 14698111123) (lf 963886877416013908) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119897) (lf 98961147215924) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311441764505) (lf 7010402336126691033100) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178789) (lf 7674566195271317061658) (lf 3178789) (lf 3178789))) (node (node (lf 801734203301724323) (lf 981880382318559260) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12819308721) (lf 139646433067062) (lf 12819308721) (lf 12819308721)) (node (lf 843875) (lf 7674692288364302270476) (lf 843875) (lf 843875)) (node (lf 3359055) (lf 7674701306558673305632) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1044956070567280672) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 123151745204252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 123153624596534) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 1044956069225103372) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476885643) (lf 98965106622492) (lf 1044956071641022512) (lf 11476885643)) (node (lf 103915460059301) (lf 837764092583657516) (lf 103915460059301) (lf 103915460059301)) (node (lf 183623811153934) (lf 126452159529036) (lf 183623811153934) (lf 183623811153934)) (node (lf 679987) (lf 6493947549655459119124) (lf 679987) (lf 679987))) (node (node (lf 7822230218758660702340) (lf 1008905281637974068) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538930286613) (lf 1008901980485500974) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587159) (lf 846758100450377748) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114587327) (lf 7010483406417541988374) (lf 17114587327) (lf 17114587327))) (node (node (lf 10805797007) (lf 1144031961552699397) (lf 10805797007) (lf 10805797007)) (node (lf 103916399583387) (lf 98964100186164) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 6493929530858903093260) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309873) (lf 8560136011600552755226) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155205) (lf 3228009) (lf 6789194543922755797030) (lf 1155205)) (node (lf 7046766631) (lf 119852807847964) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 7896161328929044070458) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032745) (lf 999883789201260558) (lf 8121032745) (lf 8121032745))) (node (node (lf 11745222795) (lf 8053293063) (lf 122060556140600) (lf 11745222795)) (node (lf 26941189349415) (lf 9371783753541599313964) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839167571) (lf 9371954912317672259668) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 990879888884105236) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797335) (lf 8321941511) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 1008901980485681198) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 846773493613166640) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293449) (lf 990888685111476246) (lf 3293449) (lf 3293449))) (node (node (lf 14966841495) (lf 126452159528965) (lf 14966841495) (lf 14966841495)) (node (lf 68723570810909) (lf 981883682867068980) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321431) (lf 6789122472035066576908) (lf 15101321431) (lf 15101321431)) (node (lf 3473723) (lf 7674593220167616217120) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598033) (lf 3424627) (lf 990906278371524646) (lf 598033)) (node (lf 15637881001) (lf 117655797940252) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 9371927876426256826426) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 7305658328797149446158) (lf 2056431) (lf 2056431))) (node (node (lf 14026940559) (lf 954857687928700972) (lf 7969876249829001691198) (lf 14026940559)) (node (lf 7010555477762724118670) (lf 963864886579478572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569923) (lf 9371981935014948159574) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 990888684977258516) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458905) (lf 1144016568994218042) (lf 12416458905) (lf 12416458905)) (node (lf 34638307581975) (lf 981880384332185646) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 936853182742134846) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162391) (lf 7969885235038023893014) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164750401552) (lf 954857684640038940) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1432213954964668462) (lf 981886979388424246) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15101321425) (lf 7010555458514021908492) (lf 15101321425) (lf 15101321425)) (node (lf 3293509) (lf 7969822190140798730272) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384601) (lf 3506557) (lf 999902483180912688) (lf 1384601)) (node (lf 6862972516324592599178) (lf 139646433427484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167996995) (lf 1144030862041055308) (lf 5167996995) (lf 5167996995)) (node (lf 17114718383) (lf 999903580410855438) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 981880385204600878) (lf 999913479773749318) (lf 12013723795)) (node (lf 11879686313) (lf 1144008871808827436) (lf 11879686313) (lf 11879686313)) (node (lf 134705007239381) (lf 9371981940512506298464) (lf 134705007239381) (lf 134705007239381)) (node (lf 2056411) (lf 990896381558767636) (lf 2056411) (lf 2056411))) (node (node (lf 120409073868947) (lf 116557159006292) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622761) (lf 1035926877187260468) (lf 12416622761) (lf 12416622761)) (node (lf 123709622493337) (lf 999877191997177868) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309861) (lf 990882088310046746) (lf 3309861) (lf 3309861))) (node (node (lf 10773132748219717271556) (lf 95665833492508) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1564833) (lf 1035944469373550646) (lf 1564833) (lf 1564833)) (node (lf 15906709701) (lf 8560136003903971360780) (lf 15906709701) (lf 15906709701)) (node (lf 3375445) (lf 8560145022098342395936) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 990888686051000356) (lf 1204359)) (node (lf 127004935774371) (lf 139646432886812) (lf 127004935774371) (lf 127004935774371)) (node (lf 97926090784102505085681668) (lf 1144040757645852726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 7010429358823966933006) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 24740957921293) (lf 102258473926661) (lf 990895284463042616) (lf 24740957921293)) (node (lf 130304007577765) (lf 1008900880973873196) (lf 130304007577765) (lf 130304007577765)) (node (lf 663629) (lf 139646433460300) (lf 663629) (lf 663629)) (node (lf 2007251) (lf 7674539170375017906196) (lf 2007251) (lf 2007251))) (node (node (lf 10256632912558071889926) (lf 98964972994612) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 64325255864341) (lf 1144009971319881774) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419007622332438) (lf 792721501991600160) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 7969714098252183502870) (lf 3162371) (lf 3162371))) (node (node (lf 12819112087) (lf 119854821228549) (lf 12819112087) (lf 12819112087)) (node (lf 9224227824150619963546) (lf 8486457135990288580660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 5903651734897633214476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473717) (lf 122060555894810) (lf 3473717) (lf 3473717)))) (node (node (node (lf 122887) (lf 3391851) (lf 8560081975002093977638) (lf 122887)) (node (lf 3825606697) (lf 8322121756) (lf 3825606697) (lf 3825606697)) (node (lf 963880284776317062) (lf 954865383906115642) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108541313192) (lf 7010483402019495477262) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 2214731791) (lf 8321728519) (lf 990896384243122236) (lf 2214731791)) (node (lf 34637904994319) (lf 94566053675052) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 1144030862041382996) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 6789140490831622602772) (lf 2007253) (lf 2007253))) (node (node (lf 3825410069) (lf 139646432886791) (lf 3825410069) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 8043735274921919152174) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 138003474677808) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 990893083158052886) (lf 3244301) (lf 3244301))) (node (node (lf 999903581619568790) (lf 8926494840) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12685107373) (lf 1008905280631341108) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 990879888347234316) (lf 17114587355) (lf 17114587355)) (node (lf 3309885) (lf 6789194540624220913696) (lf 3309885) (lf 3309885)))) (node (node (node (lf 79791760605869320014184452) (lf 3408249) (lf 999917875672842278) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 1035947767908483100) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 9371954898024021098554) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 999890386271125518) (lf 1663147) (lf 1663147))) (node (node (lf 14027071633) (lf 94566926450732) (lf 8560226103384309628990) (lf 14027071633)) (node (lf 8781505959783715618958) (lf 981879284820557868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369429) (lf 8486511200076538052698) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 7969822183543728963604) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 123154228576332) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 1008901982096457774) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769417) (lf 972891875365814352) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 999913476552523798) (lf 3293463) (lf 3293463))) (node (node (lf 15100813457) (lf 1035922479140667420) (lf 15100813457) (lf 15100813457)) (node (lf 1564847) (lf 1144016568389681206) (lf 1564847) (lf 1564847)) (node (lf 15101305041) (lf 999895883695128588) (lf 15101305041) (lf 15101305041)) (node (lf 3227975) (lf 7010609512704666730528) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 3408255) (lf 7674728336952530599984) (lf 1138699)) (node (lf 33538124898317) (lf 783720898263105580) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698504387) (lf 117655797940300) (lf 14698504387) (lf 14698504387)) (node (lf 202317388120112) (lf 8560226076996030562318) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 7748434236364146507923) (lf 1035923578652311557) (lf 1044956073117417542) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 7822230230848925761582) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 126452159676518) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711436586065756220) (lf 999913476418306068) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 18143888236557) (lf 1144030862041055239) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399019) (lf 837768491838160948) (lf 34638710399019) (lf 34638710399019)) (node (lf 977398781112287384) (lf 6051198665889813790732) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260711) (lf 6936768489915630878746) (lf 3260711) (lf 3260711))) (node (node (lf 12148056227) (lf 954862082686615580) (lf 12148056227) (lf 12148056227)) (node (lf 1548449) (lf 981902372551442486) (lf 1548449) (lf 1548449)) (node (lf 15637979301) (lf 8560145011103226118156) (lf 15637979301) (lf 15637979301)) (node (lf 3424599) (lf 8560172043696106668064) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 990906277968871456) (lf 90119)) (node (lf 6641602578041397330052) (lf 98964368424988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 855787295642878112) (lf 1144031961552699446) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 134156257886372) (lf 7969885229540465754124) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 9597722763) (lf 94560953008133) (lf 7969930285327948841008) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 9371729710346070769708) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827885064449117683724) (lf 119855089664076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 958547) (lf 6789077440436839301140) (lf 958547) (lf 958547))) (node (node (lf 83418980732527781374738436) (lf 1144009971790233646) (lf 1044956073788506192) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 810743598760230958) (lf 12148170915) (lf 12148170915)) (node (lf 8117540287063797563540) (lf 666609717308719116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1720444884832141374) (lf 1044957169273602068) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 18143888187405) (lf 117655797940229) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 837768494790950964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547387064346) (lf 7010429357724455305228) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3522861) (lf 990893083426488346) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3359079) (lf 7674692301558441803812) (lf 1597587)) (node (lf 1035920284480454790) (lf 1008908577555300380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14295802051) (lf 963872580610654266) (lf 14295802051) (lf 14295802051)) (node (lf 1108013067185733798) (lf 6124994650483552600078) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 774698310208405636) (lf 119855827861532) (lf 7969876246530466807864) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 837764093791649836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15034097864) (lf 9371909876321398472788) (lf 15034097864) (lf 15034097864)) (node (lf 2056403) (lf 6493974571253223391252) (lf 2056403) (lf 2056403))) (node (node (lf 10268893331) (lf 116557158711350) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025196665124454420) (lf 8264979110216524578862) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 138003474546720) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 6936723451720333836310) (lf 3514795) (lf 3514795))) (node (node (lf 12819062935) (lf 1035951066443415557) (lf 12819062935) (lf 12819062935)) (node (lf 33539064504349) (lf 8265105214304626065460) (lf 33539064504349) (lf 33539064504349)) (node (lf 123160135155924) (lf 7010456379322219577356) (lf 123160135155924) (lf 123160135155924)) (node (lf 3211577) (lf 990882088712699936) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1237127) (lf 3408241) (lf 7010609516003201613862) (lf 1237127)) (node (lf 12416524455) (lf 1035944469373550620) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 963872582892437562) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 999887087736193038) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 139647037456412) (lf 999913479102660668) (lf 5435957261)) (node (lf 11142112669538808283150) (lf 954857687056285740) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430150867) (lf 9371927891819419615318) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 6936723450620822208532) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 1008908580038639674) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424645268) (lf 8265105211006091182126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 882808887701962812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 999902481436082198) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777241) (lf 139647037456504) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576148527) (lf 9371981916323250487348) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556769312) (lf 7674584201973245181964) (lf 193520556769312) (lf 193520556769312)) (node (lf 3350935) (lf 990888685782564896) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 3187075) (lf 8560118009296671146032) (lf 1187973)) (node (lf 12550774955) (lf 123153356161052) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 1144016568390189114) (lf 14564270277) (lf 14564270277)) (node (lf 892973) (lf 7674674275065304383502) (lf 892973) (lf 892973))) (node (node (lf 1812111379) (lf 95666437537838) (lf 7674737355146901635140) (lf 1812111379)) (node (lf 3288719401) (lf 1008900882853265452) (lf 3288719401) (lf 3288719401)) (node (lf 12544308434414017740820) (lf 1035947769384976474) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466164280) (lf 7231970434992514236436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 50031738707979) (lf 139646903238732) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279136297) (lf 1144009971320422446) (lf 66524279136297) (lf 66524279136297)) (node (lf 103972048137830297449857048) (lf 6493893502061884063756) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3211553) (lf 6789122479731647971354) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 837765192095219740) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 126450682921014) (lf 17114325179) (lf 17114325179)) (node (lf 15101272225) (lf 990893082486964236) (lf 15101272225) (lf 15101272225)) (node (lf 3391821) (lf 999902482107170848) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 999917875270189088) (lf 286739)) (node (lf 30239724199971) (lf 116553870131228) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624713411) (lf 1144034160575987766) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238713586335782) (lf 8560226075896518934540) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 10403045515) (lf 95666437472284) (lf 990910677089189936) (lf 10403045515)) (node (lf 90673421238057828838834188) (lf 8264952087519248678956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436399631) (lf 123153624596556) (lf 5436399631) (lf 5436399631)) (node (lf 974899) (lf 8559964871516177481748) (lf 974899) (lf 974899))) (node (node (lf 117110136316053) (lf 963869285229969460) (lf 127558248792168) (lf 117110136316053)) (node (lf 837768498751226002) (lf 954858784151748654) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002018649834291348) (lf 846754801915494414) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783967) (lf 6493974572352735019030) (lf 17114783967) (lf 17114783967))) (node (node (lf 10478020867438799962132) (lf 117656066375685) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105016045559963) (lf 981883680853688372) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350219) (lf 999880490532110348) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211569) (lf 7969840201240773361690) (lf 3211569) (lf 3211569)))) (node (node (node (lf 172037) (lf 3539303) (lf 7969930278730879074340) (lf 172037)) (node (lf 2751782949) (lf 1144016568389681180) (lf 2751782949) (lf 2751782949)) (node (lf 5839069255) (lf 102262635069498) (lf 5839069255) (lf 5839069255)) (node (lf 7047274569) (lf 6125012664882062114830) (lf 7047274569) (lf 7047274569))) (node (node (lf 1171471) (lf 126452897726492) (lf 8560226100085774745656) (lf 1171471)) (node (lf 8707709974640019669132) (lf 8486340038001930223660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329702032) (lf 9371927890719907987540) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007157) (lf 7305631310497920057364) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 8926462006) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996995733) (lf 954858784151928878) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631495) (lf 936838890701586468) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 990883187553255446) (lf 3211529) (lf 3211529))) (node (node (lf 14966841499) (lf 1144037459715145824) (lf 14966841499) (lf 14966841499)) (node (lf 68723570860061) (lf 9371909858729212428340) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025195735) (lf 8559982881516640485388) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359035) (lf 6789149504627947126816) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335877) (lf 3539313) (lf 7674701309857208188966) (lf 335877)) (node (lf 15637749925) (lf 981902372551442460) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 8486484160886587736122) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 6494001589552452780046) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 837764097616855084) (lf 122060556173372) (lf 9731956877)) (node (lf 131403519221903) (lf 8265105209906579554348) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 9371954913417183887446) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 6936768486617095995412) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780629) (lf 102262903357447) (lf 10805780629) (lf 10805780629)) (node (lf 34638441930791) (lf 9371909855430677545006) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 120958896332860) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277077) (lf 7674728322658879438870) (lf 3277077) (lf 3277077))) (node (node (lf 1297089471455658008) (lf 94561624227868) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1432179320012849198) (lf 102259682132022) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123710025179345) (lf 7674593209172499939340) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195205) (lf 7010591498306157215776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253521) (lf 3416479) (lf 7674692308155511570480) (lf 1253521)) (node (lf 11745452171) (lf 126452159528988) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 1035944469373550668) (lf 15638143177) (lf 15638143177)) (node (lf 1941677) (lf 999902480899211278) (lf 1941677) (lf 1941677))) (node (node (lf 12013707411) (lf 95666437718062) (lf 8560226106682844512324) (lf 12013707411)) (node (lf 11879702701) (lf 9371981911925203976236) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785941) (lf 1144034160576266330) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007707) (lf 999902481301864468) (lf 1007707) (lf 1007707))) (node (node (lf 12550627467) (lf 981901275925528660) (lf 12550627467) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 954862082686631988) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509769) (lf 7674485122781442850828) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195173) (lf 990879889286758426) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 1008901980485435420) (lf 1351717) (lf 1351717)) (node (lf 12819308705) (lf 963886874261880886) (lf 12819308705) (lf 12819308705)) (node (lf 811075) (lf 7969840193544191967244) (lf 811075) (lf 811075)) (node (lf 3408207) (lf 7969849211738563002400) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1044957170078908448) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 126450682740764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 945866985711370435) (lf 1144037459110920246) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 131407277777063) (lf 5903624714399380570126) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624369291) (lf 3624108037) (lf 7010609525898806263864) (lf 13624369291)) (node (lf 95119232770189) (lf 94563100704812) (lf 95119232770189) (lf 95119232770189)) (node (lf 183623811121166) (lf 1144040757645852748) (lf 183623811121166) (lf 183623811121166)) (node (lf 111830139851395718072385586) (lf 6789095454835348815892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954862087049461892) (lf 1035926877187244037) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325524332597) (lf 1035923578652377134) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106488855) (lf 120956211978260) (lf 48934106488855) (lf 48934106488855)) (node (lf 9408965512754617893054) (lf 7231844335302459260950) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12819112091) (lf 1144031961552699399) (lf 12819112091) (lf 12819112091)) (node (lf 105015911211163) (lf 98964368621620) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 6936651388628737638412) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 990896381961420826) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3260777) (lf 6936768496512700645414) (lf 1220741)) (node (lf 3288670245) (lf 123151745384476) (lf 3288670245) (lf 3288670245)) (node (lf 118210990497987) (lf 8043735281518988918842) (lf 118210990497987) (lf 118210990497987)) (node (lf 13282196222757367775272) (lf 6125039686479826386958) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 783705509597364358) (lf 9060679708) (lf 1044956072177893432) (lf 783705509597364358)) (node (lf 26941189349391) (lf 954857684640301100) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107603027) (lf 9371981933915436531796) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 999887088138846228) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410071) (lf 9060712502) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025317) (lf 95665565302830) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 1130506872374657072) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 6936804516513626652694) (lf 3326217) (lf 3326217))) (node (node (lf 14966841487) (lf 1144040757645852677) (lf 14966841487) (lf 14966841487)) (node (lf 68723570745373) (lf 981883683135504436) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114603743) (lf 6936696424625011425292) (lf 17114603743) (lf 17114603743)) (node (lf 3506491) (lf 7969741125347505913888) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335897) (lf 3506547) (lf 999913477626265638) (lf 335897)) (node (lf 1400875) (lf 117656066375708) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 8486511182484352008250) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 7674593210272011567118) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 963864887183458348) (lf 999907981678657598) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 9371909854331165917228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 117656066654294) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 999895884231999508) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942553) (lf 116557158711372) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407855654) (lf 981880384600621102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882073) (lf 972881979761164350) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211543) (lf 999907978994302998) (lf 3211543) (lf 3211543))) (node (node (lf 1319065) (lf 963864884028997660) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 1008908577555300406) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961617) (lf 7231916387398939181068) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342661) (lf 990893083829141536) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646745) (lf 3539325) (lf 8560136023695180660784) (lf 1646745)) (node (lf 1417261) (lf 139646433460252) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 981902372551442508) (lf 6107537483) (lf 6107537483)) (node (lf 139654017630382) (lf 990900779202691086) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14161207443) (lf 1008901980485435397) (lf 8560226107782356140102) (lf 14161207443)) (node (lf 11879686289) (lf 810743594062610478) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237781) (lf 123153624793184) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056379) (lf 999903580813508628) (lf 2056379) (lf 2056379))) (node (node (lf 120409073868939) (lf 116557159039060) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622745) (lf 98964100005940) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905638600) (lf 5534689831825006821388) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3162407) (lf 6494001596149522546714) (lf 3162407) (lf 3162407))) (node (node (lf 95119098552483) (lf 1144009971319816220) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685090977) (lf 116556286296118) (lf 12685090977) (lf 12685090977)) (node (lf 15906709669) (lf 7674701295563557027852) (lf 15906709669) (lf 15906709669)) (node (lf 3391829) (lf 7305793446681575456800) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 8560081973902582349860) (lf 1204363)) (node (lf 127005338443943) (lf 102259682131996) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953832472922519257092) (lf 8322482230) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 7674512145478718750734) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42333143965709) (lf 102263641554972) (lf 999902483717783608) (lf 42333143965709)) (node (lf 103915460010125) (lf 1035922479140749356) (lf 103915460010125) (lf 103915460010125)) (node (lf 794705) (lf 8043744303011894837332) (lf 794705) (lf 794705)) (node (lf 2007219) (lf 990876590349172756) (lf 2007219) (lf 2007219))) (node (node (lf 10256777027746147745798) (lf 98965107212340) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538661720085) (lf 837765193303277614) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110882003) (lf 846764697520144416) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195139) (lf 990879889018322966) (lf 3195139) (lf 3195139))) (node (node (lf 14966595735) (lf 119855693889626) (lf 14966595735) (lf 14966595735)) (node (lf 9224218816401005428890) (lf 954862085102796852) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 6125012663782550487052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522869) (lf 6493992592248802672672) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3457387) (lf 6936804525309719674918) (lf 188423)) (node (lf 7046832169) (lf 139646433067036) (lf 7046832169) (lf 7046832169)) (node (lf 1035937878814244998) (lf 9371900854828492554298) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893027) (lf 7305631307199385174030) (lf 893027) (lf 893027))) (node (node (lf 3288473615) (lf 9060712476) (lf 999903583497863228) (lf 3288473615)) (node (lf 34637770743823) (lf 94566322110508) (lf 34637770743823) (lf 34637770743823)) (node (lf 5839151171) (lf 8265123247394833252438) (lf 5839151171) (lf 5839151171)) (node (lf 2007221) (lf 6936714443421567451156) (lf 2007221) (lf 2007221))) (node (node (lf 5972893717) (lf 102263507484730) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 8265096203806836424750) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 846777891659677752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260685) (lf 7010609507207108591638) (lf 3260685) (lf 3260685))) (node (node (lf 999903581619568782) (lf 8322482183) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 103916399665325) (lf 1008905280899776564) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114587351) (lf 999887087601975308) (lf 17114587351) (lf 17114587351)) (node (lf 3162431) (lf 6936768493214165762080) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1187975) (lf 3424633) (lf 122060555993126) (lf 1187975)) (node (lf 3959775267) (lf 119854821228572) (lf 3959775267) (lf 3959775267)) (node (lf 14027399367) (lf 1035930176930496570) (lf 14027399367) (lf 14027399367)) (node (lf 1126030764565676202) (lf 6936768483318561112078) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 14027202705) (lf 94566926483500) (lf 999917877283455038) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 981879285088993324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1008926171352268890) (lf 46734814781461) (lf 46734814781461)) (node (lf 139654554501334) (lf 990893083023835156) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 32437539397651) (lf 126450682920965) (lf 32437539397651) (lf 32437539397651)) (node (lf 1515577) (lf 1008901982364893230) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 120960238510160) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326231) (lf 8560226081394077073430) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 94566053412892) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 116553870311478) (lf 17114325167) (lf 17114325167)) (node (lf 123709890896033) (lf 6936804511016068513804) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260743) (lf 7231970441589584003104) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006739467) (lf 3441023) (lf 7969876242132420296752) (lf 1006739467)) (node (lf 26941055082509) (lf 7895990184446622285868) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 117656066375756) (lf 14698504331) (lf 14698504331)) (node (lf 202317387923504) (lf 990910674807488526) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1220629) (lf 1035923580733145134) (lf 990910679236673616) (lf 1220629)) (node (lf 3959857203) (lf 8043591159733843034158) (lf 3959857203) (lf 3959857203)) (node (lf 134705007206597) (lf 1144040757646000230) (lf 134705007206597) (lf 134705007206597)) (node (lf 1711436586065690684) (lf 990910675210141716) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 33537319477275) (lf 1008923970718318597) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638710399003) (lf 7896044232040197341236) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 6124985642184786214924) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3309863) (lf 7010555466210603302938) (lf 3309863) (lf 3309863))) (node (node (lf 99517413531813) (lf 963869282075574300) (lf 99517413531813) (lf 99517413531813)) (node (lf 12416589985) (lf 1008923970718318646) (lf 12416589985) (lf 12416589985)) (node (lf 134156258181316) (lf 7674728317161321299980) (lf 134156258181316) (lf 134156258181316)) (node (lf 3473751) (lf 7674737335355692335136) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 155655) (lf 3293529) (lf 999913477223612448) (lf 155655)) (node (lf 1368103) (lf 1144013269854748700) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 1008926169741606966) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 7969930265536739541004) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 94566925828124) (lf 990906279042613296) (lf 10403029131)) (node (lf 90673421238059478307651620) (lf 810742494550982700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 1144034160575987788) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958515) (lf 6936651393026784149524) (lf 958515) (lf 958515))) (node (node (lf 83418980840614172431630340) (lf 98964972421172) (lf 122060556402776) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 9371756733043346669614) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 846753702403866636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884832141374) (lf 5903651740395191353366) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 33537319477269) (lf 117656670634070) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550600218) (lf 837768495059386420) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1558312547386998810) (lf 7231790286609372577804) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3457327) (lf 999900282681229338) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3408231) (lf 999902482375606308) (lf 1597603)) (node (lf 1035923583082487942) (lf 1035930175722176540) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14295834821) (lf 981886979388571706) (lf 14295834821) (lf 14295834821)) (node (lf 1108016365720617126) (lf 6936651389728249266190) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 79174300680324) (lf 123151744991237) (lf 990899682509619256) (lf 79174300680324)) (node (lf 8707709976289488486564) (lf 7896044227642150830124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159329702032) (lf 8265123246295321624660) (lf 123159329702032) (lf 123159329702032)) (node (lf 2056371) (lf 6789122476433113088020) (lf 2056371) (lf 2056371))) (node (node (lf 118207768879251) (lf 117653515976709) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 837765196256067630) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 122056528912416) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567))) (node (node (lf 14966546583) (lf 123154228772960) (lf 14966546583) (lf 14966546583)) (node (lf 68723570860085) (lf 8486466143189543338036) (lf 68723570860085) (lf 68723570860085)) (node (lf 15034196186) (lf 7674539165976971395084) (lf 15034196186) (lf 15034196186)) (node (lf 3227961) (lf 999889287967440928) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1368199) (lf 3441009) (lf 7674692302657953431590) (lf 1368199)) (node (lf 15637749927) (lf 116556286296092) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 963872583160873018) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 8560009904213916385294) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 783720902088310828) (lf 8560226102284798001212) (lf 3288604689)) (node (lf 97318524510351) (lf 954857687324721196) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698586323) (lf 8486511197877514797142) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 7010510426915794632724) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780631) (lf 102263507845178) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930803) (lf 8486466139891008454702) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777753) (lf 891816086956720188) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 7674701301061115166742) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777233) (lf 139646903238780) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216705591) (lf 98964368982068) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556703776) (lf 990882087370522636) (lf 193520556703776) (lf 193520556703776)) (node (lf 3547567) (lf 999895885037305888) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3219847) (lf 7010609521500759752752) (lf 1253509)) (node (lf 11611234443) (lf 123153624596508) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1144016568390221882) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 7010609502809062080526) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812127763) (lf 95666571755566) (lf 990900782826569796) (lf 1812127763)) (node (lf 3288719377) (lf 9371954890327439704108) (lf 3288719377) (lf 3288719377)) (node (lf 121510599237843) (lf 9371981937213971415130) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872496543863466033208) (lf 7674692292762348781588) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10404368996933625331722) (lf 139646433067015) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 66524279136281) (lf 1144009971320455214) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622509781) (lf 6789041407241773760524) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244321) (lf 6936696432321592819738) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 95662612267036) (lf 11476983971) (lf 11476983971)) (node (lf 17114325167) (lf 8053686326) (lf 17114325167) (lf 17114325167)) (node (lf 15101206689) (lf 7010609501709550452748) (lf 15101206689) (lf 15101206689)) (node (lf 3440973) (lf 8560136014899087638560) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 8560262115688654241824) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 117653515976732) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161584323) (lf 1035951066443415606) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 990910674673270796) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11476787339) (lf 95666571690012) (lf 999917876343930928) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 810742499248603180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 183623811153990) (lf 1144037459110920268) (lf 183623811153990) (lf 183623811153990)) (node (lf 811091) (lf 5903651739295679725588) (lf 811091) (lf 811091))) (node (node (lf 810731505810817156) (lf 981883683739484212) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 963865983540707374) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 936826794463068174) (lf 1761367) (lf 1761367)) (node (lf 17114718431) (lf 6789122477532624715798) (lf 17114718431) (lf 17114718431))) (node (node (lf 10478020865789331144716) (lf 117656670666838) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103916399648939) (lf 1008905279020564532) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610379350171) (lf 8559955859918876213260) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244337) (lf 990895282449776666) (lf 3244337) (lf 3244337)))) (node (node (node (lf 303109) (lf 3178857) (lf 990906278237306916) (lf 303109)) (node (lf 3288670247) (lf 116553870311452) (lf 3288670247) (lf 3288670247)) (node (lf 6912811079) (lf 102262903504954) (lf 6912811079) (lf 6912811079)) (node (lf 7047274537) (lf 6493947546356924235790) (lf 7047274537) (lf 7047274537))) (node (node (lf 9961448974183116652550) (lf 8053293061) (lf 990910677626060856) (lf 9961448974183116652550)) (node (lf 8707709976289488437388) (lf 837764096744439852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159329702032) (lf 8486511196778003169364) (lf 123159329702032) (lf 123159329702032)) (node (lf 8389599349) (lf 7674566191972782178324) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 8321941509) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 963865983540887598) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631447) (lf 846767996055027750) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 8560036930209727168534) (lf 3227913) (lf 3227913))) (node (node (lf 12819030159) (lf 126451891093509) (lf 12819030159) (lf 12819030159)) (node (lf 33538661785629) (lf 8265123228703135580212) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862875) (lf 6125039685380314759180) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391803) (lf 6936723457217891975200) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204817) (lf 3359091) (lf 990896382766727206) (lf 204817)) (node (lf 12416589993) (lf 1008923970718318620) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 981886981401952314) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 6789149494732342476814) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 837764097751072812) (lf 1044956072446328892) (lf 10805715087)) (node (lf 96218744414351) (lf 8486466138791496826924) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 1035945570093285462) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 7010555462912068419604) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393365) (lf 102263642095674) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930775) (lf 8265123225404600696878) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 122058407960636) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293461) (lf 7969876227838769135638) (lf 3293461) (lf 3293461))) (node (node (lf 1297089471455658000) (lf 837764092583575580) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1432213954964701238) (lf 954865381221548086) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 15101321433) (lf 990883186882166796) (lf 15101321433) (lf 15101321433)) (node (lf 3227973) (lf 7305739403486046912544) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384593) (lf 3441021) (lf 7969840213335401267248) (lf 1384593)) (node (lf 12550758563) (lf 1144040757645852700) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 116556286296140) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 7674701296663068655630) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 954858787440328750) (lf 8560262135479863541828) (lf 14161191059)) (node (lf 11879702697) (lf 94566322470956) (lf 11879702697) (lf 11879702697)) (node (lf 117112149942421) (lf 1035951067651424352) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 8560136008302017871892) (lf 1007675) (lf 1007675))) (node (node (lf 14698111115) (lf 1008922873824018516) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289750265880) (lf 963869282075590708) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509721) (lf 7969633027961332547596) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227941) (lf 999887088541499418) (lf 3227941) (lf 3227941))) (node (node (lf 88253503491431971867082756) (lf 1035923578652311580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564857) (lf 981901273039798326) (lf 1564857) (lf 1564857)) (node (lf 811043) (lf 990895281510252556) (lf 811043) (lf 811043)) (node (lf 3440975) (lf 990896382364074016) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 6789194542823244169252) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 8053506076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 126451891093558) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 6124985643284297842702) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 8925921308) (lf 7674692312553558081592) (lf 1155085)) (node (lf 103915460059277) (lf 963864884029079596) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 8322482252) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 6936669407425293664276) (lf 2023669) (lf 2023669))) (node (node (lf 954862087250813060) (lf 1035926879268028468) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638464533) (lf 95665565122606) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 846759199962005526) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089185) (lf 7305631311597431685142) (lf 2089185) (lf 2089185))) (node (node (lf 14966595739) (lf 1008926172358901850) (lf 14966595739) (lf 14966595739)) (node (lf 9224227824150620029098) (lf 1144013269854945332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 990874390789013516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391797) (lf 999903581216161818) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1351813) (lf 3309929) (lf 990888686185218086) (lf 1351813)) (node (lf 3825541157) (lf 126450682920988) (lf 3825541157) (lf 3825541157)) (node (lf 127008023060679) (lf 8265096210403906191418) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 6493974567954688507918) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 8321728517) (lf 7674701321951836094524) (lf 1187857)) (node (lf 34637904994343) (lf 963864884029259820) (lf 34637904994343) (lf 34637904994343)) (node (lf 5704933443) (lf 116556555026516) (lf 5704933443) (lf 5704933443)) (node (lf 8389566517) (lf 8560009907512451268628) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 139646432886789) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025301) (lf 95665833738286) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068439) (lf 936845486160740400) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178765) (lf 7674674279463350894614) (lf 3178765) (lf 3178765))) (node (node (lf 855771900466610318) (lf 1144040758250029158) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 11658900734476825231388) (lf 9371927873127721943092) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 140202699612375) (lf 7010483400919983849484) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522875) (lf 990883188224344096) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598041) (lf 3252619) (lf 8560226090190170095654) (lf 598041)) (node (lf 3154485291) (lf 1144031961552699420) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 1008908579166224442) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 7969741115451901263886) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 981879285692973100) (lf 990906279982137406) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 8265123224305089069100) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8043744303020015894674) (lf 1144031961552978006) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783975) (lf 6936804515414115024916) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 117656670355532) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 9371927869829187059758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 120959030550590) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 7969930271034297679894) (lf 3227927) (lf 3227927))) (node (node (lf 1319057) (lf 981879282806915100) (lf 1319057) (lf 1319057)) (node (lf 1564859) (lf 102262634922038) (lf 1564859) (lf 1564859)) (node (lf 15101305049) (lf 7674638245168773726220) (lf 15101305049) (lf 15101305049)) (node (lf 3162439) (lf 999900283083882528) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646761) (lf 3359103) (lf 990896383437815856) (lf 1646761)) (node (lf 33538393350187) (lf 783720896786710572) (lf 33538393350187) (lf 33538393350187)) (node (lf 745547) (lf 1008923970718318668) (lf 745547) (lf 745547)) (node (lf 7047094321) (lf 990906276760911886) (lf 7047094321) (lf 7047094321))) (node (node (lf 12013756563) (lf 1008901982968873006) (lf 999917877820325958) (lf 12013756563)) (node (lf 797232803100295312) (lf 6862999539014284247086) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134704738771141) (lf 1144037459111116896) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711436586065756268) (lf 8560145015501272629268) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 981886983751221386) (lf 1144030862041055237) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101716906541208) (lf 98964368441396) (lf 101716906541208) (lf 101716906541208)) (node (lf 8265118743802991411352) (lf 5682263784414951669772) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3211559) (lf 7010510430214329516058) (lf 3211559) (lf 3211559))) (node (node (lf 99517413499043) (lf 837768490630152220) (lf 99517413499043) (lf 99517413499043)) (node (lf 1548473) (lf 116556554731574) (lf 1548473) (lf 1548473)) (node (lf 16443580613) (lf 990896381021896716) (lf 16443580613) (lf 16443580613)) (node (lf 3424597) (lf 7674728328156437577760) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 7674674287159932289060) (lf 1335435)) (node (lf 127005338427555) (lf 954865381221548060) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953868501719538221060) (lf 139646433427510) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805189808295) (lf 7969660050658608447502) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42334217805837) (lf 8926101532) (lf 7674701319752812838968) (lf 42334217805837)) (node (lf 130304812884133) (lf 94566053494828) (lf 130304812884133) (lf 130304812884133)) (node (lf 663569) (lf 8265105231896812109908) (lf 663569) (lf 663569)) (node (lf 2056439) (lf 999883789603913748) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546404981246148614) (lf 1144013270325116980) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 7822257252446690033710) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 855771896774901792) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 8560009908611962896406) (lf 3260675) (lf 3260675))) (node (node (lf 14966595727) (lf 119854821228551) (lf 14966595727) (lf 14966595727)) (node (lf 9224227823600260169882) (lf 954862085371232308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 6493947545257412608012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424567) (lf 6789140497428692369440) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3539307) (lf 7674674288259443916838) (lf 319495)) (node (lf 7046897705) (lf 963886874261880860) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 8043744288718243676218) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 7674566188674247294990) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 139646432673797) (lf 7674728343549600366652) (lf 5435957263)) (node (lf 34637770711055) (lf 1144008871808434220) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839151123) (lf 8486484176279750525014) (lf 5839151123) (lf 5839151123)) (node (lf 16443416757) (lf 7231862348601457147924) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825475609) (lf 954865384510095418) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759956) (lf 954858786567913518) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 120958627897400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 7674692293861860409366) (lf 3293453) (lf 3293453))) (node (node (lf 999903581619536014) (lf 139646433427461) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 12685058221) (lf 9371954894725486215220) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 8560009903114404757516) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 7010555469509138186272) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1253511) (lf 3449251) (lf 1044956070969933862) (lf 1253511)) (node (lf 3959775243) (lf 119855089664028) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 1035930177198932026) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 7674638246268285353998) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850316) (lf 94567060701228) (lf 122060556189758) (lf 7674638256168252850316)) (node (lf 1450033) (lf 9371927868729675431980) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1008926171620704346) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440164409) (lf 999900282278576148) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 32437539397643) (lf 8053686277) (lf 32437539397643) (lf 32437539397643)) (node (lf 31339772813353) (lf 9371954891426951331886) (lf 31339772813353) (lf 31339772813353)) (node (lf 103971162662587912732344344) (lf 120960775381080) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244315) (lf 990910675344359446) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 94566321848348) (lf 2617548835) (lf 2617548835)) (node (lf 2089151) (lf 117653516156982) (lf 2089151) (lf 2089151)) (node (lf 15101304993) (lf 7231952416195958210572) (lf 15101304993) (lf 15101304993)) (node (lf 3293511) (lf 7674692299359418548256) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1812045835) (lf 3473791) (lf 990899681972748336) (lf 1812045835)) (node (lf 33538393350157) (lf 8486285994806401679404) (lf 33538393350157) (lf 33538393350157)) (node (lf 119860392116362) (lf 1144031961552699468) (lf 119860392116362) (lf 119860392116362)) (node (lf 202317119488048) (lf 999917874062229518) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 46731190542357) (lf 95665565057029) (lf 999917878491414608) (lf 46731190542357)) (node (lf 3959873587) (lf 8264952088618760306734) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 1144040757646032998) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675347516) (lf 999917874464882708) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15944730714125) (lf 1008923970718318599) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064422427) (lf 8043618184630142189620) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008925627771322520) (lf 6493920523659648335884) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3375405) (lf 990888685379911706) (lf 3375405) (lf 3375405))) (node (node (lf 11611218085) (lf 981883680853491740) (lf 11611218085) (lf 11611218085)) (node (lf 1515697) (lf 1035945568885194806) (lf 1515697) (lf 1515697)) (node (lf 134156258181284) (lf 7969876222341210996748) (lf 134156258181284) (lf 134156258181284)) (node (lf 3178841) (lf 7969885240535582031904) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p37503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x496e36586d31841496617e82ff16ed1e7e42f879e90a7217c42986948f2f21b43cb525790ae200a92ac7630e8321943a052539006494642b8766a49f20ac3d9524d878a30823fec6d10a2e1ff4305473990ce1ce2925c3c724930f2458c524781b601e2922c76d0e591cc602d873110091dbe42b876e8def055c03c450da2321ad431f86f68a0b141434d850ca487104c2058502a4831edc3e38814a47f1bbc1e38706a47b171c8a3d14710151fee42f87fa9077126c324883b091d47ce36691f2a477037403c51618dde05848b052398f8e1eda91bc2ed05a946de17682d89057212c41548778dde0f1c8db470590ee1eb4346c6eb0e0a1a341c15235a29a21a2919c2df05a948c617f86ef0c9e1934325911b0706056c1e1859f0d421c52917c86d103548b643487eb90f21faa8dfc5eb237d48ae3658702a45310c430552278cd6027c8a252259de6061c7f7522388ce01e288ac6f522260e7488a83090616479a910c4bb0b05487e3b4921d8e62016a889c6f50cb609bc13891128f4f215c3d3521b849a18ea41dc83b10da1fb23d5c8170f55484625d85188eff159c90847298e521dfa90cc80d0e0520f641e8648a3cb1bd43548309061647942cf52178d6a2e72391c72310d546e624d867c901b1bb443b887b0e521c8c434880d237218fc37e52158dea09ac1ea839aa42709ac32e51a78dea09ac1f186730e2a1a8c1cf51438dda20848d39142a3f747ec3fd5211898a14fa907c69d0d52141a906c6f504d60f8c33983970d461c528d3c80b0e061ca434091a6a3bb21e440551438dda47742c241758dea05d423e914324191c263758708a41b1bd413881750739482e40d85c68e0f1b3c38348218dd221dc43d87290e4621a4406920a8e4b1c94410519980b646641b8520b8b0e161431f86850ded48263678702a40f1c0438c51f786ba0b7c20245798cd247dc38145758aea01d42bc52058992132c01452038dea0f9438a51db8dea476a900c6f502e247622a1c8430cf914f62a186a10a7947fe37586cf07961c128fec211209d47ee42f887ca3f31bac36587048c1f17ac30751f78f121bf28fac247048217fa8f9d1210e0520e639488390c91204e3928812a3e3199c8f7c6eb23d61bdc8f6c86922731ca44058877227147ae23b86eb0d021a1438184ab0b0547a6436880ca3cf11f48f2c47b0051478e24d8486895712ac40651e1812e0aa28efd1c310f947763458702a3b70f5c1cf51d9899a16e42cf51d78d9a1c0a8ead1d123a721c43f4c84b0fd14746332849b08e2027c24351cf8cf64736435886d1089472e88b8842a3931bac38251c783d208a28e2c26b05b145e633691788f13467c43b47278e4e1e228e1c85f1051470612b82e30581447e88f8648a37f10c430747fd9056212c3fe51bd8b0e46ee3248811109620f28dcc6ed0b061a1437d51b785fe0e0a8dac6410c8e19f415a8492a367096c17f838aa36319848d7c6e90ded1c0e3758702a35b17fc8948604a3571b2c8d4c6eb0cc21c0c43b8729234f21a437b51238dd6448a8d1c583090e468c40551a590ee468e43c87e2a343202c8cfc87910d11e1e4258786a33b08843388224a337011c110867107e946663d4873190821cc21a2c40b08790cee19d869d0689465e0238243059208828cac13901ca040c0e691938e96219c3b25191899a16628c7c0c10391463607780ed0d55462e1818396a31311742544fff8d461aa429d451d8a3a148c3554ffd9ffa3ffc2249002a30f461c7dd823f1f91461e11d823d1fb146168c2900f08ae400a8c2c45908aa40227fec44b08aa3ff28c1c035029e01e2299c61b08c214ca30ec61d0cb946060f0820522ff1af419f517d809245f28bdc24304820a9a7fdd17b1ff6113c8044ff59fea11242238ff69feb3ff42278ff4a00345fc80084471ff545fe22684531fe945f6208843a84e7079c139517b88ae114c7fb51798dea099432e517782ae11b48ba4533808e14ca8bac047048a01e28b9c0eb021d45c611d836ca2df03ac0a7810e8a670894013843e8a5b14cc29686aaa2db1174256516b8092118403c51698de21b5c3555167853a02928b2c0eb0666043a052c03301491db6433876c87fb011c8b243f58482459a1f6c3ed07fa0fd48335167808e07841125165844a005403c47d790ca1f5a37fc72910d21bfa8b1c6e90f5a1ed4394872510d2204c2c285870d0a18fc37f516187121a4c2c4515f88d601e28aed15d0dfe21a439487ad109e0e0c3228694a2bb18f432086950706456e429885f0f6145660b8915787ae44928aac0e90229454e0368576a2a305ac0b78028a29f1334379859f08f610f28a6c8790f59452e37582ff0d9e0e2c8998704a29344dc2e1514790f22062255c72310f5129625280710955451624c8471090d450e354859ea22344442cf51418932171a892c6f504ca0eec1cd47af8dd644943d7513f8cd644ba89ec303068544ee2a485c2a2731bac23b87030d16160a89bd117103144d635b866907621be2899c87b226321b43d7512f813e0a32896c2fd070544ae24c85c2a253119c31d43eb854e0fac19e51278dd62034892c723224721ec38151218c9221ec88fc86d1075447635786670df1446e17f8388a2331bb425a8582a22f21e443b51158b3a1aa41ce51138b3a444626984d50051443e2388431091d) (ReplayFast.packedGroup 6 0x4c1e036857ea60b0f6497953038c7e46ba980c6c30a194bfe17e8388a5fb09641c352fb84ca0e5a97cc3030d554bde409888123914bd636186af25c54bce13292eca5e309bc1389204a5df022405252ed8772462a207c40f08514bae1ea92a4a5c7449c2c1863f25c5448e3c487028a1b143489152e9a22e1c0a973c01f06194b96314842b0c414b8e38192e190f64b7e39191aea5af1884312864b0ce247d496b8220a5bb131c28152db8f121be296cc6710c414b5e0f085fea5ab102c21d52d3a52a1264910d22110e54b4637c923507094b3e33786d708be11b431052cd898a140a058c26d01620b62965c24704414b268f48582a58f0ecc37c52c58d6a4a52961c41b0f8a016a960c7f1221d4afe2a58516a57b215c37192bb904a216295cc85110f54ade4098694a56b1c8c42d52b3804a10f2958c2530c754abe32b839aa55b21cc37c52ab85b20b6c1348224a553145c3fd880ea54f1e4c39652a584d60e5a951d18d021d4a86101833ca53f19a437c450da3d21c8c286529d823e4a6e3a9871ea5331aec2fe42f185e20bbc03c5297898e165a94ac667235d443e24c910ea51b096c94652938d5e4a4633391f3251f46848d7528d875a1be4945d235070d497e3f88810a453155c2e152218e4a170a8f9c4bb236711d42c151a388ee160a8cfc2f505e601e28cac6b10aae1b8a8c0c5ad22cb13342cb51618a9e1b8a8aec5fd0c021a6435e82490cba0a44102514f84a218ea8a5c7ef0ff6145a88dc257102d44462a586e29ec311d488c4da38dd647ca41dc471107521e637691a28af31ba42bc486d8dd245723fec5eb0ff9219e23a91608a1b1ba4286486582f2465242fc6f32221217601b918090af1b4491448558092453a427c3c72295212e0c38da290931bbc7b04841807a497a164c047059120fe375919e907b1bb49104837878a46ca383c6eb0e0d20d60a79164870f1bbc1c34103805a040a305c5eb0c1507c601781f083e700bc0f941ef805e07ba20ec0310839106e018841a883f00c420f40a180560282051c02b0145047e01e811e823b00f408e4123807a048a090c03d0241046e01e811a820f00b408340af807602ba10ac03f0429085e01f8216842700fc1094109805a0422210c03108410416016810490671bbc88d4433808210ca306c5eb0c191f9643687e48feb21b43fa473390f21cca412c8791049003e420800e8fa321043e8477b90821dea3b8c8410ee11cf6420873c9047210441a479190821e423eec8410fb91f6e42b88328f9f215c3e7477990ae1de23abc8570ead1f1e42b87da8f431f1c3d0479d8f8e1e723c2c7c70f091d864118760902f212c41e480990962122204c85f08111fde42f885c8f33217c3cc47d590be1fda3e2c7c50fa91f863e288088f9b1f143f047c9902e20da3e1c8170f851eee40b87ba8f27205c3c9477d902e1df23b9c8170ee51c76433871c8f7b219c3e6471b90ca1c6a3bac8650f791cd643287748d2b215434a4733909e1a52324c83f0c9110263e4840880b71cd402d472d8e66016a395c72d00b51c7e395805a801f1c7c00747218e42003a38ec71d001d1ede3db87c7110647221c1c6ef07050e2e377838a870b1bbc1c243898dde0e2237ec6e90df94476374911c8b0f1bb42c345838dda160a2c2c6ed0b0916263768588a507012494151c7808e471a8cdc24123354676023919c868b01241a251d98de647628c8c6f32321462e37a918aa2df00d48b74533848e14ca8b9c03522e5459e04391668443011c1104223808e088a112c047044908a60238228887f012421f44438092110a21ec049087910ee024843a8883012422047158de21c52113c047044d166e379859a8b331bcc2cc439f8dea0e7a2cfc6f30b3d165e37985968b3b1bcc2ce40a9806602a2053c033014d045601a8114822300d4088410f806a043a05ac0430169455601a9154825b011409640ab806602aa089c0350225045e01a8116840b00dc1024429807210a21cbc6f5072d0e6637a839887371bd41cd439d8dea0e7289ac6e922694a063749280a4ff1ba493f471b8e36003a783c0910cb936466c88e8102fe3c1a944c27104de1aac943c4cf09a200a2942d03520c20d447985283882210f2940c6ed0dde314293fc6ed0dd633b293ec0490a7949ee2388499092549e626285089de737dc77981851fdd49de22f8465082948be0bc81851b513ab678081851c2138567578e15091a3ab286ace7321b2123486a4fe99fd238ec2468fea8dff1ba437f43fd87fa0b5277bc5eb0da63bda435d22f10d53bde108860c8f5b1ba477b47298e521eb237cc6e90df11e0e4258782a4eb11dc88c512d9ec63a940bf8db08df71ba437d4f6184b644b26d7cf611b5e05fc751519f8976161277bc6f90e0b467c38247f190961fc26fdcef71bf606147f94f679b4636d40bf8f669b4705e40c28da28dff1bfc3d65273861a1aaa938c6ef04b60f141c1526f830a22e2936c7870f65456e8ad86949017202c43c88190b8520a6414885f0fdd1cbe42b872f00b5491602d924503dd49ae0a4807885930b2411152698a4214a40df526783a2494c2b147ff8ffe1d4e432875290a321b44288694a4a3072c9288756a4cb20043a5c8670e95200e401885724c71d9c0e952618f26205c3a3525f81c6047292ec3cb165149265ec92491841)) (q (ReplayFast.packedGroup 6 0x27a435086a9289a27d4446888f07b251b42c5859522260e7aa36d451282227bc38b89f10da252a44f6546ba3421622a33d1af2342468a914d46713e5451e8a39228a8cf476c25894510cc246bc43491dd28d9476ea2891db13d6519c4f484bb13e61984a3594aca96346bca57d2b50dc551ae8ed946b13d552b68d791a10b05519ea2689f50b7a519aa53c7f70c161b8c21585470a75519e4f8946713de18aca2689f528a21c5c4f989ed2947198424e94a2a8cf51344fa86d9294d476e8ed946713e152ae2db8714a3b7476ca2685bb13e952a62a792bca3b727c4a3089ed23b627a42a7944d13ea514495e89ef0dae529e1ec9410a57b17ac31592bca943209443451dba94251344fa85b702e2167c32d91daa94b21c44048678a94719e48e691aea94351344fa85b7111a223c0b891e4a8c35134a3051e58b3e11f48f2549f899a14ea931c72f24c5527633682aaa9374b848eb5453a40205c432d839ea89b5134381887b0e46514c4f95499810e0e6aa4bc1710731525643e87f70dc5524e4349117245552462d691908f1b030c17580a10e721e32a47d11728d1523620b86290bf9522e183918d06851e5e3cb885aa9131e643fb88530642136c37354878dca1fdc42344d781f2135aa42c6db0c41520e9d191c8a903103c214840b0a7551fe17d8732a8a351444f9547d8862475c43f947b8fe2123aa3cc417090551de8d1881328eb21cc37e481d903a170aa39c663094219e2a38c259070551be31482df0cf551b62c1946b88ea279aa34c6c30e05519e36489e2a8cb080ca31c2a7055a0bd405354618e2e27d21f5c66107d5517e351833ca8bb198437e545b8b5a14eaa2cc303227a0cf40a78110a8af17ec2845455840619b415354538cc2514c1f5d44f0dfa46bc1d083b50d5a1abca2a8a81164e0c0c132866d07d54eee9dd887ca8ab1abc35b8b02a8a719848d794518d5e27c2426c7851099513e1d686fca89b1b3c4f1544b8d6e0e9c37c5137a26e1c0aa24d1cb0e05511e33086b7235d4d063369340a6bf1bd49af54458d6a46ba3d0cef7042220b43d0835aa887008c00e81272751510615f8212a87f0c5c0f7543d825a50ee07a80f30d5550e61349437843e50d633882d4a867137c0718106a8630c24137839ca85f1eac3a7542d829a0442a15c6bb03f250a633685fea84f05241228376a84b0d4c3048216a84700ac062871ea843184c21e443f8c2e149c21f541f818200ac01e80e30e561d2ca0ec1850209506e072817902095066236863aa82f1af430254158f9a1d72a09c06d014d50463378714a81f18eca06c0730af9502e06e84aea8130364256540782360034109540588c21102a01c6970d42141aa00c1550af94ffe03b806f0959473e33091cea7fb113439753fb86e610129fcc13d01c6145408f53f789d213dc35553f581ee021c1c88176a7e70c1c1bb53f1860a0dda9f7c0f70d554fb6012843aa7d7038c08253e9865e043a9f3c5f923194f96293857aa7c7090411053e18baa15fa39fc05700a601640f787730e9e1cfc081800901414f5e02b8053001600349eb53df8a5204b29eec5e10afd4f6e0758110a7b3186c31d53d781424e1408253d58a6a10ea9e9c087014d1dae10b87350ed54f463b9874ea79f0d440ef8216a79b1ce43a153cb8bc2129a9e4c4f502211d7e036857c82cf039c0b3811d0eae1d7a346c6ef278e205c3d9887f0d194f1e3448691278b47249e1d13307054f0606c80a6a39f473c8d753bf83be07ca911c03924454ef6266853ea7771fdc37253b98d7e481428453b78d921b1c60153b58e6621629d9c2ff10d94ec6073811aa75f02f405d8fc0a75b032405f8e36a0fb1154227907c9d7f00b4018802f1d7d42367e2908d0b82421a9d5d2b50df54ea6943853ea74f1b2c8fc91df0c154e9635186a90a7d4e8e3fb887ca743077c0f7539f876a4e7633486fca737054408b539984ca0e6a9cbc7890df94e562a481010966138a9c9c74b0ea94e460f6913ea71f1e64190538d82020c829c5c7eb0fc54e2635786faa70f1ad494f53858e7a1d329c1c26b073d4e0623a8488a6fb48749be537f8d8647229bec8050ac14a269448396a6f7199c37e53798d864d5a9bbc6bf0d554dd60368110a6e70bec4295371874e21229b7c3bb25f54db635a86fa8f771eec390536b8d8a214a9b4c64107114cee99d8388a6cf190437c536584c20b629b1c4b50b094d8633983e30e294d7e181928923154d761c886aaa3f747ec908535b8956161a9acc6b725294a8635e92a0a6af46bc9aac78923914c761d6816126394d4e36d86aaa6a31af42fe534f8c86160a9a6c673261d4d2e33491aea693153c373533787aa4cda9a3c6af235d4b1e35b92c687d7080c1f58396a68b152c28c53438a9613829a0c2030bfd4cfe8ef8ef6a67b17ac3698852a677191c2c353398c52188a99bc26b25d94cd61d993338d6e1bea998c73310d14cbe1d691630df620cc434864723ba161a996c68f102d487e90f81c8a65701dc994c0730afd4c9e2058508a56f17ac36992b6a64b1abc94a53238bde1c6a990c65b05554c7e17f8384a63b458c1c2531b848a089a1cac3950cb94c6635d8506a62f01b4257531586060cfa989c6d90e294abe9578714a6230a7c32e530f87ba1c5295fc4b3257d4c363a5872aa617080c984c66d0c09) (q (ReplayFast.packedGroup 6 0x107aab2c6bd0c6d0cdea6b8637060e08ac0118d3501de0cdcab286ab206a56a630c8224a9af008c29695b3045641d41199035044a1b6c3038637060e03cc350823920320ccc07d8ecd20d63cc402c805500a2535c83484072b8641bc0ab857b0aea11a403885bf20da56a43de876503a256aaae1c0550a2a18cca7054d7a0ea08e480c863704060ccc766830f01c20074adb807108c61194836906f014a3744acc805500a217040c294d6ab6f009421446378456008c01295b70c6e41d411c90192b4e0ddc03a84288c6f14b483580f31e62016411580232b7641bc28a8637044a40d411690190bf641a420395c11d9a137c20f87cb0fae1d4c219820b27f157060a783768c6f03cc798906b045656ec837805500a2038431b837700da054c7de95bd03a21d8cadfc7532a7156f62df85c1095a41b2addc15706ed56de296906b01e63cc402c822b00461a5cad9837702ae053c8378ecd0a2a17e480c822d206a089430385f720d2101c26f953d886654f420f55b3845641d41199035044a467431055978c360892a6bd4d703955366287843a8a5b56dca6c8ecd0a5a5662a6cc22b004634d40a7918d06ee5594a6c90348a5b56dcad9906f0456007400d80130046009469a95bb250e565c2969035044a186c36d90750d5608e418390190852569a296d5b320de56ec28795b700b20154028822b1a6a08cc1169075203217ec83484df24a616fc2e0906d20e614b48b6806d27e5494e92981d0ab2f08ac23084372b2d56ee0798f3100aa014411580252b7207443b2874b27da01d422d837720d20c3ca1955b98b8241b422e843aab6f56cc079822b0d361a7435e837700ea053c07d93ed0d361a5c079853f0b6641c4adac58f0b4956ce0ab845f0af656c62909072ab5f055c23695adaaea15f2ad5d0730ba23ef2ad4c41d09024f4c6e855a7a9ba0812ad2c17f2b47567c6e8559b82ae11b42bd40f38456566c830814901e5568600d801308c6491aacfc0d5014d56760ce9072ab3708dc80c823f20ea34d41158023046240d411286192b2103ce0798376aaf355e472e5597a0ea08ccac740f39a6a03cc35e943a81e70c3c0748ecd01e23dec07980e10d2e0cfcacb959988023ef2acbc05500a205e4081874b0eca0722acac4812b27029c6e855918bf250eaac7c2252069563626c84df2b1710a483455898816116c2145587818a120405155858dc25602ac1c07f014556062009060a4a304cc928811caaff094c03c557d890241c42789068aaf71eac3ad557985a2419aabbc45f087555d62e79072aae703c40965571810a55be06680a6aadb09348b5556b81d204b2ab4c4c70b31559e23485e30af95596118822d20c20ccc80c53c981d64f229fec04127f9558e009801b00f10c360f2830caac3004400c8078aabf46340884335866a0c9c355542fa85e0422aaec03d243d556e234955981b6129aaabc4692aab148421d555389e210a2961c041080e4b0aaa8c46b0bb612ba089c11306520cdc355541b8272506aaa7c33122dd5536044808b0cb915de234814b0a4a15da003c02d03a61d943b3874b0e5e001c082554b857e02baa68c24129a1552615c80aeaa8f01bc03b80a5004210a2a8ec02d2a395516016813d08aa5472aa1c0cd014955062628544aa7f00cc06a8078a79711a49e5553d8f7a1f62166c6af0df10b1e16382cd0cb954ee03880a6aa73145408e53d981ca0c5c081428f80e601d49ec4285850a19041475253a4a6157aa9bc72d0f560db2a9ac13301ce494408d5533820a49942af5531846e0d3c1b653c982a24f228a9c07122a54efe11693beaa5f094c12585fea9ab031ca6a552d811e0b1c05a552b8396464c08252d588b64b528afc0dd22bd54a601884512439549e23184ff085135de04080ae9097212c6bb817d1b05549627a9512aa470c4c09d8102aa4304c4071811aaa3f202440841ef801a07baa8ed21d2a371d340825519806e00cc15647a9a43a1b843d48370aa2f030403f80a0aa2b054427a857eaa2705140748110a48b077c922551180320174053550f810a02d2a86c8170f660e22a85ca471952058461c5509829a045a3ffc11d0ffe157aa83c0eb0229536e0a294daaa0b1d0405755038ea6046aa80c01d014d53fe099811ca9fb1f443ac54fb803a043aa7cc6470b1153de25d8584912322444498078911b22344478078a9eb053c08b54f380b61f1421054f188c65022a77c87b22620e12a6ac72f29a953b695382eaa9d713d49cd54e988ee161a9b4c87110d220248a693690cf1539e235940aa6831af49a047318e62157aa72c72d0f5645c2a71c64b0ca20b62a70c44b080e137c21985610fba2012a6fd4d129bb19b42fe53df82964f7aa6dc0e9021d536630f82248a6314c429c86aaa9af1d943a58102a9ab1d9c0e854d381d2051409654d183c20812a67c0d70149533615f9034a9971a8c34e85fd08164b5aa64c30904de0e5aa63c62725961882a62c605049a17f2a61c15122e544de2ab85c58d8644dc2e254c1808a010c0e054bf82e252ee8f294baa97b1c8c94a54bb82e252e41cf51e58d524792a5cc65b04de09c442f54b789761622a5ac6db26bd52ce36d9377898a4ddaa56c8590dcd4b8e36684bb25c552a62c4946d902622048eb5229a5b61c0a8edc4bb28cd215e2f58856a227476c91489eb099a) (ReplayFast.packedGroup 6 0x41c41579563016e036c836855b20de17642bf857d09e655f427886ab20d2149c22792c320d5156e06d906d016e04c401e802d009a038422a921d0e9a041c18b9580855f3b3402a841b29fa3cc4a9d8dd120e204c401e9019005a0134070802302aa054c837906106760c5c083874d0ee20abc9d090350a5a565c83542af809a026c04f921d08aa41b42ee8b8f0ab62e4a152c2a50ca20abaa9dc01d2b3d54d600e95a4a9fb006c0788f7b02f205fc7de8dd1028e54fa20dc071066e106c798433788da41bc09e846120d6111407095bf066d106e00e80f11ef604960bf959280ab3b3400e80551e6203c47bd81251f7a53f4ad2841aa9fb051c26c85fb20d2137c837907108da17642bf441b9d9a015479894fd06be04947de814708360134070801d0036004ca8e80b700f211ac83680c52b2553f669a813d027641bc830959129c314acad7435f804654d2092c35f00aa3cc400d801329fa5384836846b024a01e2a9ac041007e41acacb9034a9c3015479880f11ef63b34064953520de052c23694e0aa6b03240bc813901c2137c2e0952aa9fb3b3402a8f3101e23dec0bc813908360134070802500e201b405b94e120de137ca8e804120d64f5483954e19d9a015479880f11ef605e409c841b009a0384a7084d92aea54742be80410a5241aaa70c0551e62535e2bd94578a4a41ca9f0c4df20de4f84838441b80aa3cc40128445083641ac2fd906908a241bc08fc52908750156012805520d617ec834811f08a2113c837941da0da504eaab90728e7301f40c280530e721d2c051841928394f9e0aa80db2ac5047e02a906b023e4ee62308865804a5554839411f80aa41ac2fd906908c23b3483784df10ca4ee483093e709be118409880e1004a504c21087cb0f7a1f143a988010ea250cc21d850f023e0d8c2b05413803a029c6e8848120e2554483653e789be04c401e802d009a038400d80b70e3e016c90e951d0ea61f843e2874d084250cc9f38fbd030a374406c906d023617041b18564a7734ee49f9c06d06ed4f9e036953f01b63744240906ca77304c4026801d002645ac05381531ba2507c7de48658bf23b3402a906b0bf641a4098803d005a013400e8013061e0c1c1019433067e1d3490e80b722d602940a98dd101823ef235fc01d0036004c01193b880ab3b3420d805520de1afc1af47d1818a41b235fc13101c2101c26f841f2b7e1f2a296c0e12b7e1d2202ac41b00aa3b3423685fb20d214b430fc1190036004c01180b700f2055c0aa9061250a3ef41a78221017655e2296c40708da04c401e802d009a008c397805b0ece1f1420f84d90a5a558c2bf85bf03b607447de452d88da0464036815720c24a141a7822120ce0b4472e848d095241b220dc44706bd01567668131007a00b4026805520de11b42fd9069080e106c839852d00b61f1420f84d920e217242ba452d8036004c05b807902aa3ef406080c91ba241b42e69408883711b401e804d01c2006c009850f023e1d6490e80b700f205542b78fbd018203246e8940920d90da6a0a843280ab01541afc5fb20d10cde098803d009a0074235906d284603cea9d8dd0809b01640798f31066e418411f9075009a1184236846720d641bc83483691d9a56ac1af805486d30cdc830823f20ea08dc80c8231206a08ac0118d3506d1013619b9061047e41d411b9019046240d411580231a6a01341b4d5a927cd013619b9061046240d41158023009a089202ac4df080e4fe4a7e841e809b0cdc8308237203208fc83a85fb20d23b34118903501e63cc402a86070c3641ac026906f2b5614541b494e0809b0cdc8308237203208fc83a841b0bf641a411890350c3641ac20386190c0e17e476680f31e6201440268d350a5a15ec2ba81550b7e3ef435f86ab01f2187a35fc33720c203cc7988051009a03dc30fcf7b02f254d41af88648a5b03cc798805900aa038428784330f9a1d7408e451d82aa54fa20dc01b0026008c00e92051d9a0cdc830823f20ea08dc80c8231206a08ac2fc85fb0a120894aba833720c208dc80c823f20ea17ec834801b0026008c00e920509b208c481a80591a6a181c30d861920d61aac20380f7083e3dec3e587c50fae1d44219941b0a1e50047de43378a3a41d411c9019004608ac20d82050cda08cc81a822104c20aac19b801d233a1aecad384272826558c06683ef26c9106e11580230a3a41d41199035044a08e480c801b0026007419b920509b2016402a80e11a6a0c3c183810b066a52cc766861f020e41ac3a4874d0fa214b483781572aea15f4038846508d241a48368407083655f4ac9452d8ea603cc798805501c254e228ec01b0026008c00e8337240a08ac0128d350a5a3b3428e906b08c2565c81a822d20324fcc35f8335087e515a9f9d5bb0bf2515a296c10b2b81147600d80130046007419b920501e63cc411580fd0a3a0c3cadd906f0a2a14b431bc6bb0a1114b6115833709b2016402a805108ce56ec837837700da054c7de95bd24a5147607e833709b203cc79880550456038408387490ea61474834852d2a7241ba296c1570bee56ec9f985fb068514760708055066e1364083874d0fa20164203841e866f03cc7988d350a5a41ac31b830f060e535c19b8ecd2aca0d0c2fd90692b5641bcad7851d20e556ae203805900aa50cc26f874d0fa2)))) (q (q (ReplayFast.packedGroup 6 0xd7c83782831d9a038443285611f7a49943b8c1050ee21d22932c4590a4e00f4016804d08c641b406485c124c52196012850f0a2a41ac22d843a8ac34ee4835845b01e63cc401e805520ea0d7c837845905063b3402680e1004a1584830815310ca558a2b0d06b08b6116407080250dc2563408292650ac14ee60798f31007a015483a835f20de11641418ecd009a038400e802527724f9c9fc87550ea61d2c08280a71ba2508c83684632b194f9e766805520ea0a0c1af906f1e6200f407993b927ce54046e8541d8f9a016a9f3c02300aa41d4798835f20de0a0c76693e70442507406280b920da3974ad082d102a6419c1a79060a83b00f422c802d009a4fb63b8871ea7cf3cc481a928506a60fb2304c6070c12563a9dcc459009a0384012807110cb02dc3a7d58d2a3903ce798803d00aa0d7c83782831d9a1d3c835851501e63ef49dc906910ca033c06d8e5d091a41b29dcc35f20de145402a907508b20a0c76684df080e107c3de88012b0a1582432c86520da118c83885dd094d219602a907506be41bc1418ecd007a1164026801d014e3744a1187718ea62102079d07520de116400e818501e61dc23a7cf31003a1d3c038845d08b641b4834959520e62194961c0c90fa23ef2432c35f20de3b3426f803d00aa41d422c8283005a0134a7947d1817e067c72e474f9e6200f402a907506be41bc22c82831d9a4fb428787710e9e3ef23b8c02d009a00740128179030a187c7bd8dd120da1dc4ac685c10e611d3e9f6850f1e6200f402a907506be41bc22c82831d9a00b402680e10036004c08e875b0eb21d743d5921d0fc202dc03c815320c21b842b0810106e1156e38f87530a3b536408e435f86be41ac22f886486bf1474836835f016e4f2a1afc35f1f7a1474836801d1d9a156c30fc1852782374228ececd06be3ef406490730ab605e47bd81ab0a39156e020804d00aa41d422682831d9a00b41af921f1f790d7e157906d06be41ac296d073033e14762468e5c86bf41cc22f81550a4217442be42af88d24f9a141cecd0276418409c95988147123483981b11cb90156766801b0146015409c813d1f7a1474837405581460abc02a90191d9a038400d8013050641bc236851d1f7a0d7c03c95ad016e033406c850f1cba41b42ad88410a5a3cc22adc7550ea61d2c3b18105039613642df857e86bf11b41af802d009a03840a581571e62418418b81030e921d343a993b920d6156c30f921d085a21022adc0e10206540c3a443378b9e15d2141cecd055e0d7c05180250506540402680e1016e0364aa2906c850713642ad40a39d9a0abc1af8dd1066e028c3a7906f027a1f4407081050d2e013401292c3283a0a0ca8e844b081310ec8354283aac641bc09e80c101723ef472e81470506102483547d1809a0384222846b0fa25472a0ec50f1ba20cdc15780e11d9a028c3a7906f027a04143a487532586558c093811d1e614b0e070813d020a1d341af804d016e54a42fb90688e9f0d7c02680e10036004c23685f720d21d3c7988131258601e4ad680b72a3a111cad8906aa58704c4026815527723ef48358447283d1d3e236835f009a038400d8013029601e405b874f2a3a111c83585292b591d3e009846d0036052c03c813902763ef483093e7019e56bc8368e5d0a5b14a4239c48d20d5028e7668d35014604c409e813b1e6241bc83094e12875028e6e88337055e3b34070801b0026009408280a3016e030406280b91f7a41b472e846b27ce01e48378147081241ac9618282881314b479842838036004c012843b033e510a051cdd1066e0abc0708ecd020a1d3439e87490ea60d7c02a9019005a013400e801b0026008c0128d331a6a547422280a30e9e5514228844b20d241ac2149205258650ec3558f3101ee3decacb807f206a02840ef8283001e11cc24187e7081212f408e474f9d9a0abc6e8833706be0384026951d088a0094837874f20d210a427890708e9f0094223844f283a41aa051c35f01c20134a8e8445020a1d3c3d5874d0e7a006c00980251a6a028c03f807d1ef6397407880f901ee3cc435594d720de10fc835844920da034c03c815720c20c5ca9881a920cd535e070804d2a3a111408280250a5a41ac961c61708790cde766802509b20cdc837855b89be41a420dc46708510cde26c82af00aa4064766907108da0cdc798814b29ad0cde098846d005a03849618fbd0182106c081831720c2055c19b441b807a11b402680250e9a48749dc906b088e562a19bc57f0b9241ca157cecd055e136420d953b1ba205fc7bd907101e23cc419b855b20de4b0e2ec81550afd156e19b8527804a563228ec46d0a39106e07f84d9005a0134070801d004a3ef40bc81851ef6374483880f10ee23cc401e83372b1a41bcaa99069278241b4227921d0ed21d64a7f850f0aea16fc0e842af9d9a00b402680e1003a106ca7e8f3102620abc7de8179030a3dec6e890710a4e41bc2ad906b0ee24b0c22a93c120d94b0e098803d005a01340708025243a1da43ac94ff0a1e56e40e84771816e4f4a2adc03d08961454a9c87590eba48743f081c70abd149e7de8131007a00b402680e1003a0094aa99069277241ac22380a700da02dc90e95750eb215f428794fe855f3b3420d94fd1e6204c402a9019005a013469a95351ef603e407b953b1ba2) (ReplayFast.packedGroup 6 0x3b609893ea809b4874009c8050ac5001e003804d20d6004c798853520e5001e012800700ee013420440a3804a047a026c0131e62001c03980771a6a01342258447089a41bc83490750bee56b4295943a809b004c79880e91d9a03c47bd801d009a05fc6e893c1014641b2026d07300263cc40748ecd005a013402080ed000e03cc81a82412032091483080f11ef64f643a68771243903ce0798e5d00264b0c79840f380263cc407980bb2b3a3ef2079c0131e6203c47bd8081008203b40748ecd005a013439787452a96419c0d9907281db004c79880e91d9a001c0398077027a41bca2b95ac8027004c00380770a1e01cc07695ad20dd03be07c93ee81db004c287800700ee009428a8408802703b40098fbd000e01bc03b85e7095d03b60098fbd000e038483680ed00ae04c409a81371d9a41848378245206a03bc1f68353024503be003824b2032091481a806f00ee0074012875b0eaa1dcc3de80ef20d2565421093bf09b20c3ca8440ef89f210a2076c03d000e01bc02680e1003a00940798ecd01da03bc092811d0ea603d207bc2950cb903ce0098fbd01e600f44208759005a013490e800700ee009422b844920ea41ac31c843c802700f402680250266004c7bd80f901ee03ac766802d024e41b4064812527d9049e0098f7b01d63b3409980e1003a187ca7f87550e96041426c81a1024e41a20d0c4d9000e01cc03b93e0824f001c03b95b680270384a7f87530ec6004c093906d026606840e642af83be084a0d0c5bf27fe001a093c03d02660384a7f87590026001c03b804d004a032492885c120de41c402a955320d10156018844f2439004e003806f003a05ecac94007809a0384012800701d23cc401e80551f7a04cc093906d066e397405d82af20de004c06c8dd100560d7c835843f29fe1d6490e8447034241a221fc50f20e617348a984f520e10d7e093906d055e41bc0129412855f0d7c02a8fbd066e397405d812720da001c0748f31026600f402680e1004a0abc83590712a4e41a4a9487590a390abe02a8fbd066e397405d800701d23cc4099803d009a0384a9c87592a520abc834435f80aa3ef419b8e5d0176049c836800701d23cc4099803d009a038422e846908c641ac83790692a7254a43ac4337824e41b406983372ae2374219bc007024e41b4009906f055e41a40748f3100aa3ef409980eb1ef600f402680e1004a03040bd8337039654a43ac811d2a72143cadc906a8027006c009815108d201e219bc2af20d200c400380e91e6201547de8133007a01343b387690e5e54a4222906f02a2558a157c12720da001c01281a1aa4e41c2093c0551f7a001c0748f3101d63dec07780ed009a00740128125024e3744ab78e5d08e606840189069000e009422d842909fe41c20d0c025000e03b4077812500aa3ef406480e91e6204cc01e804d01c21c7c90e87530ed2047428781a120d610ec22f906f0b820742141c45f00f1068600380e91e62038402a8fbd02661d4c08e850f023654e4837907302a2123472e81b520ce0d3c830837702160cda092c44508ae112483a812520d5049e0bd802b019204ccaae41259a6a113c22a9069034241ba02ac00701de03b400d80251a6a053402a906d024a558ca9f8dd1024e115c2278455089241d4834906f20d606862fb843f0d55049e0678e5d016e11cc0748f31005600f402680e1004a049c83781370ab5049e83885d92a290496092906f08be41ac02a852d20d90496222805520da001c0748f31007a03ac7bd804d0046009409b812520d6116c8348031024e143c83988650e3e1d040cf81a11cba419c6bb82b104420204aa59034824f00c40748f31026e00f402680e1023a1d64079921c824b001c0748f31026e015483680e12b7e03a47988137088a01c401e804d003a03d6a11959281e71f448394055800e05340748f3101c2006c0098023055e036cad0906f00f241a409b844508d6117483a906b0a2a101ca9c87590fba1822003c04d01c2007400d80131d9a015483a828306be41bc22c80f301e23dec9328007028e03d483680db2b4201e4834845d09be41ac02081252a3903d6766835f20de03d4012812700e25632093cecd01e6001c1af906f01ea137c83481470036004c03c845b20d612342b040f5800e03cc0788f7b1d9a0074ad280f3000e051c932805520ea0d7c837845905063b3402680e1003a006c009951d020a010401d80050e9a41ac72e873d019e01e422d90692b0e568a003d26501e603c47bd805520ea0d7c837845905063b340268fbd02f203d483685c1024e41a426f8006824f03c47bd817908b2013407081272a3a010483590730a6a4b52093c5c101e23dec0bc8459005a0134293845b20d6010493140f59d9a03cc0788f7b1f7a05e4932805520ea0d7c837845905060134070802501ea118c3a7801b00260094020803b20d63974069843b024e01e207ad26501e603d402a907506be41bc22c82831d9a0134070801b0026009483484df2a3a010401d88a320d63974284845d01a61a5c03c93d5288610ea961c1b120e518263048432a4cb03cc83987718362397405d819d1f7915860cc8e5c81e7015483a835f20de11641418ecd009a03840128f31007a03cc2b0906909be54743b8850f0a2a41cc835886588761174961906c8ac303cc798805520ea)) (q (ReplayFast.packedGroup 6 0x166ab21c1610b1159063a786aaac7f008401395fb08f6172c42f563d8d6a1ba425995ea8d231914348838290db12cc436563b892e17a2b1cc21f2a7558de0bf8dbaac6b040448f563382e20e6ab18c4172b4d58be238881690db1b54436562d82c24d8ab15d30b153958a68a691dd096a0584b01562782f2138ab12c0470092189ab11c65b05515886109877b0eb14ece36493b2ac3b1b24b0e561f88ea121ab0ec2fb291117de35e85f6ac3708448e0460d8c561b1430656198db2527ab0bc66d0c0158562388490ac27128c33e5611ac22177c2ed9006ac23440c2f390109a7f0bec69f44e5805a00c4272560f8c561b1437255eb8bd657aab06c77d0e4149ce012802724e5582e24d8560ac13003c3ac4d3f9a7e5222b03c5eb102d581636d919aa2231ac488856038b12191c1c355a38d62568a9a1c4b3268558063238388abff024423f4007800e05e40c28f7b1ba23f7604381769dcb3f740c28ee4a2231b1c888484d909a19f2afec0ef02ed57ee2d884d2abf31f0c3ad55f7893619e2afac7b12be71624af8c64310a557be7c295071db957b610195db0042518aac6c2612b22563443b82a6abd71b4442953398f0e2024160867b040e4ce2af4c6292681579e33786d70c4557962a584e2abc71bbc407881510a648e4322838aa9131ac4a4455e188ca10a2aefc64f0cb60ab2ad6c2610cda4a0cad695daabbb00dc01982a48837505c20d85fea68b1b1c9a255dba506106c9a055d98d22205a9b9c6c926e5575ea0881bc8517027c335828a891311c424455d59dd637bc0c28fe2aba719ac40b55d183163f8a206c40d08fd573e0a793daab9b099418183bd0739572e538862b14d957261089566ab8f18ac33d55c584d60e6aa5cd4b923ca0e72ae1c39f0cae196c38a86a10b3d4e0e1f19382ab83202433e55bf83da0c8aadec4b52b6556e67c28fd502f63792adbc1870312363aad9c4750b1156c6aa680a6ab5f518c04382acab5b103432e55ab81ae02aaad4c1fb005151e6a3c85fc87c30f848f355a5ab12180aad1c6c70a961b9aad0cfc51da605e47bf559d809210e401455998caa167aacbd1bb0b11565606c8336904b2094421559380e202d26a0cd411a7e1cca853d0af1dba137c8535591855655c4169558f896a1622ac6c2ab2ae24d92ac5d4c70caa1052ac3c045008606faac2d5890bfa1184abe55818c7617faabed4c50c7617f2abad55300ee119caba5579a3ea088aabac2050bfd559e362862b0c1a4aec37255658cca0a2aaaec6ed096a2142aabd1f523590a563588294aaab05c42d894baaaa71814a628204aaa309ac1f0839eaa8b11d43248817247220444335543a3ae12ec964d2c910f554fe04380a8a8bf1a5ca2f553b8ce20b54a378622aa7318a433d51e784d6462a2cdc6a9060e479c2cf44d58b32166c26a953588fa00a2269c4d308f6165aa99c3ad0756274aa98d3bb26fd54b612d950d8dde5432a95c461087554a6375825b0792205c3d9881107161a4c2c45487a90e19eaa4cc01f04c6518a044c0a901125262a8bc3cb2a1e54569d1937ea5b74b6c8e45371a89648d49b8547185fa0e8ca38550f86c61b2437252898dea4a221cac6f5072944863759120a5c3198497053e38cc24f8aa81c5db09491ce609c8738a9fb04e4a954113829e044a95ec6d1257920ee331883a90f311d443c47b78d9e1eda798c4591e6153ce0999530a8871b0c093542580ce510aa0cc2332849503e12994188f4311b4a0746d38da61e8242ec24110b94fae17f93eaa7cf19bc9f3456588b21592304c0450c114f6609d93d8a9c304dca9c5433826e50caa1fc237287d4f9623693e4a9b3036425452658dae49928b2c14b22c91afe0aa95668b9b042c35f45778b9a15daa6bc2532b75515e1239596a877178caad53a1845a4e82a10c17b2a2d507e2309420a7ab11749ea53af817e4eba9d6c0cb275921060988840a8271b2c30542c984860b2241bc6ef106d20d601a883493cb444c4f25411810a550a9fcc14d27b54fbe068952ca7db0334a87530b8dae5042941c6bd2615466e22e928290ef07848cd434588b60d123dbc3c70f6e21da9f5c259078e0e0a9f3c6d7298d44862f5912123f14b8697087068e9f0c1c3a753e3a5b61c1a9f0c1851dad4f5e09e9532a77305842c35351875a290a635c66318d54bde97b8586a5f320ac30652c38c824f12932c5bd28214946236857e8def093c37b5247849208128b2c52b0259457e22a80cb0e3d454e06c80aaa0eb1aec301506b90462012312c6db0c4941a6011812ca0c34d44102503581a202d4a968f069e6308fc0a1872e8acb050c37085649a6b035c19b473fa7ae1cfa451c0d927a5220e3258657054d1e463c8876890cb034c05a47dd84a2457a3e8c095012619723b8c4f12b111d7e8fa82248e9f0c14014474d83c24f8a39ec40b2a4d18e606984a68c3f199c23a84828c13051c92345f78dea4be22b0c4710905156e8e6867c8a5b117421e42db80e21d7a169c2db0cae0b4a293c5eb1071147613082ed29c60aaa239c8830e1110fe33983dd04d6100c16c442183f207aa204c4cd0b6e165a1f6c6970d460cfa1afc3a507090cde04380a4852b1b442a592bc83431984a2541278d5e48a2092c25b109d048e73f90ff091a43da07cc64b0e2903d62dc916481e71b1c2a786af2579) (q (ReplayFast.packedGroup 6 0x12dcb4f94ab0cde26b45898c0f0cc218ac8d791cf10e20adcb3349ad878a2d644d5c661235e25fe438886f10561fdc4bf44b78d6212dc60a85198d8646a225bc6b109b20f1c1e28b5f0cc246bc438886f105620243fb84b712fe33ca25bc5b9135a26ac36d8671096e10e413491510a31251662c89451aaa312c5ea86c90dd259c4b784d5597aa1ac46aa96cb25bd3556b4f94ab164a19bc62a86610c5646bca508ef6928b1ac462c8c5b128a31044be9295185125f6434911723ad251662d968117aa082c1e58b2518b2251435884d90b7246c4330887110de20ac40487f70a3205ac0b7897d18aa25feb07834d0c1925f636d8671096e09a4ace45198b564642134c2692c7112e63349228896f1b6c2dc84cd0a8a14ec310812924a1083e898872326ce0e0a105c5192c521ac4b738719251a35541058c1314262ff460796c30a961b1c31594ae84171bbc17f970b0416332cb838cf084170bfc36486b1075a5b0c43693b310e221bc434897f12fa331c25c84b7105620243fb914d0cc218ac306867b0cf25aec37183850416083c1b3815f0e36457ab85ca4f14c65c1e31593b4a51b1334b4f94ab0b6e19542cf815b2e0e304c5098b130cc24a32b83d70719e22d74b84c62b106e493c77b570785fe46c4434914d070a20dc1d689ecadd7056c2d596aaadcf1c64b65c5bb26154be61d6886c8a33316497c92df25f2310462c86b10a3219bc36b96cb2361146626c92f90aea31646208bd50dd2146462d52f997aa1b2462c96290d625b9c62a87192d3e46c459288710c56084497c56e78e3216dc98552df8cc231043588c550c56444496f885a8a33152c25986c923ae21f43fd87f72dce5bac28c570589365292b81c3b125b55b9e35896e6ae03096c41c56ff82b6095442756fd87ea0b52b7dc26128a95bde438886f10561fdcb798c0f2deb4c2c33786d70b6e145c5fe56f38d6218ac888860b0dc62ff421585472c3316dcb0c4d5589b215d42f58d550a96331ab14d2810d6213642d28d572de65bd425a96290d92214c3d8880f10de5bdcb7c91b118b15be60b094f8adef46c453354f9a9f20e2ab7ad6f309b2169466f8c4b14b2301c9c383ad15ae42ec1df83f7175e0d8c85056f38d625bccb3896299826284cb148bd4ade7312c17f8c06ade312d43588c590cc25bbe8d7934f90de21a442991dd269d4e1e12c83ab270e48d41c156718d620bfc62c8661235e21a48ee9670addb541c08a830b07315bae1a595a2add31bbc12c95d388e2574ab73c4b30a9635544295453842218328f2c1710b724794a2956898dd25a22b72c87b23915b8ea3f8868adc316eca5f546d8c56182a41fd46d107d5b7e3e88176ad231bb4381887d2d2221eaaecc3a904b21994aec53b58d6212cc9da564d89665932b6ec0872b3d5b6e17e8324ad335964ac495850bfa56743099698ac971ccc3f988592c954f161e4825b27895b66171867a8847108c20a56d78936436ab6ad4ab0caa1022b69c87b226251c241cc4711071456e32287328d2b12d408086b105fa05841d286950b12191c321915b071154d600787688ab3195c15544e390de1f54271436b8d6215641b586e6951b134ca9a859693b346bc37d8669151a0ecc4ec56d1a2620e22b14c3ad2c515b3e0b08a68a60747a439193032b1d5b3628b880ead97145c43756c990e64cd2945d28b0df55b1e3588bb9198e0404af256c585fa539612d83888dbf08eca72469585fa1ac4407881510261f543cc923909c60c841c486df0c8a1a52b61c3ad0df5145e363854b09661fec3fb851725ca4442b60c6b10966152c3638d4b10a547de315960f23ee19ea9c3c3ab270d5afe17e933128955af624d90c2ad771ac4ad1960f198d560610295752b0154b62f5952cad73090c17b56b789363232b5ac49b171d5ace0fc82a8ad63029c15256af82e25aaab56c6d90d555aae2dc9190ab535964ad456a986561aaab53c4cd0b6e167ab52c5b9099a1bcc29f81a52c8d5a8e0bc8ee8ad4300dc01a83428d1b11c4346569f8ce652ae36c94aaad3b0d5c08c853ead37449c7b0569984ce1972b14c6fb2c5221a2b4bc4ab24e95a5625a968aad271fdcb07569190a647a49a7568b8dd65a2ab29d65326815a3e434911726fd5a3633092daad174f1cb44c8532d0f21f48e453c78c8a4f1a162c0ad05895a160df81bb2d07023405a511b88ee446ab40cc4b18b24c0462d567f88ca15fab3ec53f0a7a133c21e567b8bd659e623b8838a4271bc43399212acef165c3508714aceb2ef49b98c12a51f4a3c93a5673a3ba59bab38d2751895570e2dd83e502e2570a901c6d90b7a480ab37d275197959b625a91e90e4656f42c493031919570624e95c0acd706dc38981b8accb599454b529ba5360472afec7d12bf9366e0c58d9aacd3127487e566790561832b32d30f14ed451e24e914724e9598e1f192a4a8ff1b24a3f56618cde18829dac6c7276a4442b04d60902394c3e36c8673261d597e404881eacbb16f438a565ba2222e921bdc37b102d4c3e2de930eacb300e401b8604ab5356a420d56578db214eaa3cc62928f1579625995e4acab12cc9a256538c524442b28c5eb2c9f11dc40b536b8bd64daab26c54b2c974444a4684e0ac931e7443a554daa9a02a2b23c59b0d5521b617f86b510d9591622c804cabb357641c4459b860a) (ReplayFast.packedGroup 6 0x188aaf2c1d90b6230bc3318a2b08e2126c8e891b90cf2121c55882df0c52025c33682a5080a4d049b3824b06ee4ade03692b6a82718aca0955e3a5c2311aad4c6b12c99560612b82e3051507360e683df0e31521635e95a8a6c7096c1d4809f05c60e0c39495649a7f4b0c96d48a9896a22a2666cd3f0d6207341e186c9199a481c1ef8c5b14d2338437782ff096a05849abd5e32bea5be2666c1cd199a0f6438c4ccd839a0f7c66653458d625c3a666d207039a0f0c35884d918b629a467c83ad10da3334b75931f247221d4b61530384b61bfa6a0c86f236134fe1eb81cc9a2b19c4a4249d9830216524d6c3632b45265e1b1891382020e9419046ff8dfe0e0a454d6890c7a4d5a28bc20706a9073eace8626839b073c60981cf0d6226b428b81cf142607345b8933510e221bc41587f72dea303c36296f2839b073c28b81cd0d624bcc1dc918b1536195c9a594ab17fa1b1cb7b4517839e305436185170a1a301a28bc6c3039e0734358851716e2284c1d98863a2461bea2cac6b12bc9145e1dc9714839f073435884d90d92073c1d083b90a2e2ef4533836305f6040419087950b2a169466f86ed096a35022cac1cd0a2e165467881cf07722ef41b186b105f60e84533810106421e74431960e8b2b07340e783b90e32145c5de83630d620bec1d08a6702020c843ce8863261616dcb7d451789b2145c2d285948a2f1c6428b930b039a1ba40e783bb07720e8435889d910e221bc41587f711522ee44cb862b2d3e596a454c7990d620d8c17d961d064217ac0808a628b2b1ac40e781cd07720eec4ec8871105621bc38c851726161ba445485948a2f145c0e681cf084613642d286e907760ee435889d910e221bc41589130b2b0e841fb8595132f2ee4a298afe92271ac40e681cf07720eec21189d910e220ac437851709b2169437488a98e3219cc0e6826b039e0ee41d083f907ee0b542ca82070c1a2ee228bc1cd039e1c6421184d90b4a1ba41dd83b907421ac433786d707ee276443785170b2a16f45d245958d920d8c69f44238b761c620e7c1cd0d6213642ca912525e6056c98181cf19be2ef437684b52dda169453381011a2a59d44079362839f4c0c38c81cd0b2a4dbc351830b0d520be434e92f3224a0994a6486f509b2073c98593610e2a192c32a951902da22a448982f508064adcac39699233e108c01449138556029c037806d03ae5bc2454c6e90d624b7c9a28661235e21bc3ea936b2d8d073e38c870f26061c642de92df09b215d40e68595224a05b4132936f061606ac8db85a50dd20be434e92f329921b2435895810c9e5464454802908224f9c0e7854b1abe592a454c6e9132e22a4489934f266956060e691790b2946de33991b6aaeb0fd41525329876a57522cac1cd0d921ac426c85952dda4c0c2d2966d0dd22764434932925be59dcb5d815b07320be49a753298e321b642ca81cd09b25324b8b85bd072e4c2c38a869d0c9655d4aa9958126525202b5dd1dd26c559de3748baf2dc62b5ab36cae5177a299c08083af1dd54c0e0e684d90b564c0c1cd83990cb65b9a981c171039916560e687190d921ac426c93370606462c1cc865102b6165435e94592e2e0804b88931506ba59dc42d966d2606337ab3bc6b109b21b94b5d86290dae5b022cac1cd06060e648c586570e3213642d5865b2cee165438685f6a6071c8c981934b15ad5c5e32b9202ae2b0c0ca4b5713849e460ab88c0eb27f220d4088840529eb01b417b545986060d0c07594589a8351fc6a094f51a295b8e1d891351a9a5b8ab87c36305f60ecc9c6570d86c656e2b85c30b02e60e62b83c045008606dab7dd5a319954e3e9c7886eade30ddc20256e78d521672b69c6e906c60eccb0e564b8a961ac4b2556cf85da5beab65c3632b915b062fe958925ad5ac61d293c6ad2f081c08c835aad035b4c9bf5673acce51a2b38d5130a7959be182859b08724542b33c87f2c731fa48e85353899a4d4a9e3c363078e1b0c3779687278e5872ac7d2832bb64d041019129004201bc12896b0ab1b09fc24353b387524faa9b3c2ed2b194b9612c87b6a5bf12d42598cbca56f04a40ea9684a51f211cafb528d8c561b248e187f70c1a0d343724d55ad2e51a24a2c4b328d24b7c43e44b78cc657da105c4710cf24b9424741cd8d62082c4a284b7039a304c4d6cc070c87198494741cd841625140e686ef05fe0f143218b5d261e332cb3381cd261e332c33984b719be12d436b8517101e468a321c20b128a073425b8643135a4c3c26c857505fe1b2437786b126ce21bc9d984b30a96214c2d28d5e935b1ac44d646438d62499433786d70cc246bc43788690a2e59ca0e7ccc7256e59ba0e6c4b7039a304c60393011829073625b86b10d920f1c67c864319c1013e0e6804f039d190e6aa84b505fe1bbc437886910a6477432196cf2b1d12de35884b70e3258e46098bfd0d8e5bdc94656398e3212dc37782ff2c72332c2dd930b2ccf33c42f59706ac7316ec98586b10dde0bfc36484d90aea4d9c43788690faa45349a283ad276612cc2a596c110a60fec3228d212c53589c41953b390de1fdc438882b198e18341a696baa6cf1bbc35896c3268b5c2c2f58a62a5bf1fec3fb95a3069e4d12946d6c314253556b618a6899e707b414644b7896e304c1e383c519f24c3c5ae44b78d62))))) (q (q (q (ReplayFast.packedGroup 6 0x58fa986d30d020d593626e83a10d921ffc5cf963f8d5e26b23ffc6b30ffd58ee3158856abeb058498f55f382b6578e2d89568ab9705ec2e355a98ee607c2ad2c17f228953bea77937e8fff0e8436483c705fe5a2cb4387f70f3e1e6426e83632a1e0c84373835701c604c422c85130ffd54163478588a84f0584ad953c782c257ca26ec4dd199a155c1e3937f110234fe392849d0b8513761d086b11a7e0f1c36482ff09ba4f1c1df969525ca2b729e3c4dd07421ac41e386c905fe5a543588d3f278e2ed29f9cbb52d022b728afc3c7263e4fac0b08adc9a7f1b244d649978d620bfc4cb49d987b606ea26ec6b107420f1c36482ff2d164f1c25989ad09ba2eac1df87b704b22b4a26ec3a107f60fa426e83bf0b5a1b2435889ad078e4dfc3db887f10f609644049131263e056ca4885d72b4913762d686c907421ac44d683c705fe5a2c9e392c309b22e549bf887f10f61fa4898931f02b652440dd849b0bb6455477884dd0ac126b617f83c71a7d268e13082d693430e94582491d8db619c431147e7ab9654c2312c06f27e50cfe12c82e30f6e0ea44f942918db610dc29d421d85220a6c32e41678e021ac410e83c7067e059c9bf862510fa1fdc9708cc3135a2ed2312c3c70d624b841e3937f10f644c443e87f719864444314934115ba4ecc52f41678fce0f1c35892e1078e4dfc43d913110fa1fdc3cf887f0fe21e1c28782ff0d921ac44d189a1176a0d8c9e383a52a1e0dac1ab960f0dce0d54314863319ca081c36d86250c4610ac3388b5504b620dc0738167023a020423c87530586457c24847e7878e1b2435884d926fe21f443d87f722621f9c52f93b315ba4d0410192830c5254c4371835d0a8e4a84a2f833b0d52544cac48540867f1c0410e83c705fe073437586c90d62247419f937f10fa1f543fb87e7131e12ccad1968b10a60d8c32289d91409263e5d596b114a90cfe0e68701043a24741e382ff0dd61b2435884d90fce4dfc43e887b0faa1fdc2d89131067e509c4c784b32d16214c32289d993b2213a4c7c98f13222b4caed82030cda58fcb7f95aea84f2954b2989de867f1fdc3ea93b304b2295445c88bd109e568c35e815b06ba166c19f80fd0b2931360dc81bb07b64fb248ec3c705fe1b2435884cd0b5a54143f3937f10fe21f443d87e90f3e1fdc6269131291e076448e85d70bb656a4a138663078e0bfc24d84712bea121c1ed95e3160956a63648a05293a0d8c36d969c923b16b426694912302134c0ad864f0cb64c7cac695192b5e58eca13891d2b5158ee45e95a983f24542ac6ca8f074a277aa82c4d90fce0f1c9bf887b226254142eb887f10121fa42d6958d2b525692af1d3c5030620daad4c5ad2b1e5794aed55a5957a237c46e86bd0cc6126c4a986790c562baaac6c27527662512a82c5ad29224604269815b0c9e11f4427883704b207640b5950507b6576c5415505ab0e521228bc2ed26ce0984202864b05aa0d7428b549d940a572ca87548f878e4ecca388a04989b2e54a138a3a928b28ec4ef8663093611c48dc958d27d51f9e1e387e6843b08743588c4d128a314c3218c66928b1b243588945096a1434623854b23ae21f43fd87f72422568c1a59690928b314461f89450fcd313610e948f293a31346aa8c50989b1b2428686b1079619845918a23235e21c443787e90fe220249468c4d0132309aa47c21d291e52766298c670d62190a180c5ef06021ccaa47c6b126fe21ec8f492e124ea3142146c6e30cf2151cb1d421d843a0a340e6434784ca5272146c34705194c5635e9314868f0f5c1a354278fee1e7c3cc86c90d6213641b182fb0202543c3738357064618a42a3811903da14fc29e86972b4944be36d853e8fcf1ac4970434782e2480432d839a851b0f5c0b885b103b2561cb8594bf0376019c096421d839a1b2435884d9051a08746338a2d0dd219848d7887110de21a43f487830faa1e643fb928d268a31845c48c310d7a1f9c62484b30b2a568cad480fd06ba0d1c336833b0e6644bc55947e7986228b42d695e52bb609a68e88ab2843b523caf1948f185e0f2c24d8a2b0cc608743f387ef108e09a433c862b18bd09a6331809916510876a478c2f145607642d883cb1652252c4a783c30d6213649468c5f2bca087442287e523a22ac43369366843b126c36d86710cc609a48dc867922a20b7c31491d90376101468a86230c9e562410e942726ce4184a0b409988e2126c8e891b90cf2121c11e8629013a026468a82eb08561e2ca828490abcb1b6c26695fb0872175c29d512f83da19141da912eabc72514623548f8d6214628add48f10d1254e26686f30db64d4cb37853a851b1b2435884d92bc6319c6188a2d0dd2198494a887110de21a43f4878310561f543cc87f7268a2e2435e8953189212cc2ca95a32b5203f41ae866d06760cfc55981ed05f20ed404f915b0519254e2d886bd12a6254437984cd2bca0f6c595945318c21b6c9a996a5060a0c1cb25c5d7151957963308a2d186257942ef85db2beb11c424d84871fd6062485b55e5945a57ec85d95db076a2acaaf1c6b126fe21fc43e87e9105620243ea87f725c230bc51595e52bc6165488881010c522e1c9a091d1156157966178663145657941f883db1652514c62f86db08e2126c8e88679090e2ac431480970cda0a94155874d0cae) (ReplayFast.packedGroup 6 0x1c5c666930f193a27ac5a08a5a966f0eb433086fe958f2cdc5638d1a9b471c5c68dc7191a36013c5308ced0d625b0c4378799132e2edc43888090fd21b2433084d903b216cc64385a91b4618a49a0915fa3a22b7a6d1c7f70d620a323cbc6b10d920d8c4cb87970dcd350624e86789a372cdc68d4d1f878a2c1a68dcd1b078a1b2402782ff14ea2d9c37786951796058425a86b108ee58b4408880f102a214c91c86452bb20e2457983a12d9d346e02786c905fe4d5c53a4ca3908e19e264ec3df24c92d06364862b28a64aec8ca4b378d621b2425a86ef05fe2cdc31e96ee966f12d44298d40958f0f7c2de930f26162b1c2f58b61078a3562563c4b50d621b2417f86ef10a6203c93a498f8d920d8c1d393ab0dcd254e17f9270928b096c1c1491d8cc646e245dc20326824a0caf6958f293218a4ac4865704c21b94a63835d28bd22de653854f19391f9e13182208f7744c48f494f88f731aeca6e47af999a32c23adc54f1945167624e867c89bb198c55e43b78b72254a1bfc5bf0e31013e02785bf240d0d7e3c881c8867f055c202404f8e02013c38c420d8cf2523424241678efa08520b2d34128de5152027c3c71152013c13a820d02ce0f1c9bf887f09ba1b2417f87af117622dc19f816502c60d7c50296cf147627cc3318475278a5a041db85ed0bde1eea1afc16302ca22dc45d84d9078e4dfc43e87f70f3e1e6436482ff06c61acca8783570dce18a431886bb0cda17fc51d81ed0cc611d4191831f27ae03b41bf8da30e9217b4991433f89ba04944f9833f2d9e281219fc2ff078e4dfc43d91310716191409289f310fa1fdc3cf86c90dde0d8c359950f26e60d543f386290976081c48e8a54809f0f1c454820d078e4dfc43f86ef067e277c12c8665109e05940b181d92c9e22dc45d83c70bda17bc027433f878e4dfc43d913127664dfc43d858123d2457a106c3c7115208340b3833f078e13741af937f10fe056c2ce88092682321431484b68b3b131c2d0859d0c9e196c23e946486bf08340b3833f05fe0f1c9bf887b22620e2c3208255024a21fc40484dd2d9e0d7a28bc1871d150d7ea2a8b3705be46e2106c167078e4dfc43d913110fe20243f48945078e4dfc43d913105fe4ecc56e820d29de0e142d081d90b620f6cab4953f2ced0cfe1e3937f10f644c4a47833f06be1acc1e3937f10fa1e7c17f86c906c60d541ab87f70f32543c37386290c66151c28b8a5f098e168435d866d0a0e17fc07e95be8a2f21f43fb86e70f320e9418f968b06424d24289875a86bf0cfc1e3937f10f644c443f88090fd2137417f8bb5041a04941c58b0504aa190432382ed0d7619b415382ab03f207fc04b8b95093619e424286292c610cfe1e3937f10f644c4a47958d27e64c7c106c5a12be5059e1e3833f02ce22a426e820d06be1ac428b435f841a0c3c13a84dd06be145e5248161024a2b1a1afc3c726fe21ec36482ff096a4d5caae968b117622dc1db86450bda17bc3dc884f02ca058c007420d878e1b2417f85170d660bfc1e3937f10f644c4364851706be29241b1887d0fee543c314820d131d0d7e0b0835e931f0f1c9bf887d0f3e0bfc3648355040e1fdc9ab95a3293a27cc48e898e8a2f2e7c9ab8a04841b160443e87f70f3e21ec1e386c905fe04940b0966d02ca058c52488bb116e0d8caae95a30bda08320b3c33f078e13741bc81670a2e22a635792e08a2f32ac28b8b9f09ba22a4563d6cf168122a652486c905fe4f14092815b030606040be81d90b623ad4a8981b92ae236f228bca49078e4dfc43e84dd0d920bfc1d293c50a2e2d0219fc3c726fe21ec26e86c905fe0de456386b102ce4d5c454955d117622dc4ef86450bda17bc0ec884f02ca058c027c71b0ec6013c68f83f107b60cfc68d4ac7878e4dfc43d9131158e1abca9993e2958f2b1c9d98a48ac5f199cb1745178f3e0f1c17f81d907b6145aa97d52f06ed5a06377825b102d51e625094790cf15826359950eaa0b07dca4c420d8d920d541ab86e7041a04dcb0447af878e1b2417f81610f5e54129abc16126ad59de7f781891bed59d60c48486ac7f12842b0512b91021c9489555cb818e487a9abc6ef0d6212d49ab55a988ca142aa82c38b0c8e4bdaa77c2ff071620dc12c8a82a2bf2b743ffc47727711376a7783a1078e0bfc36484dd2d0e1fdc3cf87992c7e1ffc8af83630d66543c190831f06ae0d5437382330a9e4d243adc75b10814d260ef95a88fff1ffc1df83a1078e0bfc36484dd2d0e1fdc3cf87992c7e4b0c9e287b72392095443f887b11021fa48988725263e056ca8282ed26920f6c2dc91d90caa0fec16a969703754d2636495cb140a29541b186b32691572e36495cb06c61acc19086e702fe153c8a28c7cab972e545d584992b4b153c2e1550593e62c1459b83630d66569419047ffa9de0e841e382ff0d921374b1f92c3239221fc43d88810fd244c4392931f157a12644ef95cb228913761d087ff2c7e13745de83a1077e4b9457244dd87421b24b1f87ff09ba457e1d083c7239221ec898931f22be59b2a77c3a125c9137626e83c705fe168426383a10b6216640ad94eea7d711d4a82515f87424fac1df915f13bd59be36d8344acdb2ed40b08a04acb713142b3853d0a7e1a5c36d964d868a142226ec4dd07425934b1f87b704b20efc563563f8d92)) (q (ReplayFast.packedGroup 6 0x59860e3818cac9731440278c0aac63013c60c5127a24e49d25f6c04f17d958b62ab81ccac5311d4aa1561d809e2fa2a2dc69b0d2e516ab09c3a9154157ce0278a18abdb0ed41d58a1ea2274cdc88955e3a47e285aaedc259106546f6976947904aa056c8de55d1875a2992adfd0711cd60ae482455bd96b647fc608558f962e0f1c593558d81ae4f4aabfc9f123fe285aaaec5bb269954ce12d964e8feb1fd440d551d85da0a92a46c3b92919543e8ff8c00a9f3152466a437b86f62042161c2e3058544ee24e944510d644eaa77c0dd095152c63309466935b1b3c4d654af87964b82a4ec6ad2361523e0ad948ea92f1984a22548fab7a4684962470584b60f241d687051a2952361eb9496a9130f6497686570e2951e61dc8398a8df4ad49625349a692167aa32c6c50cc218aca5853d78cc21834a5091aea7775b3493a512b8c564e9a630c6c3277651a262fd12b28d131761ee969e98ab21ac2e34c4388d655fa43cc66b013e21e2615c4a52205289e62f866118ba1abc8d78c5d144e310c6308c550a9e21cc39285c3094230aa630d3d70e2e3182a12c4c70b42165a9ebca2718861b34615870310f61c8c9eb9294944f317c6159425144e3182a12cc5d280f1b0c8919324a7e71aec2ff53d78d5e3172513c7170b7a0f7c62a849d094a289c556c5a72205289e62a8c2b18be16f436c84710cc6127438a864b2daa289c2d58aad108a317499288710fd21aeca3c4aad8fca1c8c2b09227266a105c5564b838d0a46ba556caad25062e0a9dac01f004605da9d1d3a323ad49161169244a7571d5c3bc9406a72301f4057538782e2578a9abc5a12ad217a40a69172873b02a4a9f827107394d4e2a792d2a693022c05453238976468a983c79305d5493e2d095e2a23345344194ead90121eca084d1930211357e93886f89ab7038ca8e4d3f88ea205a691c6ed2cf534861f296e09a2b1ad4b614d09830a5742679c05f284933361df96ce958f1b348e449978de64d4a4c7c6cb0c1d1e5e1b9879692d309f418f48bbad0a03440df48519d5a40423f9c953249e514a206c091081918f625a934f0df218f431f8853101e44623d8c6d72cc11e6e407881510a648e432283888f2f093419d479580ea3452272c661235e34fc439436583ce08a2107c20f09b20d9466685750aae16ac252966886cb1c5c1b2441b87be4c2a1b3c0c72c250d9638c820f0d62013c36483650d1e12cc52b8cd9236221c443787e90fee5b4c5d6879518fd0d96358804f0d920bfc377841b236221bc43487d50fee214c8a684e50f2e152cad1911109c20d9c1b284530f6219142df85db0bae177c6ad879b1a411ec632284e50b7e357c2f085e51aba348c3cdc0c90f36230c931479b875a58a23cbc6b10d92013c20d91b110de1fdc3cc88710fd2083c52b8c7f132e2eb43cac8bb0f03474456a441b841e013c66c854b08361e0464d85db0bae126c6ad4781809e357c2f08c9b0936357220dc6ef05fe1b24027820f19b2152c358885310a21ccc9da878110b61fcc31495a309c20d8c20b8a7519362f2c33188bb0d7a2bcc3018259013e0ea4679420f8836083c26c83df2daa1c5c2d5478596822f0a26dc7170399106e38c89690cc6263c10786b1009e1b2420d879709b61e143ca83ad2d8621c443487e90fe220248a6879a8f0b1b6c37986b109b21af468d93530f0a5b0c43787f70dc618a4b6092d70c9e012421c958923b2180c01b91508f0b0c1c2d684cd138e2724b2583b689b7263c20d879712d21ac426c804f0d921e1498384db179618aca5796c28f0b1ac43d885eb0c561b8c9a496e910c1106e4b48663041e16b44c784cd0d62013c2a3841b0db614ec024843708721e143ca83ad2d8621c443788690fd21fc44048799229a265c3cdc95301322c1a3cac9690cc6263c0278bcb074a265c3cd87950fd21fc4404914d12a602645b3478589b21bbc35e95db076e00cc03289c711c212a4b618259013e126c684962f10e1106e4b48663131e1ac426c804f158e106c26d85eb0c564c8c331804f0d920bfc3778bcb09360d8ca448ca289b71ac40278cff178a5b0cb2493448837013c26c898f041e2b1c4b486630d621bbc35e93070f6217ac315934904b2136c0ad91d90c9e11bc23d864908361e149c853498cc62bcc991d7052d851ec667f8aed23aa5b0a26dc2ff0dde096404f83890f621ed499e876109b6063a983c3bf2b1d2b1e1d083a9074a0eb4579958f179525a6107898f0d62013c36482ff193625a44b283ad2d8621bc43487990fee45344cb8953172e2ce445d8ac7157e32549469386a37301c49835195aa7e02a423e91d8903b1fdc40e4da395da4d045e24d1b8de61af418293529a2b01b4254498f809e083c35886c905fe23144608a3d14ea199c94a887110de1fa43cc87f71a2a0f1494689f514de2b1c5038363074e263c19084df2c152b1e35e8ac69a2b013c36482ff147a1ac494a8869229a21bc3fb86ef270e278445d8a0706c60e9c348961c917719b435884d9077e22ea59bc09f1bed2b1e2dc86f3076e4d4c2a3859b060e0c14371816f2b3a18a468a497f9036170a107cda3199a46e45638d1b0d624c3c64e820f078a2d545a8897f2d85083e35886c905fe083c12d8b41166e3392107c6b116aa2d441d6862b041e216c8ca5271a46a254a8dccac71a36) (q (ReplayFast.packedGroup 6 0x53ec0525727a33a4d941105725a7361af4aaf572389d613ec3555721ac8e290a9dfd5f314e10da61b4884083bf077c02980510efa1dcc3e48217277e0d8c31a5621ac42046ab8fc44924395c76226921cab0705ecac1571b8016084a3c8c79105d55c66507804f14415c561299182ae23227445a804f11315c3e2f395589ab704c46ad570b8efa1d1a9fcc4ff27f14f362e585a681434f34050570388d612b2b80c55f2c5a158ab7fc07f01860282006c7650eda1d2c09d8237062e040c00681f2adf712640e556f9807e08cc395435f818e0d7c17556f78086011c16e51cd8cf6473437d56f5ad3a247a37fc2590dfd5bce0bc938eade3091c11256ef9dca2f2c5c483ad140d3b9677283b3074a319a772ca75074e28b265dcee51975347e68f8b88add72fac6398c99041e30c2b73d6e515e627841d68ab2adcb5b9463383b514595b961d583a914e95b8e1238222adc30bf41d3831eada70ecca2156cf88d212b2b60d6c102c958d6b1a88c0ad4329cc5e4810119714d7e35e96a126bd5b36537862b14e55b1e0608139030a0722b60c1cd19655af62d9853cac9319848f7498fa456477c4c75647839a0592b20c5b303b25a12b0fc8b9075e246aa56d2e929594e3e9c786f8aba3443c4148856a5eb12ec97a55c38cce1abc31594a5252956f63579464aacb1b64266956492ff12644bf91b3a3d21c8c8d98685252951f6238947cab3319bc36b962489ab134c8a884d4aadb0ecc37d432587664cd4b248324aad300dcab640a388be028c9ef548d86065232a4cc66d03f25262ab2c045009215129abc4c72aca16842b39357263155962d09568a8f30bb415453578ace536c8b993570a7a01b48c452fd82e2570c35186a92b3148de19494b2a4630d4410b428380920a0a901c0cf227f18942024de7860651e267bc5bf0932129487f4cf5ad4e1954a554cef87524bf266ec6ed28ee1a3cb274cc98cd25c0a645c669076a1be262bc3b1245130461fc920c96b71c5c0b24ae3830a379a3ddc4bb0f765b92532c86923ba56ca426c66305c62134145416599ea5594571866914ca059462b83ad0dfa30445ad816518ae29941d692369823059462b920319ba33dc60883e70b764c2c677930f1992557434b956515c619a412c8a65075a322c37e887110d21e0c415914d227e48c40f685ff0c52215a8dfc6d1237d559667b8a6502ca315c1d686610dfa21c4415956516b60f9c9018cdd0972081caae86d719de4c3c66486c1237d5596532816518ae0eb433086fd246f21a48a69236aaa71af4379847d2c8154ae35e86f3099a16dc36c9646a8eb11f4a4252ff82c24bfaa18c2e31239480e0b28c5714ca058490153c390d21bf2901d203102653a2956c6672c3d49b6b3d88688f5b1eb49368687278549b68e486810f5933de67b8c110cc2059462b83c70d9e472443d872314ca0594a278c56a407059462b8cf52ba2480a91bc9531821480e67a866128e934861d5866904b21ed443981610df21a1c1c44bbb8c4e188c208952a966f109435d82052aa641d4327863b08c210524d4c3c512a6084493682c08b0319849b844b984c248da0b2c581166e059418183d7073105964d483d71776160459b921516b630446778211286208a425c816515c63484822511b8d7a1d341108245067934861d78a649353160459b921502ca26a44d383d707320c0ca18839907361a74351830b0ca2195c1389553298e102c014426f861209bc1cf4b3787722eec67a816515c644d44349117166e0f641ea95bd19ed2cde1dc8bbb19ea0594571913510e21e0c53283a10b0212e46908b5b07f20fec12b82e32aca2cdc7be4d2187722eec67a816515c644d438c858104d60e7c17c8c1107722eec67a86b71a412cde0bd8fbe8b0316040b88cdc8b03322c88d8cf707b2160425c816515c62994a9f85a7166d46f6212850aa23712e488d887b23d25b0288dc707182112e625c8bbb266e2d6c0b28ae307864bb432b830319ea19a4a468a6519ba30441da83cb19ee480c66483030dd211dc99191bd10261a0c95644b999ea1adcb5e82f9182212e467b8d2102ca44d45714d219352269c6908cdd02ca2b8c67a86690dd221c4437886922364cf48ee8cef193a4c8c66444b998221b3c67a86b702ca2b8c1d884b8ad8711ec20a56bd99ea1adc0b28ae3076219a41e189a9134e5af466e8d2123ca33dc66486cd24515af66088cf502ca2b8c89a886923ba21c433486e92d7a446c67b83cb16b65544b60c15b29d1446e25d8cc90d1e4c3c88d8b5aad7b0bec67a816515c644d443786b70dd24cf467796bd0d9e1b5467b8c9d19915af6374816515c644d435b82fb269d5aee35c810106494b1e33392c6a46f19cc91b48638d6e218a0b2c3bb191633d4532816517760ecc8ac85a7094a5af20b2cc8b0cc64bcc1de8265266e0f645ad8c1119ee47fc43f880902c95a66b4c86f8ad6306ec04681bead3b1af401b8035068152d635e83032d4252d2b4cd235071145ee8bd82268ed7077c3b593a0a48b00fc9225599ab321c52b4bc6930b095a56422872326495a462da934ca2c31b1c8b054bda97a2112b45c6ef2e015a262d9869b0d2e15bc094853ea57f1b1c95f5687841e3012772cc67041e30826f4cee51bd15a06b188a26acf7445c8ff566d87964b6a8fec3cb23f959a661b804f17e1) (ReplayFast.packedGroup 6 0x24ae01980371b8200d475c863d07f649bc7ce48a18c7a225c16f88a0924b18a4a8b893091df18f444b801700ca00d401b803900d223bc17b83f907fe0cec48d89bb0d861acc33686012a3218a4132894b07922354188953091df18f444b88ef11430b8c46e95dd0776252c45089ba91df18f444b892511de210a492c63d123a258a490c03700725964301865f2a7123c635e913c91df59ec49848e59262252c02789ba91ab0bf49e248a18d860e8444b863d278a0bf41df891a913f164c0bb4897802e240c31ec89f112e228446a83c307962494491863d11964564892948f125518f696288710f0622c448383b10c79235647288d5124624b4b4792c491ab227c46a92e091cb227c46a92e11249235635786b512e5228644f801711de1ad445092e111c9228644b88b1002e238c476889f11de4b1443787f70d6a005401b803900d2240411088e506c64a34b0495a311fa18a447886db0c46192c3004897913e005c44b88ed11de23ac9628869222e235244bc89f112e24fc49086b5295d225e33083c911e60eb444f88a10d6a4b8444b490b8d6a4b82479c3c91215235691f88e4913f481c35d913b236e2354330889f12b2255c8a186cd243205841d9893d1162242246ac8d5293a235489d88f32c5246c4357899c92870ed437e48f3a36e4a54357898691ab21a488b88711012198401b803920ea1aecb2c8629236e44ec336867b11e60b8c8eb88d491e7005c478962911e5242e12d87ac91a70eac3d648c98d5e1adc48c463d802e239412b8069002a088401a8033112e18f404f828b056e35f2458c035006e1af41dc913c8c7b225c0808906887f00f46ad4017887e22c48ad8016887f18f421f8669268e22c221fc8b1087e005c46488d312f224fc0278924919318f4458890b266e25e44648887266a21bc3cc93451195242e01980371286242c4664943802e22c40198037009e242c46548d78cda0aa2458c63d087e005c4b986b51162236cb9989790742251c37d8869222e48fc49648b18c7a19a449688d7076a22c246bc0170d9e18f421f89730d6a48a231ec9bb002e18f443e94688c7b26ec46b891b0c7a0bec498463d887e25d44dd88d712361fdc31e88b907421e643589329271918f621f8975137618f44a588d7123600dc01c92eb0d3a24c4b0489398c52180a31ec3790c7910fe35d843e921f0b648ce82d2887f429c21f88d712361acc21f90a711ae005c7b0932918c1235e4e08016887f24e489d88d7214e3b7c357936d087e44d49c4890f07564cdc4a1443f9ec224e489d8017214e1b0c01a803910de1fdc37186e50a8e0d7428486a92d3a10fa9b6d1f1002d46de01a8039098a159c28448d79dbe24e400b803700721aec302866d11ba44ec8f888d6a27700d401c84c70b42142a2cbc4c70b4216c42cb50a79dbe24e400b90a70b4226748f889baa14f3b7c49c8017006a00e4b9889870d76142c263962913393b7e4b08939002e00dc01c907512c618a433086af1dbe16848f789589dbf1b0c01a80390a0a5cc42a3895727461b8a62ec36305f60c7a4e0c931009e4cdc4a54939a40e005e00b8c5d12ca3b7c00b8c5d1382271c3578f61252a21bc3fb90a70d9224e2853c91f0d7a00d401c86e30dca151c1ae85090d525bd276fc01718ba27044e386af1ec24a5443787f71dbd3d8601b80390c5241d276fc01718ba2704b04893898bb1c5c0338035007201ac62e8edf098a15f42d385049dbf1aec0338035007201ac284930f0af93a5e35784e49b07153c2724c5d806a00e4263863700ce01ac62e857c98231a5c28449a7897651da4bcc3bb2e6525c6354850a92db1a5c350850a8c871ad432149518cc244ea1feceb32c6e3db200bc01707fa25424b5cd831d5205ec74b4621827e3b6a26dc6d927790ff600b83fd09b61c5c4d389bb0cc24c3c89d898689b7005c1fe84db002e0ff4310863d9262083c4a546218aae1ac427243fd92e624fc4ba83fd10de21a48a6893f12ea18841ee8033006e249431e88d31217098433694788c7b0bfc33086af04b20e0c946930f12e225ac98585bb23b625b2310c033006e0e841d5951d11a50ff6330944f1141005e4bc83fd00d2019c99b837707c609ac01a803900d6005c1cd839f07420be4351871707f615fcaae85a50c4225d499490a68c4301a4033837700661884492897312165c3445046218d6a00d401c806900ce0ddc03587170afe429c374936d10d2477421f863d1ec2248c3648960887f24ac487836313390ff633983e304d6019c032806900d64c2c60883fc802f01a4033933706ee19cc1f1826b006a005400b803900d606ac21f82dd05b2089416f86d7236e1c5c1fc857f271e16942de843b0c4218a476f90a726521ad48e7538f802a01a433981ab05ba089436b955ca65324c448d836313753b7e01a803312ea234c99488a092f324e44e08979266e247c1b182fb00d2019c1bb83d50d6209ac01a88c12c6a3b7c9c78035006636041cd8ed7032e5cda9c7c3a107764e3c4e3573783123a9a9c7c8e10cd24e3a4a8c93912f2270410789508dff19a437f40a180fa02e40509390a8df51bc8885735a43a1f02a32d62d28c95cce17695dcae6300d401c85670a095cbe02380430cb6195416e56b981a25ae2b96c0d323111e463c881d0ae57023c32e572985720baaa7dc06f00e6)))) (q (q (ReplayFast.packedGroup 6 0x12228cfc3ad115545de09a834f1c9655ec8b84d0f8576343a8bac227045201dc013843ca2971b4421884770976452c2474011802254aa8b5c0112aa50a0e0088282a2a30044a5d44d5802213520e7c011039d0ede00883b6a27b0044a5f513b802252e288fc01122a12a360088a8ca22b00448f250e980225a92853c0112b3941fe00895548b3700442cd4609802218223a7c0110e9d1bde00886f68fbb00443ee505780224bc2814c0112751406600892889f9f004494342f180220bc27dfc011233d3d8600891149eab0044902485f8022217a76fc01122e93b3e00891769d7300448b54029802200a203cc01100f139c66ec9087090241fa4abd58f07960f245eb447f812a11fa42cd60912ae2162730c6f12d59396616d93ca9cab0044234923a9c9704d408d4e4783fe551a702c0d124050d9e3318366800f061c0034931808224c2701c0bd2e51374e0a897249b830c0c9af47bb8d9a1eea6cfc5ad26ad356e01792449a730734b344d378dda54ca45cc49b117134c635b96e0977719545dd4d2d8d624d0a3b5c22d0ed5244e35793d68d731ae448941038262040a486c0e5121934ae16596b8855f08b415744db8b6e136a687c0bb1aed310e1f292fc89730f7425c49c78b424e1a4e0c0b927210cf635e833c86871af41a149bb8b6e55924d4c6ef2bb126761309590930f16b4af249798dda4d3a4bac0272b1525ce3599516916f58b445b49658dd258ba4b1c6eb2ba5258635e945892270bf4489495b8d724e3234ac6ed0d292566376964e92af1acca3f49558d664dca4a5c6bd2915251e331960a927f08eca6a410381c6040a49ec2991a6924c6064971e91931204464492d876a0ec45034923875a4a2a490d26d2529247e35c9394923708bc95397289233050409f86e68247145409149179eaa12347ad4911a3e6497c887490d8302548a1a0c6bd068124260bc93d8920b2414703844b1c05241622484551c09240e13f81832dfd24060088c4291fb0544b91972491ef00fcb068214823f1194205811e801b04ec0c2800d231d23be2038447083d23b62278031019204fc39548eb805602e438f48e18dea0c0ca5948dd80e201bc31d48db8d8e10c431588298c1620a424748d18d5e1ad465448cd8d5e1adc90b48cb88d2502a464c0c12b05231e227845721d12306016802b1af1082e40487f10936082a45cc471091d0dbe1b788b1aaf60482443c2bb0572413a394ce611cb20adc73842e9894247cc8ee88192b490a1e176936505a621dc44142858cca095c17182868137026c17482848c7b00840128176851704dc08e40698f6a48e440988750b1218fc37e406784d60b5201cc3ef26dd00de7e88e39091a3f3a019c011008a49aa00bc34f2a4100563258657055900460198067128e00cc00b806711d600e40089283119a00dc17186bd0c0618a400a86af239d019e0088039250601a400a80671196234446d8223075a221a111c95300d748d488e406780ce00541d5806900d6211400886bd05c62482035c01522621c8c4a986f90d5e24b2034c0110d7a005c01b8039282e180c941865f11da231c00b86290c7a2414034887110121c5c6a088f680d300541d58017223a2402033c011006e00e432f9416806722c40084015802222c40338963002e240c4a5825b126200cc4a987b30f06005446e8069051622e2034c067002a01a446e4015802a0042034c01705c6240a019c94b00ce00cc01b83a1054a23741d488b880cf004403380392505019e16f8963002e240c00888dd1162252c49888b900cb095c1d4828b0e52254a01ace4705723ee200ac3bf2bb90046008896100ca01ac4608717095a004400b8067006e00e40348035002a18a4476895b093a41d4300857f12aa19b4b1682f711a20b8c8424035802219844b1401591821c5c00888c912b6350442387f72c12248a008c8c1006a005c008849b1206199c464801500d24d6443888090cf218a44774035802e004424d88fd002e240cae18900802300d424d82e30cd6095c032801700d2004417b847100d612a469c8d37223e211433e40358022088c46e401180ca01ac25488c10022005c05a80370936088c01a8d2b1a5a392c47083df2051238633182bb057a247441c8842806b00440328017016a232401a8033006e238470e8909054a3b9c1ff83111db124261f483f91de20aec76848e191920c7418b88e1212e00cc6f083fb117206147e848e1806600dc1fb83ff0549088e33188c90dd21adc8d7849b0cc611c4032806b095223040088017016a0054034887110d21fc4404867d0cf218a447084911a1e10ac41c87b10566088c72a48e18936198c00b801500d20ad415c8839044234c2460c8c110e22024484863d002e241401b80390c5218044b2866d123a0b8c47049098c7a271c330867909362592460c63d138e232435b956d1181241e1e2937091c70c5c7ce48c98c7a247c38b89111232005c4718065002a01a403584ad093a23244868c9d0446245c31d862b20ae084448348c98c7a247c38b89111236232448c854f25a62422495d2b52c1124960c281791b3d23be11095e691cb096c4d448a18dda551244bcecf1ba606147df463d8c7a225c45888e4912f18f448d88a111de005c032803700d2225c46e82f71256587c80c48978c7a26ec3598897006e00e433689250c01) (q (ReplayFast.packedGroup 6 0x1b146a088472386529a9ddc3c528a227b44f889ef0cc218ac9468dff908e35022c1c06b12721c5c51f83c50b0528fe50b8a0f14261abc2a792d31415160ea2889ed13e2360c4f4429580d6160c1e186a30d521a7414a85bd24ca1c5432589e71ffe1514236814b0e2e15fa4f3c461068a55f214ac3c30e2e0a544f38a4702ca294c4a88a7093cf1c5c1078a43147e153c74b8a48852b285c5078a0d13ce0a5450a49e78cde4c2c2dd93bb1421160e2c185fb00d61c5c1e18583049a1aa4197869d0a161424236863b261622362dd85a68b0701ac44687170786279c2c18a0f142e37fc5094583878601ac44686a313ce1c5c1e2858313da0594527955d14b2299c25d86af2961279e351869d0b7a1c5432586048b071a8c38b85832aba16ec4f889e92616153c3d08cf713cd160e314858314a6295435794a28b07160c52e854f14be1abca5cd2d31465160e31484bb1bfe11dc53886610b0537fe314854f0d3a181432f8dfe8b073504a8f858293d7476c4f554ad9426283c5088a151aa712748a5488d80d61c5c1e18467111a18a46a994ad142e284c50586631a8221143919325143152b61e289f113da51444f386631a82211c3fb928d22c227bc64e89e89aa7119c33984250e9e02cc13682d907f20bc41ff810d067522361e180610086011c02e805f113256641e2888d229e0b4a69fc9eb13da279c4f4891113dd24e650c83c513e512be21286028703118c257437d825a06da035c719295a0f1c0358a3c86570cd4202406ba95a0f1c1e289f5078607641958a73041e292c53a86610606126c238806b02b60df41c0924f223a4dd443888691a7e47746a685db1aa501ae53a83030d521a8c17c86a71272101419a806b13c20a1cab882a480d70964b72806b071124e616f82ed123a278442282592dca5b42195d4ad078e0efc4f0866514ea0cac1d0869d0dfa21c43f48809147a199424d89470cf2105c49c5367877e4d9a2bcc667075609642bc86fd0d12258c43854ad9432286c50b85198d5e1462a4ec1772d8600a2994c89d075622f2954c4bb25524c8a480d32928d1054e0a980db1201523e130947ea91718ac945547f8cda1972469c25911a551e688b923ea8d71af4b54545984b20eac3db533fa67e47faa05c4c50ad214229ebc6e100994f2e34e86a90a054ef609e814102863a9a276c4ed0b494ee6046809305b13da637496be9d3301cca7a4879893621e26d2c6d514351eee0b087ba950b3a647b481851b4929e65428a78a75707a411253a9941628f41e38a1c9f6738fc7d982b91f814e8e17e82ff16f14e3617e938c94f329e4559539585c623929c8c17f02f63aaa0acc1d502b14e3e0688078a5cf03bc973538d85f62f529c5c047048e01e29b9c80928e524fe09f893e96ff0bf45bf52e7a5ce05da936c18b03123ad2140cef5217a37e40c58ef5217a40ac140937280cb0b8c0324ae395c636dc7ed818b1d552b8e571818724d94e1e24d8a349ddb0f2c4f24df19be23bb40c28fe4a6eb298451183c714214a7601e80e3069e4a729b9c31d13954db6038807705ed4dae24d849d185119ae1d4866aa69f194432596f694f329e41e58a92950b4d3c542535f95ea29dc1d18b08a6b3058441f43558d9e0d524ecd5612ac605da450c1b913b202d2335c2590cd622825bfcb7f05f62f4a9abcbdb05f62e22542caa3078a2a129a7c3c9078e29da192d13123d205849dc85850c8e0c929a1c63f0d0a160a994c8810e4a450298bc6b7074e26b2771c3a511a92b8e5718ee2a5fb1acc1b194aca5e3133473047fda57a18ac34287fc870f096c1e48386a2d711ec8b5486b8b8e21ac37e52b5868a595a953d47b10214a2e36391c30fee4dac30585110dc50c2e185816907314a266f081891fa14a1e014827102da0e6a937ceed062e409a936ceab03123612935c3630d921b9a92fc6ed2b2d213612b884ca48b01d498b523b849a094c1a04507ab52141a68fc56702c91086131842095ef347c1e383cb15ed1f9e13087e6a46b093c12582a4a4330cf41828220907717ac218883aa42f126c46d4dff893a37fa6e0c3b91b81481e4088815247226a2005c22f27561d14057800900165882902c34f0241480e124833ca3cb117431c438b85fe05841c54cef82c233ba140cdf9050240aa8efc6930709473e0b08922a33f11d4a3592949aa71a3c6a9919f1a9146de2d38d5ca33f0df42c4507f8c320fd26ffc5c32cbe19e26efc1d703aa01e269fc6ed1a7d26d6212810b005126ce0878023040926be05480ab003a4dd24d2c02b006238046ef86e11bfd1eb635b87ac933358fc9c5910e92bf118ca6c495d88c612a248ac87f0fe222e2242c02b006211c4331849b090923ee42b91df23ad236606b82f689130c8c38b8489137d22ae1eb907e891326e4365895f0cce122497487e28f5b00bc01683a72db50c8e19189b2864b1a4c1c443238646236433488ab076a0c9437c88710fd212244ae43258d5e26ba101c66d04ca0ef4ae682032b5d0c8e4558323144e1eb4017802d199a245435b82fd06490c8e3d682ed005e00b41dd933707aa4a9490a8915050e0be40c986b7080a0d74191879910de4cd445547ad8056257433387ad134a45143f48871264a26ba3d6c7ad0e2e26d23d6c95d0cce23ec8f8899922b2289c12d83c9233e1eb2244c02b0062) (ReplayFast.packedGroup 6 0x37526b2c03f007a3c2a21fc0c71ac910ee6b280cb018636e2062c0c5230e420c21d86771b723f4478c80c3285e18c421f4d619ac23acc71f90091fa208fc85a4d7b805a00bc0158d7a88773ea47ec8fc91d6e0c5c21d41a1a6d65ad435986e310c2216c40487232b8e0684678558b85da22eaac1c677200d435e86b9076a6274c2c35d90750c0a1e84325931281db1d943a58767005a03b49fe8f50a1af438433b90d69fe73fcc33b8fea818b461c8418fc1018a36c2abdc1572063092c1bb48c78892231a810d0312041427e81f909f1e8e0d44826503fa07e3cdc1a68f28a07f0d3c1a9903ea0830d3c1a990409f5b0d3c1a98fac92e31a744b8556da6da3a642be5519819a0214a8c50fb8f725342712c03d1c493b8677090b49e4f00f479349318cee24c487d4e5f818e397aa99d30b299f19cc9555083a99e3aba811c34d1e1538a68118e5e8e9303b43a4874b0ea61d940e480c9017638a2840c6d926164202742c1391d0942061a285449f3f08d411d8f9ea047032ca994e01847a08d411d94df204537f670086771bf9407684090829ccb537c80e40c5892e031473254df8456537c8195081889e115c840501d846e08fc80e54cf9d4a19dc75b4ee1892e533c33b8e649d973b2c33b8ee0aacb3eec33b8fd8a85f461c7578fa3062e50baab1c7a70f7d55866b095611c3942d67fd843f1e313c9e020803f1e4d389601f803b1c4940868108239216940c611b823f2061388e01e8e22a9eb011c12180789d873b0c77082391d753b0e11b823f1d8538fe24b8d611e3a404c71f8fd4a11f170484754b183f60d0a9c0d3810a81388e01d8e228f5308fc3d44621a77a1882098c13b027204c478754a7a962529a9c7c44f083d422e021938ea107422c229907a83fb07f41b9833a9c7f115c11f843e9baf0924127833a9adb104c3d84d659aca03040648dd69acb36c40628fc08173359471b80b91b6135866b68e3f018a02fc6b04e3f9b7202e471f4d6d8182032405d8d6c9cdf422ca7a90829ccb3f047e48f0d08ae10fa714ce651c52005c73755619b1201f49df4e85827e04cc742555587ce06fa9d7c043019a01e272fd3af275a397aaa9ce610e31042609c81090391359606080bb1ac9551e236857ca39b198435791ccaa8b126c55d5539ab3254e253fc6a32c4a10943a74a7b95062a0453f8b332b8629ea0f1c043011e078c7aa542f827650bc1b854f39db253cc7444b33893a126c599553983f63d52a99c0bd1c7d54c631d959900f143e622490f888b7012422d8078aa57109c03c5523803a04b2a8fd3ab07ea0d0aa8ec6db07e9442609c81c8a20b44142e09108887736fc061843a8e7f02f40618d6088773ea478f8dbf046a09f439f843e88274b5421d84130a1554669a680b4aa2f04e408496c6a9eb0104b8e54f39d3645dc77847a988b21ea2a6ac2b70576385a8bbc0e722ed533e75b843f1e3d4e4e2be857f0a1e1364420939301d952fe1e383c9162152ee27c9512a9731af419786aaa0870a64a67503b807e00ec71a501ba036418c11a9020a03708dc11d901aa06740ec819823d045e410a819d03b206608cc832503b846208fc11d903aa96308cc11f8faca94f3ee41188fd8a32f07848cb53bf8392495405753bba77e28aa96cc28308da4b629c0c1a70a754d6e121822083df08dc1a794f30f461e943a9876d03de046a9a5c131069e005cabd836ca35319d432e484b92d606244254f678db6150277bd35b28d135e604f938093cb0f5ca6449ab8302060c6bc496b9ece25aa005c2b90015202e2a7880b264520f61818a2b0606282441e8a2d0d9e01ac9aa8303143a0c0c9928a28907b0f7c181883d0e2e289241ec83d13ca0c0c504806b060a26ac3378a2704520844387905093570c0c4d58a23107a279418286a30e2a46a44e78ef7264616f45104ef793ca2824408882b268218a477b8a2727ce28a421586af245946a65118d838cd2095c37484771b06205c408887123461a149a54d838d1e1a0ca33483d860626ac51186a3261e5a445108a2508ee20f440888130fd221cc6c189cf26961abc5144d8386064a0c20b8a1d0cce58fa4d5c3030d4626ac339969f0e2a28842d78a25145228fe3578d829357279418191a9141101ae18183c300d628244d589e5079628b45158a3f144646a62dd930b145245865138a8d8422244a51fc717144a198451486af23b648b42728a210856151c2de8ffe93570c0c0358a2913561abc51549ab80d60c0c51489ab144228fc5128717145a28ac44e8305060e1aa48b08a1f151a4bd49ba4a8d8b621684546516180d60c0c4d58a210e2e28b45158a1d12fb25f49624a3f80d60c0c515806b060626ac5108d83145126ae181806b141228a4364930f145a28ac2c1c6af23510dee4d58a26852b04a40ac406b8d4601ac38b85832aba4c3c14a8a7114ce297c52a82e914750a56351806b0b064c3caae82950dde29745298661097611dc8ed947723461a0c1bd42958d4601ac14a87170b064c3c49c955d147e293c52c9293146928fe35186af0cc228fc96c842b245a4584526522d893a11dc247922d23614586357854f23b652e251fc6610d5e28fc3158a5b23b6294251fcd41108e1fdc946916114a124e651f8a188b0701ac351871707861aa449c85830b7a49949dd8a171426285435786610c56))) (q (ReplayFast.packedGroup 6 0x3c0aaefc3fb01220f0438787130de2577c4b8839f0ca21aec23f55df88ca15f40a5966a88ff25c428584c9098e11fc137839f2e0e09c47aa447f872611fc32e5597ab2e3f9aadbd0052186062470453e783123762917cf992186060c7045187a2ee41c281bc2bf206d45f62c785a6a2d306047b650658e9e45fa812c7170ae9405ea6981ba9e4f0fd49d5833c9e2f5324014400b86a2002a74ac3e90e29024638b80909d1f05449ed4e018ce61c44b424dfd808200f478b4de180e201b42bd4dd5a0663c9c3974db9806200ac6ea4091812215d26cdced9030a37826c8c07d204916366fe8e01202e08e483241e5a45e3a740bd8d8a812302442eb82db03ca4f4c0f280910bae0b6c053808b09ce16342cf85a68b1b079404885d705b6029c04582670de21c3ca3f433f8cc2269a0f2cd91083602446c8858d067e4b3c27384f322d219bc27886f105da079410e930883cb577c8be81e527cd26ae757896b831636e219fc7130b1a02442eb833f1b21212e425896b1356366c747458d8122175c6c8866f09e213cc37883e9261619b430293110b1a169a732c9251d2536866d081851d291f9e8c387e71cc937ceadb8df3030a3bbaaeec18703123622ae9c3a507662f62a06c0772819569e2eb888c9b1f05e40bd8d8e9ff7192c32b946b0551376e0c28dda9b2302442eb95a700ea57723f3c1310876361c8c390831ff6364401e87e6ab4f024427884f32b4155e6abc88fcab4319b4abe5579865a569aa79c25121154c364b88340a33306246d450359fc636ec0c18f6c9d17365c0c28e8a9403280453383a7144940065388a29074e280a7d1d0131f8a19dc8024e35aba6420a443c8870e51388e397878f05d60adc15d8e349ac3568491794f28eb304c46c3843b2106461c7118d612002401478e921d1de655943ac80169cb3563cad086771cb13b0609f91988fcf038c98647d19d823e8c0c28dc481231bc404887e70b9e1c4c386866d206a1f44aee815702aa101281ac6bb09f2463430247d18fce02442e784030e1e1c342dd87d1268255e23e8c66d0de20bb481a84030d76551c02f814b2cd657f407787d113ca436aabcc5bb0cda1aec38785cf0de21ee42ff8425043a41a423f840c867f4b3ca00833f0af952b6ac7909f29591f9e37887e709f613e433687b9298a1814236863b0dae46329f4c3df037546360a8918d27d223f2867d0131c26062486747e781221c5c35d866d2af2588496786d70cde15f4209934d00e6189c3f3874d054d5886abc871701221e843dc8465280215f40ab961f87be1012abcc717012219b435d82db2d9e100c1ff83f105e60bb498587a1235a4d0414c81f920d23424abc960dab1e427c49c560b9dce05e47c555d58cee4312acbcfbd2b2319dc7ef53218c9e4c822acc64b0ab1436e7aa90da9a1356446848eb2ab2357540c481871b1534266848dbaa5470f940df4dbf9fce3adc0c58dbe81231bc4ac8870d012213ec0a883bf25450246ac885cf05b61c3c3788091054656c2742d0052b2e3e62098ce8502611036b3585bb081957fe37880ef0b765b7aaf2c14b2879563e24e93869cb3563c149ceb71b7e05fc7b84091ab22173caff92cf0afa01cc386870f07f60fe4af2960b0de259ac35d866d08261ec4313960d052617ec32e80911cb1583633687e7055157feac885cf0f421c3438783fb2bca582c378966b0b761aec3dc866d0bfe109414995ff0cb9110622f8440ac170eec2dd95fd8de21aec33695fca6230a4c98855e5ab22173c0a595ddaa8e15f423287b8abb305e480f55d39ed656a60bf8db8ab4f0544951559da61619ccb7e55918e2e0fa4ac882a3053a4c2c3d087b909ee17faac8c71707d24c2c3d0959109f21ee2ac8c71707d24c2c3d0959109d21ee2acbc1791df1564638b83bf07f60fe41f4959126160b6c283857d00e6052c33691ad07ea12e4b42559185b61a5c9a687150c96195c15490692d09563e9178f029ae306146b85561aae606faaabc2592a1907a6aab861903d21aaa8dec6bb2379436e35d91bd00513d767ae90daa15b1aeca144b95972a05942508b929ebb42b41a78f5c972b55845ca84a117795586ab095bd172155862508165175e4a4c5d2503d961612845894f35893a304a150cf35212a0d4c81e40f7854203daaa2c64f2c4550be24e8164a4374c2c31d50e588a611348724ecb827204fc7655193827204fc76c50698296551c2be807708ca41a4826c6bb2b4d409605782b90576413215ac279056a028280fd1092326506a18ed01f063a3b9c18b9024a297052cab950b5862e42a2729ce531d5d238e75288e31f75407e18e831306223b0226ec6610cca1372790c661294a4cca729cfd1062e3e8a5b0cb4b16c2452c5aa431da03e3b6418e90968e93010401f803b1ca503b6742843b1b0e487c0e4901d118e38743a480ed1eb906860d0862b093632224b6c46d243517f635d930b12da142c38a84c50c961e842fe4d87805a00c40158d869cb31aecabe81f90a1656647aa443f8bc2396221dc43f08753aee11d82351d7504c60988e81026a3a9a084c74902123cdc18b8f209c3b3874ab082bb1de13ea6770936b16660bf4171825b0936551455e86b32d313d46020803d1ea13b8624e96b49adb4b3c6b64e6588763fec77090829c7f08ac11390329bfb38047324dd59bfa) (q (ReplayFast.packedGroup 6 0x29a463d12525de0e6a443c0eb02ed2176a80942c8fcf11b48a747d1898e167a302c1f90c091e8662c83a51779031606290128eaf19843318a3a8c4f06146e140b98c4e02e239fcda102f605e46c041098e7e3a6c0848f6a8e7f1cfc084817b1b111cfead48eae861b195c32582a91ff60c32394c16d061200a221fc43f1fd506860d0912c8c4f031c39f45fd82fe06046f7450b9cbe38a21e7d087079e02f473b4507893628ea1e7c3cf210d13de0be81791ddd13d60bd8e0889d708ec90f43fda05e42d477c41e583ca0ff2274c8870e5240dc83b44e79df238240bf8f9888ff4014220cef9030a382221fcdf5030a3bc2206d07127ce3f121cec40d073a35fc0c48ecc881b3ef46d8818b1d490f3e7ac90a920a639dc005c13500150e760c281871ba10036812871700190246181839c801b003404882db01550e7e81a839f1bde05ec7c7439f82fa46621c7d5dd12d6420a18ec3f527560d02062cf03030a384a006c717018a00340a884f90d7a551c18e83330c050c76006831d07be05442be806305b650341419547018a042c27c84eb01220f3c202956d266e0e7cab596b103760e3c0bb43cf801a0f7c0a882db281a0a0caa384f509f210fc201839f2ad61ec494c93130ca20fd4ace910316660f3c8709093056e417a1e7d42f0cee18ac73890771e66418c1a78be4873f00340a89547018a13e435e86f10e1a4634301431d801a0544aa380c509f21af419c860283c709f4817400d8e2e003207cc7571f89003606280f9001a0c741ef930b2b0e11043d081e309ce13c42d3838f8d7a0e7c30141e3818a03e421f830f09b23424ac781e300d645fc0ab857d08ca17f218ec00d018a03e416d83df07ee4c2cac384410f420e3c27384f10b4e0c743518341073f4a640fd864f0b3e105488f438f801a0f7c98587a1018a0ee41fc83f701f20b6c21f86bd0e02151c18e86a30d421c2c1a0850707ea15f4097814b2d6206ecb4290d705620b5432d9297295a05dc7d180e11d16410408d95f907a50c761ef86bd0de21c54af28e00801b031407c940d087e0c3c26c86f10e261c3438785bb001a169c684958f03c601ac8bf93f702ae0ffc2be92cf2a3e503c26c830f0b4e3424ac781e312724a6432892ed05aa34fc1e28a29143a289451182e91441078e7788feb2a2e37d2006c5bb0e1e1c3438980c501f210fc35e8091279a0fdc1fc83b9001a0c74aff81e2863b17cc2fa930c801b1af46b683b90b76503435e86f10a8e00340d381ab2bfe538c11394ad1f463bcc3ab8e8b110e41045998a7b16122c2c5888d5d0cd50036a0686bd2bca396435e830f09b2151c00687e70c0635841fa94ac801b151c27493f728d64eac00694ac83c71e84aa3814b0e1e1c4c35e86f1036e0c74285941703c63c1ca9c431d8e2606dc387870d0de210349fb972b14fd03e60aa940108020fcc1fd954708ca45fc35189712532569c07c40c58e2e031427c809102a250344d9954720e90b1e386943c84e337cc6df40ed9b1e03b475041a19cca24940bd8d7e81db06146d640c58e2e0f7ca0695bb01da4c2c3d08271018a10fc0488701080a55b49a6920d0d421b040d0814b20d215f423293128343561cab682b105be137422081bb037e5ac4695960d0262151c6848ae309e2169c0b5949d03ba068484f83d30f7e1e9c3bc82c72bba4a24ae994a706d90b1e86390c11e7e506482341a1a85e12740d04271818a03b421f809102aa500420083f30806551c232827120d24c4a138d401259e1194a0685fd09ce169c621827102b6064ca9982272c1a0b1c862909f21124d7cae982e3150d0b1e26e942f1dc22ccc9b586b304b60e9417e8fa92d324a1479a42718b3e193c94c40c581da024406285a718860f02062c3fb01da10fc04883e907ee0fe41e0930b0f424c2c220837905b61364138839322960312006c00d1f45031621d87012d0a04c486b82b12b3a0f443e087750ec60b1c0e480c4858f35ec0988fa30eae4084498800c84e30f948d381bd037602d40a5952281db2234076870f0e1a1c4c21f809104e23424163838f080a55b40d581a72b1e151c2dd839f0c7a55dc1e7897108fe0c7442e8627295911fe50189f913fe27f49498a04879f1bc427b92e727ed0e7ea64830b04d605b416e804721b50b1e163814b0afa1194aa3906920e90b1e07682711a120e3c16343998d5e4b4a163c70f0e1a1c4c21f80910b760b1cb35438f82ae551c2be84652af641d2163c6f10a8e1014ab68d2b295a4b3c31395e71776104c2f882c684e303b43878713281a10fc2a38403280210040ce819f08ca4b3c2dd819712e20e649558227295a48bc5ca8b3326d60e94adf40ed911a03b2084c179030a369a076c3f907ee0fec04883c10e260b6c07681ab036204244b89383073e09c405a41098e1a16ec3878713281a10fc378854725aa4fdc206838f0cba17cc72c87b1275652b40f28e3481db0fe41fb83fb01220f04387870d0e2610fc37895df07224fdc37887010d760f041c982d9034e04c421d837909b211fc28584c92aee03b41e79005001a042470e8ed0801b1f446cd8ef9001a38221e7d58f1dc22ccc77983cf0eae0aec3accd711c411d5e6ec81851da50f3e47182bb1c8503b66c38131087617d43a694df0eb238940768ef31d1641041e787bf0eae3754a9088c721ca) (ReplayFast.packedGroup 6 0x36f40c38d8c9e9755840de4f45a146440c7a5489b9c36061444d408ba7a6029c04587d09cdb39b484e8f4520e6002c825510386a24142005c0bd001540e615d82bf207102c68ce80b0a1e319849cb4c5b99c2058462d50e98de6193c32a95b0a1cf1b4421892a88eb70914a8f8376851f1184147938a8aaf1d6c2ab94f88eb71d6c65b41ff83fe116a854c24b04092e8e5d9854f174531a68738c690aae31ea486cef921520c4c861478d84761e32207c463081d240e48693851205109e213850488cf119c9c55043a0860a6400f9246a1cf153c2a48c6e9c7b010401d8e3c9c970d3c72550e58dea0bb4870d3210ab2523a647d25503a1221e04388869557323c1da83ad1555323e57283a918b1280611484e88f4328043d08a01075a0ecc5c046058cda18125f1cc29191e013c5f150d79d321012868c3ad11e54326202923506ed3ce635b82fd2d3104de09b81431e1d39f609f81331e7139de73b8e7ca18f129476350c187fe42ca73bce770b82390a515c6a10a050e8e5158a050746277a85ad71914a5424e36686cf141d421e53a892d13c141a67728b89075a2f2a831d5d316d1417e22690f0a027441480947a982861ea2829c1351e35411eaf689d2a06f118c22e8414997732ec6804a89876a2a224fbc3ab076227da81acc2f2c3a325a6b1ca2b1ac629c2812ca8315424cfc57550218d5e4de280acc6316c6049460e49a193e626845944f7789764b7c64f4f6182e23d827b7c55718bd1fd63fa85c29dab43247f185c121853b1e76390109d93098c0144ec7a20617048834eb5a3d64b8a74fcb6b11aa2c2a745d01514e534965b3924d18cd342e692817b1a15376e6ed8ed49c633a2c78e47598eb2390a6d5cc87184e013c5f04d699ad229726b5cdcf1d9206147db4d63abe629d2512cdab1d6a36f40bf8f6e9427284c0278a249137226c15b82bb1ac5226e44d8d6a9c5b38c415b82bb1c5938c671882b91eed386ea6a8ec70572386a6d5cdab1d3e05ec6c64dab830a05e46d55015a02a292a80fc3d703754056516820f14353fee33482592d313fae224844f21cd36ee7f58fc5018636ea7f5c0c7018237627d4cce92c9633b27cfcea3056e3aaa7acc04f24b24f1458c4f358d661ac45cf4473a47211ca799c667093221aa796c6fd26861bea783c6b717313c1637586cb257248aa709d1eb23da1bea4b6c6612285156e330855b28b9078e1fc81e286d311241b441e39c26078c782871907d23c1c2788c9d12da45f49894f0788da4944ada807324353c160f1871907d23c0e67a85a69de3101c22384329c27078c77884f11c26192c94c4ef18b56078a777c4f12cfd3b4e3b296c69da3039ca7f4ecb85c62aca74ac6af25b539d615d89c09ce345243814305a6360c12394c1690e51188609c86209ccb1bb4b284e5fa7464d5a5bfc30f16fd227e04a889e9cb304cc9024e358cca5b62701c6611a8123ae01d88ea84e708bc701422d845a4f3a047c08f04e5217606a885c9c5313248de41fd877e07f2257c6bb095d3886231842891971784465401193760042621c5bb188502663318098841b198c1064e1d81765bea48dc03f1235380635b96f2966f132459b4df58d625192388c6bd21d1073e36d81ce876f1af41db41e387ee078a385c1bf2b0e03c401444fb808200ec73a41e389f6078c1fd8e130e321c4433993ed1be913ee7008e1d09f6384c38c86530e1655e270ec3fb03c638041f495131baa06ea709c7190db216f474a44e38dfa1ad42714e0993ba273c02789cc9c030fec0f18e091c0213640f2843b2b1e3e6477c901f2009384636c965c9c03556c6d88e009c130fec0f18e091baa0fa40dd812924a236c488190910cee4432704c1e31c030fa46fac1b70a4a06f269cc1651a725b026f9d26105d529ee30d917483c7078c0d581a90346023453d84c50e321b649a6930b0e2a420405a864b11ba4a626d8c0d32d9d29ee0f1808d03561c6436c934d237202d20f1c3fb03c605448b98e8f0d7a0cb4262955283c7078c1f496d50e31078e6d886bb03c5148e1dd817683c736c426281e327ea554a0f1cdb1094a13141f485231ba237540df80f10e321bc49a6930b0e2a39848e3830d25ce51ac2748b3314f6421c0f18e089b630fa46d84db988be10f22c6d4df0b1936c66d885238a4614ac0df4db1a4d2129428587190b7a4d3498587152372192c95b857f24a201dc22284651c7e180411391670e9211046dc8db11f4537562de87189b6336c490f4dd18dea4d726e5c00329fd370e3b191089b7f0d3c1a68f2c91370ae46e54895917e2254027889a9b633b2c8c942cf9f3e3e7411b8fba84e70b3c1394dad92ae36b463283c5183d36b64ab8b649b4f5c444624da1985a2aec64c92e517cd366e8e491cb0cf5363e1f494db03753626325865105a9360680a95831f8d35fe7b18f710cee3daa6b8cd710192031c8444d719f8e032c8034105827204120ffc1ff215935b6ab28fd09ad328440278a229ac335846b48eb302fa3a726b4cd61030e45a26b0ceeb1fc605e47c74d3f9daa3c1433b8efa972b41ccaea90d094ff3e6c7808179202127f67088f9b02f640424d9c0bb018235a2182c74d04520c1419e40358cee00d24b8c0eb29860c0c0bb496b82723b72220c0f9018a19dc2208fa29273512433e49318616379c0874925803e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b404d4b45968a2f6c5a283ad03b219845b889a718192dc635e85b10b42493cafd9587183e2fac88f911d10e21fa44a391d1082e18145514b4595ca475c43d872317ae4c945e64ae5875a43c48eb4acd959a2dc45728b89187a31941d98b4495cb2b345b883ad0cc2307c5bc8ae517f12dc64668b4f8cc2526a5a2c66115cb12cc080854b09c52b365668bdb159a07641d68ae5067e3032572c3ad0b6250942d0924f2b0e196c26a8beb02b6307c72f866709361abcb4c855b04b60b7ca1b8b1a959b2b344128ae117ad2b365669359075a3024570c66128852b361d681d90b6250942d084c7249e561c327865b09aa05ac5668ae126324b742f4810f00da2572570d14b298606fcab88d0907f25acc1e04acd8d9a1a5c3568bbb043e3a7c3339228955726b44a98b42904b0eb483147b382161ecc4128a4e94b358eca5082cc904b299c3308a6302ca58ec31591c3108e4e1c33c47b38e320f7c0858a670e324c2c2dd8a590cc2293c25d81650d5e519a3d7c3f52a89109e0b08385a3be580a111c4bb2456468a085c165039a1c641118c430216327c6588c6b194e1abc8ed410b82ca1c6411183e5070a042c678862b084e4bcc5728c13266e2d7437fd453104a38d2213c1650c5617ac38c8c4319be1bb466584bb177a2164609410b870a059438c822318860f940854349ac1e0d24945410b8cc21abc2138b8f25e64bb499b82550dfe46c4438882b1cca042a37fccdb15ae2d3c31583b505c64732213d33510e221bc41587f70216109c3159608870b059438c822318860f9433786d72b321b941c28ccb19be4c8c408820b19190e1636b866f07091b9697690570bed0e1633086af171e4cd4438886923ba1ebc991820b18ed088e38c822302ca073461b8c9f19620eb435786fb10e221a441591dd229a0e1465381611eee16245f8864710650e160b281cd0b76106cb1d8cae8447088c1c286e518b2337c0b08c130f662aac37f8ccd16b91bfe37f88368f67337c0b087b316ba337c0b0920508ee204440a92391352333457247b392a61bfe3da881324091b961c2871902ca1abc37286730cc21bfc1d68b808dff059433086af170219840b286af0df221c437f86d70f5e161637c886923ba05842c385850c8e1a4cb4c47af841632023d0c5ed097a214a37fc6610d5e1be4434914d10e220ac4378427197a042c94695f48dcb059435783850dca0eb46208c4b0cc2476a372c6e518820cfc62546e582ca1abc33086f910d247748a69149245e0bfc9918bfc821719843578cbd23b6331a07dc10b01f50e1638c85bb070a332c646866302ca106c678862b2d6e58ec209c8250cf10f9e3d9866f26710e1638c85bb19460e146208c2917aa1b540b2841b0d5e4a54513886f0c56244c3fb928b06921b921c2c3ad0e3216ec33082231946059435786f910e221bc43487e91056453420d841307ce109c17f86af075a0e149468c8923a23dc21c2c6af070a1bfc0ad87d10c9e4d9c570948b1599104e1d686af0df221a48a688711056104c4a9842797fa58ec6074413968a58ec5ac422384461ebc1118b7104461e8438c841323f605940e68b99194e058421344139946104c3d7cc130f5e05925b8d647186d104e209879bac8e2e62209c5bb271a3c1c37d886f07be4c2c0b281cd21f632ba111c22302ca1e842098ccb18b22ef466f93b70976496435981610f364812209c2230f4219842098c41134e312a209c7a10446059435786fb10d247744378ca3082605842138ba516e21b1c25d94b705fe57c2213c869229a47749c6933a88271e8435786fb10de1fdc3cc87191d6e2ebc6038b7f06c65824b0783210c52336c2d380fd0f621aec2138412a29348bc0b091492d322d1432394b6a45f2d3c4a98c06a293096c4a99699226705846034b8f974a476c5d74b81a2923102111c71902ca1e842dd83df2616088caae869717022ef45c78bb92d6a570a5c0cca3271a2e02651c6e90dde31625c0cb81191a33c4b5b86630c5643ec6514b81a66a21bc5c090fb8fee1acc315960925162ff25c0c86f0fee21c43f48c89181e47444a3960915c2105c31484b921f64c22111d13317022ef45c78aff04462dc2899c5bb07be4c2c359938d245e2c945a28b5d16b21bbc99a862b226548be9c686b3245e2f54b658a26a45f48bc67887f3182548be37786b3266a1984483886f17fa522c607438787920e1a915c8132d91486e2128508a41b47443f4887128b946ee23b91bb2645481666594f719bd47ee78386faa3db11f423d972f005144f60b894c1227946f635b966c8417198c10551a7893651f28ccc4311051464e17e86b30f371bbc3cd4cbd997a58ec66d518d82c253da8b4c4bb284d459e31588faa293476c6255133a51621ba896d47910d1263e218898ea21b18ac8e641278cc2049a883c3ad28b93da635b8f68a20b1ba435a84b3266234527b8cccd15c13c1e35a8f068b3316ac2cc4db38ce6019a39fc73f1b653ade00687189d433a840be81811d6d3a8675081871ee1440e7c984f71fcd3e661eb8de689eb401427a8f98a0e71a8ca1e4f658e46517277dc2f907123a9e91c887528b936de08c91fa9b0b49bc84e4a85950a4e446db81791b0936ce7538db302fe3d926f8ce0b1df606148034dbd9b7a37c21c3d1c922660e1a825c4d5252e196c0f54dbda4da) (ReplayFast.packedGroup 6 0x269c4378c530f3216c46328695268a30f204dc15d01fe026c1e192f9075a0f6c106833f19722d0c33086af1abd083617f820d263a33aa19fc3ad0786493c0ad931f247221d4883420d8d5e0eb49c482ff0daa0eb44348555229a07a64a98b5681370f6c1e18b1b0b022de41ed8b1b04b60eb41e1833f181a026c60f924f0d5e056c491415d81fe0f6c1e1815d041a0d2c2888ac710fa1fdc3fd887f0f0e2ca463181e918765954ad1911106a218a48e09341156107a6563887b23d207a43994511970e0bec563887d0fee1e7c43f87f10d9a318c359836324d60d5c28a88b9185d0d2e17f87bb009e1b348e4887b226233a402785b1202a2d8c4a9817d192e126cb08420d87b60f0c0ec834b0d9a0f0c8e4887b0e4646c4357831e82bb05742888bd916322b1c43d91e9231a302c898887d0fee21fc34683a915423074106965317ed1a3612d8be90cc61a32288c34b0cc240845eb434b8d9a09a61d68661239223cc0b3c87b0e460faa0aec6cd02ba2f6458c8ee316ed0576366882502ba218c5b4415d8d9a198496d88f30d6e2bd207fc0ff02ba09a41a58c671976059c676816108ee46344088815247220dc4d48b67199a2bca0b3c9c90b62493c2d0859709aa193c237865b0caa059c1d083a915e607dcad741679936198c0ad82ff02ce2d9c10f936705aa2bcca9f83f92aae027c683434b8daa1bac288870310fa21ec8f4834b0e674c8c628434b8fee1fec63186d50b6207a461d84b30d625954ad1834b069e356442941e98b621bcc4a786bd249e16842cb84c702de134c26a864f0e9e07ec2ff81e9209514460ec804f05fe0f1c3dd8ac719d221ec2d891311fe24ecc57783bf217a06240c38df91dea534c1acd571037d09a635e86d503b20d642888c650cc21abc8ed8c530b621a5461e91b110e221bc3f487d50fee34b488884170c5253741348c308d2b1abc33085a118624a54438886f0fd220243fb894723a20a3420b85538c8a2aca288c3590a221abc10783ad0df621c443487e9229a154c5558ccd1592474463945538daa0bfc35783ad0df61554434914d12a61ba443787a110e220243f4820f0aa6321c330849b128e474433c841715be191631487b88aab21a48ee886f0dd212ec9e34553875a1abc37d886f0fee21c440487e90cc207642d8924f0b42165c0ad864f08de5a6412c828d0c6618c42a9849b128e2474243841f013a4c1c3e94553957e4d9c59c4511875a19844d38ceb0a2232e468a886d10e236b43f48ccd1b42144e8e88af08a230eb4927815b28ba21c44348809229a24d46d6931e86b31b540ec892f063e1abc5a7431f8cc2475c43f887b0fd247a43919323189e0c7ca228c38863f16c433085a10b2e11bc616849b28ba59d4808415fa8f21a520aec0ff0daa07640ae815f18ce2f2c6808cbb1cbe3b941b1831f19da27242d885a10b2e493c26a846f0cb619540ad8c9b02ce2d9c10f82dd05aa068c1ff83f90541059e331825b078a355ca86415f8daa181c375815f129225345c38c630d660bec1b1870318c221fc43e86330c621fc4404879f0fee1b9c2aa8c2f08e2126c48e88b90926144428a80bd12aa0d5c1ac872d0bde0f2c0b3415f809e0bfc1e38bc70f762b1c1d28ce910fe21ec2d887e922623fc464b931f02f611c433191e282bb03fc4998e5f02ba2e2463283b30d6e0d8c33086fb134e21bc62987990fee0c844ad926b01fa30f42a385a1098e4c620aec0ff1266397c0ec815f02b90c7e25d816123264c8a0afc6af041e0eb40ec86070df621c443788690fd220243fb914d12a6057c5d0897712f649acb0485550aa618cc63983018cc211c424d891d23a2121c04e94ec82bf0eb433089a70d5e1bec43787f70f3221c43f4815f176e0d8cb04831f0c5207b4856915f190d057e1d686af0df621a48a689530daa1ba443787a10fee1e7c3cc8871101219842d885a10b2e493cac384d5051a11bc0ad81dd0c5218ccb4c89a90c8a097c399815f28562a420afc4bf0d5e1b541b187ad24d623dc289835882bb0eb437486d5137e270c5e486610d6e241c99a89a716ca21c4437886919d61fa440487a1229a16c449a8cb92d4212cc88283010c8a20cc0ad815f02ba06ec0de871b1932534cab8873723a23444a108d04926b16c433889c50b42165c26a865b09c63262499c93323ae21ec3918935126f1abc8d84935a66a2e12499c6d5125f0bfc1d69479078e1a5696193c281ff03fc34a8c2117b20c3c0ec8c1d23ae21fc43e887b0fe21fec3fb91e922624634499892f181616c41068bf72caa4afcad19111023204d42168633037e54dc056849f17d211c4249420d8b6224d440487e90d7a50942d0924f0c9e11bc32d84d517d2056c24d891d135207ec10682df23c22a8234ac0ff184203fc5ec86cd0dd624dc07f81d9183a2ddc92c8bf70d2a3cd48eb83a50966152c605887d10f6214c2d887d5226219146939627071124de07f8c2117b21b3460e893516ee475c1d2887f10f63d6440491e90ce2463460585b1284a168432d84d517d2138e10f9233123903fe5668b4516e22f6c04dc661075a1af41878c1f127624dc5fc84b31a2a152c438886f09c61e0c3ea87f701fe34b4ad19111082e18a431986312506180ca9b809b15452dc65b891d710f61c8ca4b8bce96e30eb436686612452510c35a8bf48137)) (q (ReplayFast.packedGroup 6 0x1a3633882d8897b026c1c983f907421ecc259817102b60f5c25e86d50e9e13744d3868d286e20fc3c0caf31936138c5b3474f89ba049ca1b87338dde1c865ab8c8709c62b7a377c68709ba1b34a2192290d6e2eca25ec09b0f6607641d084b32a7e05c436a84bd2a0e16a442846d58b2e1bac26e86d519b231f4b398ad28dab1bf443887e91c261e0463f461989ba18645a58c7d09c62b4a30cc6fd10e21e0c7098b4d18fe560456a459799862b2c9068c74897b0f5c0ec958707f205c40b681690966165c30c83930742056c26e89a70d1a50d435d94d11eaa00a425e8dd08d1b20fc67f8c9b1a0211d490b46198d761862093c1270da21a3230cc4dd1eaa00a41c983a11ba21b04093943529a212f630c84ae824f1a340938ced234e3212093c4bd024e469c64146c78d5e1b1a2cbc1d907ae1924ac3816d02d21aec7aa80290b2e486a343cadd16aa138c6424649a9b645cc03696848b2f175ca6190da89670f5c0ec92f30776455c2c084b327a64392259c1d907ae4bcc1dd858126de455c25985cb0b9e05b40538d092dda45cc9e5805f084a1ca22c0c2f5227d12ce0ec858107ae4dbc8ab95870e521a8c1dd94c922b24bcc2cb86950c921a1c36a86eb0dde336463f84b319a51bbeb248b4b18062eac668862b12e51bae66a8cd723e231ea36accc3197e31d42598cc08b030f5c8ab81d90776456497985810d2b5bb42d485971a1116060ec83d726de455cac387290d460be40ad83bb2992456497985970c921a1c93f85810976088c23a95b32a8620444078813105621cc34a95eb2c761b1e5e486b71a011a565e2933519fd088e25d927f0d2a17ac11186c70c56216447d8b968d8f325cb248c9884472fa41118b6a8d2b2e4464a8c930766384a2c0c5810cc61a3434a86c7234e2d5a363c2110d8e18ac99f891319d91b1e4c78cea8d2b302c2598c088d1b338c6738bb12da63392343d4c7082245e2324c6a90d3a156445d94d32296486a2cbd57127a601b47a54581990a321c5c68b3117c2198436683b32379135e31e84d68aab32a40278bee8a9717ac7824511a576583a271c49b1099138699f8bd8897f492c69244b7874a0ea4547449f87f2176c684448b8d5e1b8a1b5c14928790cfe35a86af18710a3658c804f16c5026e3d98717013508368e989468137026c106828d19b231244c9899519a60eb466b82138bd61ba433086af0c561b1437d91cd10e221bc41588090fee183430586792c1e1b8c117842f093e122c0a1872d102e1cc43be825b04ba083c109428d841a0cfc106809b051a289c62286af23550a3614683ad29265172146cccf009e2ffa106c09b041a0a3467f8d010c5658ec8e18847096e326a146c20d01361ecc1468a2718ca1abcb1d88270e464a54618428d875a0a341b584bd8cc2269c52c8cea86d719844d38ce6851b0a341b584bd10e221bc415963b197258f417f8c1e897b0eb468a86fb0d5e32e21b5c28d075a493c0ad859708de138c0b585b1098e136436885eb0cc207641ed91ed2b0e077436e916b1cbe1384a8686b726663da41b5825f25a221c443784bf097a4a343f4882b0912270c64c88570e36251c31687cb083d138e33086e909c621c437d86870d5e54b45b244e39056581cb1d825b16c913865e48b970967126cae1436b8da217ac33086b705fa4ccc7b4952d2d324b44438886f097e12f41e9825f10561e643e1963b0f5a270c390428d875a198467e86c70d5e1be4438886f10d21fa43ea87f7229a0dac65a81d905190dae88885950c5204046d191d119290a3640489b70b62493c2d0859702b61354146846f135218a4a158aec863f105ca6e420d841a026c18f8a2722ce318a18fc09b041a0c7c21891d711f621fc31587f11172325a18fd63119f5083604d87b315ca289c47d862b03b20c7a04dc7b3013608341b58cd91892331433083ad19ae1abc2c244918936251c477849086d70cfc330836b23de30fa1b5c3ad1c2603fc5fd420d841a33646248cd706d65a1c652436b8cc20eb435786f910d2453443887e9249e165c0ad846f180a31fc4d482ff0936251c56a93690697105c322420d841a0cfe6238c03009e3352106c6f3041a31143578bd1067e30cc48591b1079621c44378b210fd21e64338934516fa30948e895ad154d0cfe4a085b10b42165c26a865b0caa309494a892125c221c459083c31012138a106c661075a23cc106833f0d6a34544d6887110de30043f488090fee2f7c3618929124e198424d894723a2247433c841708322a5c11e928306020dac5b7433f97da3282106c661075a23cc927859702b605ac237865b02ba4dec4388869229a51e44d48b0f152e0f6c8f682ed286d057663d804f17bd03fe1e386cf01fd026e04d87b281ff0bfc1d6815e813703fc1e183db02ba026c6108c6716ce096c1068cbb067e33b41c5924123190cfe61082ff07b62d9c4e483c30b6216842cb8c9b09aa193c9b18af3077e5412106c15d0136319c07f83db16ce096c3778c2107862f2c77288490f6a48e4409918d19da340465d83630b2e326c23783e907de198c69e86488137057407f83db01362f6c59586d5041a1af433081d918ca1abc8ed8c530b621a5461e84b30a9646c4438886f0f061f543fb84e12222105c3148603250607b455996e5050908365c483b30cc22f6c36a81d92666) (q (ReplayFast.packedGroup 6 0x19bc36b8361188e0c7c3ff4361824e0c0466186d70cde0ecc2cb915702b60d821d9c1270d0e0c0466186d707be19bc2df83b316960c7ca74815b22ae48541fc83fb07ee4714a0885a72b710ece093830119861b5c24e866f06c2056c8ab8ad3109a31f21b0d4e9063f20441058c7c86030f7c2dd930b19a233543158c032c1221849b98c7c8107218c23c8127060211dc1d986b70dd2198499a849d245a1394a3b886b10e221a4790855b0d1e1a4c0e381c50fe220248ee823d102e124ca7491b5010602bc70087450dc226149fe430187be0ecc99a849d10e23c841808cc10c5632fc33786d7041631d2180c3b3093a3c842dd930b060218ac6008c4307661274790862b188a0bf431685bb0ab608f4314933510e61d84434914d10de1e6443887e90cc21adc3748953267a2d24258955d0d2e0d8463d846f2c7e0c7c568436185fa26144c485bf1942166408086b92d76056c0c7966106c209f4a764301999e2ffc1d9849d1e4218c46218a2713020c8c2ad823d266a21a48a6886f0fee21c440487e90d6e49ac4a9855d060231e223cc86308f2049c24a8549264620443f888b92646477440c88152472204440487f108ee1274ad2848f18c610ac1d287b125fe18a43208d408a93125409387ad024e12742a4864519d23394359854f257915262a487f48c8b16ec00681270c8a1acc2a792bd19ee324a322c5bb024e12742df8c6319f632dc1d28431094a325c86290f32ba20f0496a86448f5b0f7c33786d7261616ec674849d2b4a1eb440f4495824e125499188110fe2207445cc477093a202c247843119f5207636b866f093a082c4058c96892b310c6748c43093a153c3598c0b103a49aa23cc12710c623dc23c933510d2477499188730e4a21c440483b30d6e22e223cd33510e61c94438886907661adc1ef85bb2616453440487e90cc2127470184e50cfa5694435854d0aa208f40e388fb05be20ac3f88431237e11e424a803f040e1d1405682b90e5e0b4c47f48fb944e305c19189b112a60c0464848f7a66a21a48ee932310e61c9443883b30d6e310c40481271173198424e8e0309ca19f4ad2886b08b2154411e81c7133e266c38f874108f2338c33786d70416320a23cc82b0fe210c48df848f092a11e4aa448818a9e2f1a43cc6af26a521b623b8ef690c70dfc0934473879211cc4a247d18c52380a237c259013e3ce4243815b08de1f4242cc2e30ab5214e2528aac8feb1fd448f47bb96ea2c0c3dd8b849093318c5778b63183a4e5467d4825897625e234ac3b3074a2684ae98c630d2a289a410c54f101f1acc93547bb875a3a9c4a94619875a2a221c3cb85070e05845d9428d851a2ca22c2c6af0cc216121c3cb85178e2c0c1d683868b2f18642cb44b7875e12dc5c343af875e0e941d98ab08f6b0fe483b4223844624b41d98a908f430aec07c47818c9617fa3a7c3d7227907a662981e918191c8625d94a88dff3f147bf817b1bb11bbe76e8fd5030a3792375cddd27c23f2a1c6c1e5071a3bca36ac62b0dfd1a5635996ca8d0f33541b18c028cf7299496346498d5e1adc5d441278f661c5c093461987660ed454544bd8d06497a259c3d70b6244f21bed39d27124dec55d431982e244ea111cbcb075e2bca093c7b3013612cc1eb812725da4cdc7cc948d04aa056c93f822306321bac26e861906fa33641da8ad486fb11dca34887f10f6208440b91e927d631f2111c22309760df423b85891022204c404888123ae12f45798b672862326a25ec661076a476c3578af086fb137441f89a70f01088e111837d23ae33b41da8ade86fb21fc43d88090e460df456e8b55286232121bec3b515b64c9455c42238e421a1c26e86cd23ae48a4a21887f0d06259464141278f66026c25983d703b2088c1be8127242a212c498814f21ad049e0ec83d709665c1c45583a1024e0c6437584bd19b22eb463f8ad523aa4cca25ec3190d86384c3818c7d2cce2b4a093c3a103b20f5cb8388ab024e12f425d84dd0cf512f68eb887b23d24c8a1bec0a90156504400e806d06f9049e26e81270d2a1bbcaa886710d46475c43f887b04161c8c64293351719088e3d9809b096605c425e822306321b5426e8597076a47bc56a459797560ebc569431999862b2c1da8596844712cca9f815b03b20c643d084dd107e088c2e585d32b6e126c64d892d157d088e0ad847709761624408880902e20f5c6de94db22de19240df840504d64a9416582df0d4654ec48e82228cf7269c3a7431987ae5324259953f02e205b40b481d9063213743dd86cd0f6a1c0c2e5887f1a122024b76917322de01cc02f8405040a00a416f867b0c5212ba3ddcced125a2b7a3dac16907ae53240b6958700521b346de87032dda536c8b9916f0c9221fc0df8073080a09ac952880905961a8ca9d8b3686330f5ca6484b32a7e05b40b481d90632172c2e78d092dda45cc8b7805f080a00a474c8733a54a10949e5431982e2137409383190d2b33b4643920d15bd0c6626e816907ae53240b69587005205c436686ef04d619c495286950d3a1a8c354873307fe491c8eb909d204e21fc18c87ad8416321218cd44324520c645d94733880a50d48b782452b76486a25ec09b02e2056c3d984b307ae0e841fc8393097a06ac36a87330f4312ec26e89a7107e1d3e579887919351cce26e81270e66) (ReplayFast.packedGroup 6 0x25266d6936d0dc2453c138411582021c642eb89451052020c29e8049022a50440dc83370c7a250403886db087904564a481010e32175c4a2882912aa040438c85d71052020c1e08945022a1b6c18d8dbc822b020c29e83c1022a541c6de41159096045c08a807525652556041853d07821dfc36d89550352256c4254137828204da491c43b00e604bc31d82271c7e248a3ddcfe10f763e32491c97703a21d9c92b855f08aa248a4bbcdb51aca3f2c7f3918500564f5a4adc96512ee2284010801d12b525de038806f166e10f24b2c0270046256e21e8075021d255629e81b90c7a25363bf86db2cb610f403a91729293040438c8829128a5ac40dd817701d616a4b2d8082928b04042ef8718924f249c5ca41819afe420c0c095969283021c48f493b9fa604ec09f8eb091f735bc47d8e40926b113c22b90ee92671d3443b91c4925f21046c981851e1924a6228845921d9249e69f81871b01248e22890be8c8319047f0491fa76a40a40958176921700f401d8e2691f7061470f413d91f63aa409e8fe091ff00fc01d8e5091f7050409c8ee891ef582c7ef48b9ad463e32440d0231e1d218e080871890a74f4c2c0953e909b57744d54829810616cc2d3481da48a4ffc1bb47d19d0e06146ca47bb82f637b23d0ce671e7a002c822479b8576394235cceaf1e323fdc42090030d721d523c2c1811d491ae63a594328c8b093410246419dd206146f646138c2619d223fc47f02fa061c74d447f9ed60604757430d9d42440a080c10101064c3c2de8c9d0e2e11fc186879b0d721d3c29184790c8a19045bb8b41173d1906320879a8d73020c3cd8c9d261e16943e8882902b61ae43d08b770f0a2e7a3d0c8cd236221c4434882b23ba1e846fa945316d91e86a748bb08d732f1c5ce8bb329d24684a4b45238f762f1a23fc08307be1c5c186847f0b565b5223fc08302021c5c1ef830d0d7204ac2de86d90636327498785a51052068c25287a11666401477c847f030e021ca9f852321851e863d0838d2a7e4f4c1dd85808f431a549da822909d20fe43d6455d82ca073459e438d9a120e343ac83f90f410c3604186d90b7a0f7c38a864b193a15743a7881d07f20f04186808b053a209e46e93f2861b33d40b585bd098a1b6438a86f1061a1aec978481d810616f42ae83df19ea040440e953f0b02022a40ec0830b7a157498783df256e33d48b981011b79157604181010b7a0f7c98792b70e2e327440e8827105245cc0f1855c90530f7c04186d90b7a4fa40de94db2a320792413c0830b7a0f7c98792b70db2209c8b98d09010e54640df812b02ee02242c093d2904f020c2de93e929b6358240ec7170b4d1fd6262964d2cad1f4657f8afd1606451c57d47ada09242ec15f8e6a8d73499498786d90b7a5a1403891b92cf91a4ea6d94eb0a7d19fe7e98edb030a378a324c4550e6118fe01f803b1c9d139e7c18ed702f23f2a18dc117022a4e6c679410181064c3c36c85bd0202327438b83df256e075c20183fb0636191427384cd19ea064431f44e7aa12020c98785a509ce064c27482290b2f53249da44e781064c3c2cb819909d2089c11493ff124a139a322caff160a2c0c5808641919a0d822cbc0830db216f40e09519094a139e77084e68637020c2de83df07f6075c98792b70e2e327408085970322536c67a86410aba151c18d849d10a519061ef83fb010616f438b930f256e075c2cb81911e05165e04184c50db216f438a86570c9655042cb853f21020e5c141869d29890c6e0b28bb92b7a2ef2080c3f301064c3c36c85bd24ca1c5432b86550e2e100420183fb06360644a6d81992d4e0e6c34a86410b4a426c85d8eeb20e239ac7c781010576542c1b18b0c8c83020c932930f0db216f438a865707361a54320909b0aba556c48690bb20e239aca1782bb06c640f2320cf0301050c6e1fd8401010616f438b86d90e2a195c325926506360e5c34e86a90a7e42042a2845f2af90c6e0eb80830b7a4c3c95b92650db21a542cb950906361694266863f89b61514318d32b05050c6e84d90bb1e863bac1a7810106362fcc5f88bf506c22fda2cbc6d90b7a1c5432a9265261e1bc426295410a7e117c21e802124e602d427981c1081218f22aec4c5256a14122a4d4cd1cb905fe0bf8eea895b036c81b84ac892b470c31f8dfe88f32e6c513820f16e511be611804f17b910be24e95a4876719bc36b820a874b129486243259be602ba18fcefd201606147074083824e218c041832517560c7c5d38ba90c920d8631594a2863f0f7c98585bb0c920c7c91691b1085621c43d888090fa10c960418863024e0c941b08bc30da210c41d28bb511024aa21d2cbc3086216ec5e3800d0a9e18ac87b940522150d861ef930b0b762f1c5da849d10150c960418863024e0c941b0932310221fc423b849d1016123c2188bc086c30c94330831f147e310c5e08b85289e2e4c9608870864b0f7c33786d7261616ec18f932310221274105880b17250c7e5d98ba31d2d0c0686285c11fc9020e4318479024e020c1808cc307be0c7c6688cd50d8a11dc4c6849d0c5620a42178361188e0e940b083250ffe481c3f6881b104e211424985c30b8e183433f855d038e246a1b0c49d19aa18ac3598c030d0e5824ae4956710c22d2c10388090ce609ac16a82df0cfd0c7e09383011986)))) (q (q (ReplayFast.packedGroup 6 0x1d241269033055a23048c2804d0e5e48743df8805201a094c2b186e1006d0ab681987490c4210ec0e887630ece1da43a082ad0e5e189c4828e6f1b221e42156c02d00563632126c083055a17ec126863b0bf2502c2d441eb810607ac29842539bf63ee40ff8fd883d71aec2d4411588760f5c1bc915704de068454290a929a2081432286210e7e08ac08a88c1230a36bc01f973503fd060600383d702021c64414808303020fe418581eb29b6186408786a300e601b495292fb05ed07ae4a2818107f2212c0418829000e0f5cac389e502da3f3c08087190bae07ac7ff9381254a0e5c97d86970db64db4328914f0bfd07ae4a2818107f2212c041800707ae0c2c4f288292b0e05b401490a7081610d48a786010d3a180a0c0c8290106040438c818103d6536ca8391730c3213fc280807500e61b6c31d860283d7001c0c0816d128a20a41eb95870106040438c85d703d60fdc31289e504a606fc81486a3254a02d2300c3970ca21802129c1011052251438c85d7000e06040f583f707ae19fc1cb808313ca05b40b486510252561c0148fcf04a6102c9c086972a5d094e0808829128a1c642eb8007030207ac1fb83d70cfe0e5c041865102520ddc12986008cff040441489450e32175c003818103d60fdc041812906ee094c1eb816902da561c4f280290d3a3ffc205860283d705b41eb80830dea10141c9839103d6596c2d444e788ae11546fd84e71cb219fa27bcdfb253a3c7a042d2570e5e00f478d8e81010a3c5214fc6211af610ec0e887630ece1d4c44d84f7053e24bc76144f788761cbc27b803d125e3a0a3bfc4c518221dfa44dc21d087e13f472c88411db113f627384591ead13de92b872f007a139c33b8f571d1202147a644e79b320614746428f851e186c46e41eb810604a40d180df09ce13dc0f584671b0101367dd8e371f86226c01d804c83d707ac2d444e78346037c04181290c4235ec21d95870b7e143c0e887630ece1da43a084f70b52136427e853103d6119c273822b2a55139e310843b09ce012c3138905087e39bc73a879083d707ac212870a8f2323ec3c88f311cf5189e22b8455221513de47f808289cf495c397855f007623ea1e6c2d303d61c2c853841123510a7e11a8ebb0476189a0c0c94510520604003411583a204543b1877503ff0adc1a683cc83030f5c27381ba822b04546be817b1d2104560c281791b39021626f855e800f25144148083000e045409581ff1fba02141f882ed053d02160418115025607fc7ee94db000e040438c85d70b7e2514414850f010a188448f829d080a0f6c0d7874d0a1611fc2d484d911ee17ec819818103a213dc3b3845724ae235c2af802d1dfd23de31b80828f0b1e147b1447f88fe23da48fc083105225140038115008a04ac0ff8fdd0a3a0fa448f85a90cda526421282a704ce00a248fc1010e32175c08a808329b623fe2d48637898a18da46bd2570e5e157c01f803b1cad13de75084f71f251476ab881bc870f0e1c80184511fed0e1e22a844f1ff10a7e9f681bc843b115449a408587de18940de8085014d07fe08a94db010604a4095800704ea040438c85d70b7e2514414850f043a0fdc1fc83e90876139c0d1817701be188446b829f10ee1d3448f9569206616a426c81ff1b0e23fc35283870a3923fe6c3901d11fd0e1e352903b070d21de9b2887705a5247e15686750b52131429d869f2dbd235e04988d68a3b40ec8018ff708a2147247fc51d007e00ec72648b9a0061b84804489b9f861b847e447bb8cee37ea3c8cd671c32061471c46a591361e42310c621277a24ea28ec43b0e5e1cc43b381d120190ab636d82ad0a75139ea6d8a24896f07d403c43878c9219dc80743598452089c00f806f0169087608a94db010604a4022800702021c642eb8945109606948648fbf043a1b6c21b9381055b13142d4421d822a001c0418129128a536c42581a521920bcc0958177012616040d1851d113e4ed4080821d08b63ae433a82ad0536457210ec945000e020c08a812929b6212c0d290c9025605dc04981a30a3a227c08087190bae19d4156821d0d3e1a949c042ad8cda0ab208ac00702021c642eb89451052020c08a84e7096e0e1c1f483588d73394c35c44b787e2035c25b44e78a7a012436d894118990e1e4a284e7080a0f6c1e18115010620a408087190bae14f4024842b0f764ed44a081a904521b041c38e6c8f77251408a88291899139e08a8829128a0fbc31293d3037504560418829128a040438c85d70a7a04541f484e70375045608087190bae20a4041853d022a139e31e894d0b51045608a83ef07e20f6c1e180831052251408087190bae14f421585bf109606e430c86c10db6139c1c3d0690d2a47241c3887f1056504c51383ad1785139e425808309ce1eea30cc77f0635139e2d4850f09b213fc273810f004a0074ac9843c89cf01d44914115810620a44a281010e32175c29e8049000e5ac40dd8581123e1a7c08a84b785da5a1208ac5810ab24c84a479684800f040438c85d7128a20a4041850f0782045409594db075e04f425b94111fba06f447b83db07e20fbc27388b90b5250449d685bf09b202ac054806f003e081411088ff0c32192416782370476001c75e48b991723f8230cc02d005e3af225bc94507820454a6d88291b790ebe25b83af0c31) (q (ReplayFast.packedGroup 6 0x47640de864f0cb611ec23e95710552086e0fc802883eb536c003808303b216e41f4874f078209d41fb83f90bae176c6cf85bf0de604042878593034607d433a93110436098c6bd945b05460ab414b8fe8855b142c3108275055a01dc1158429004e19b43af8390855b44a411382ac852f142c3108275059e38f47fe872d0f560e1c03b8429004e19b43af83cd11c60a5c7dd4387a252089c1c642a3800e05bc041812b0b72561c26686052939098e0d180df0a16536c3108083025256248ba8ebf04c610fc44b82a304561a941c38e3b12363ec2151c8971d721eea131c1a30a16536c3108083025216e4131822b05460e463528dda85473afc2858621070e40ec1e6872d11c63eec3d5829795ee0db2131cebf01be142c31085b92b0e143c03c8eb9088a10d471f838d223e07741c8421b852e0a8c32e41f587f207642ed81a30a16001c2c9816f07ee175ca6d8621010604a409585b907d2561c3a783c104ea367c2df84cd0de6040430386db130e14ec88f9589086e0774131839301be361c03c822b043607d41c88387207612c43958eab1f423f343b6943e8723361c35281d1072241f483d8451210912c62858621070e0f344718fab1f3a2bdc3b543cda076388a1c9c50b0c4209d4287829d05463afc30e865d079a184c34e858d040a0e440e8804d071a3fca1c8c7650ece1db4397803f007618fc724943f1c2d0e3681d8e230099001e08080070e310dbe34b869b0a7d05fe6f7817f1f1d001e0ec8006864b098443b82a8843b1b0c01bc6cb182d001e4318037000e020c2d9821d073e3584a6d8c4c843b020c2d980371b1e001c04185b3006e0794062c3e90a3900de01b80c522e6491406291730106541ca6194db000e16ccb44853d24862532062c007018a00dc4518d0883ff0d3c1b740c5818a129401b40c587d200dc00380830b661784ac380c529b61864a8380eb2d6214f434b86db2486259401440c587d2020c2d980370bc2228c1fb83f9000e03e4377823b018a09d41dd93b50c7a36ec0ff80d30346462429e41ff9de61c2c3ac807b05760c92062c083000e00dc2f0839311460fe407c83f70dde08ec14a862107d216cc1d0815b07821bd41c8816d09ce14f40d180b9018a11ac1c681ff1ba21b6c46e84a883ff001c3ac803708d618a41bc8ef301f2020c2d99587092e04042588fcf03ba07fc6b5938b0096471410e84f706c63c845b144f795f22bf458291f1160d087658c8b1115ea19ec58541ff84760d34a2081ff0ef61f02062c0830b6614f40d185bf0a1e031418f84fb0dc2116410e92671181139e04185b308ba14c40df80d309510e4e04180371146001c1fc83f70dde178431085b30d2e1a6c29f93810256068c1c983bb0c7a05dc0498095263202e422e86990d2e03e411d85bf28fe507c27b4393878205b41c983f9020200dc45185e1000e0fdc377862107d21aec34d80830b661a5c29f81a301724e0422e80f9047616fc27384f7818a143ca408d87063e1d6401d821c89cf1a6c34b853f034604ac9c0869d0d3217e414785f1079912267ca84119fde05ec6fb43fd9c1e05ec805403790c600dc04185b3000e17a42b3939b10a100de04185b3000e17a42b3939b006e0ff41fc8d6087fb16cc2f4856d0ade34d4098c3f12b0e3efa090c03d0ec61d9c3a98dcb0e5d00de04185b3000e17a42b3939b14fe020c2d980070bd2159c9cd85bf0a1e048401b83db07ae0fbc0d281a91fba04c428580e107fa07443b1875329fe145c7a143fda76a3e8c96581819c863edc78e8fd500163f1201bc121010616cc2028181006e03349e94121810616cc1f48121077654fa14dcebf09f6406c12681d10eca1d9c3b6872f1fd60ff40f9902e849b04fc09c95ee800f540c0034121aae200de0df81bd02563f72003c9451052040404187190bae001c1eb9587006e0934095812902420fe406b89e5118e0cdc043936f1f7e00a421a8ffe849b0f5cac381bf2d6250441dd936f13ca1a8c814421d8dc25912102c21d1252440422990ea82430f5c090818187ee18949e988c682430f5c20283bb282254fc0de404b8c2a237201bc007128a20a41eb95870dea040438c85d70106060401b83f904922794102912526de0994176829b0e523ffc2088439235100de0c0800707ae0de408087190bae16fc4a288290106143c21d824d080a0eeca68803729b6186480f86db2a0e45cc26c84ff00ea01cc097863b206601540258d65230a1c7c39887751fa63ed47f681ff1f85012e81981d10ec61da43a9877504a6012c80e909f02423cdc79481ff1e8d01564d28488806f001c0c0824d02021c642eb8945105200dc02a424d87ee092c4f28347040901561eb80830b7e10ec1bc850f080a18841dd94d1049a40cc00188c11aca461438f87530eea015427388c10876420c6b6892f0cee13da273c43f1f8207fc7e840038c4207443b187530006094c273909f024213f2129c1d10ece094c3974003805a00ac001811d1ae9094e01f803d1e463cbc79586e124cd093604185fb0efe16a20f5c92f1d49045602a8f9f056e210478940559e162104751404b8096015422a90a51e9e396486940378302001c1eb8083128a04a401b840513ca43248544037800e0f5c0418181128a040438c85bf0bae04540d18933087620a437a83790a1e0fdc1c8862103d6) (ReplayFast.packedGroup 6 0x21f443d87f70e4613dc5388a4922222952058c17502e617dca6480290dba185c20a40a9aae202a405582d3003e02c2280c8dd21d113f6ae6809089f729cc53a8a57147a51bc52544f7a362511c35a89fa897f0de425f438181ba0e0227ac3bb21c912de03a84b681330ac404c44ef8e1606f2276c3d71261139e05d93be89af36244ce44b780ee4b6224fc66911a5122606e84690ded0f3609c92628727038409643018e561ef447742c788d250220f7d249097e4972083c4df020d060600d805f022104f61fd81ef006a0b1c196813d006a1af4180413d87f20fa40c08035058e0ce419883cd061e1c642de94d3036e504409e43618d5e0d820f7c6f10e3106b6020803d1ea237f42e08f52827b1bfcadc8489027a04d48bb8f6d1b523dcc13e81ee83030b1c075803507721c642dd81770b7a042c9da81a70de206b40d58339065a0cc435e917d07f21c3c38693b9094a55e4355818109ae4b2c2778602858f1c6416383cd006a16ec2de83b90726042c2d39153093a3a121c9c5bb0de200d435e831f8e1a0a82163c4b1058e07940d681ab034e1c642de83f707f21bbc3ac8ef301f20aec38782d505b238c418f834f072510a635e9072858f0f3424f92ef00da1964a0880350d7a10a41f48719036e16f41634429806a0ee42148718872314dca69430186020e44355449f893e12c64468718893f1c642de810b006a0ee421484a5093a13d2214c6570ca21af4214447982f6373a214c70d2bfd0dc63708370879f22c48b843cd877e00d2180c58b09d90b6e33b830083c7078c16d4393962e2c3c2a78b1287231c3438c438d8f76225a1c3cfcd06a23ec21bbc45d28110c9603a807706ed0c6e81a8c9a86030c043c2817d030e3a4a180cfbd1d9a05e47bd42ef88ae115487c4137826e39f48298fd285ab078c006410182021522167c4c52a820a0c29f42ad8d86520c37342a181de3f7208bd4db2a0e4e6c08b807502410a3614682a11e7a0d4482242a39dce37ac0c28fde853f13141b793270a790a7656d82e316a50a4e7658b2a81db03b4149429b81ae56c208ac1150d250a5e78b8176851b0a841a7834d1e49098e30d96e283ff489485d4181879e07fc0c0424da08236fc79d421f87ee1004684413b827604fc4b5413b9faa04ec759421b898a14f41b7853f2cde140a0ffd08d1cee17047af9059001642ba0fac2452e4d07ae1468b6683bb426c7c281831bc904f678e8d9702f63c22098c3e9073d00de36186cf006d0486266853d0a7e1b6c42a4115898a0c6a080c2b70f3503de84a87a120cd021682290670572399a041c3012195013649292ca8097372476281851f5d00d60018862800f43a48ec40038106001c6cf85b9099a1bcc0ec874f00064604b55864f0caa541c0258035009a15b42b78131010a3424aa283e92b0e07e426a408583b2020c00385b90de61d3c00191810c9e19546cf96ab2a0e012c01a95712a2206fc26a83e9293101362f4853f2c0a14f201ac0070de6020c0ec85b90e9e000c8c0864f0caa367cb559507009605ac26980450252068c0d284d503ba00d42b685e127be57847df804d2a8a037c25b404d8106460432a86f303b216e43a7864f1b3e5aaca83804b0b7e43a44298625053a020cb55950702b601341268e1502763f52026c0832d56541c75f850b04ea056c2dc829b0a163fd471e82cf0e561db40f88fa680970f04aa68d08806b001c04185b90006011426a96ab1b3e541c8c0874f03b217a44518d09093e0f040fc95448007001c0418d9f0b7213342eb804b0a7e14f436d80032a0e045c03a88548007020c2878101000e16e42df8d9f03b2175c2ed804b099a14fc36d853d2b1200d40018085009a0fc4ac5404d8b7e07642eb85db0006012c04180071b3e16e429e95890a1e0404266853f0db600d4042884b08560dbc3a782a50ab201341fa906901ee06a486480752b4103de0df89a307861a54291912b08f102166c38083000e16e429e84cd0a7e1b6c3a781010a1e0ebc09e86411bd2114402683ff07e20a5437581bf15c625240688d2b05de3ae413886e1047e07fc7888f3f0192094a026cde90c8204f46c3884b08760e7402681a9080a02141388461256102161ce843b0c8237a4228813d047a56440e881210fa1013622881bf12160fbc375823b127e1cc426f8ea8806b1bccab881b9037e164ca8393d32a7e0f6c1f883ef00de02dc46e8275044e38fc01a867501ed00d671282050c423afc129804d0d7200d4a76404b8006001c04181d90de6011409594db00964764425864f0cb6195423d847d2a9a086ca31404b83b2020c0038003034a214ca6d85b91b79000e00380830bae176c2dc874f03b2367c26683f907ee0fa41e08275009606ec0df836f0a7e14f4a8395710db656240ec843b0b7e020c28781150562000c1fa828f040a163414f8d870c4202143c782eb112e3c344718ea526963eea001c2b11b0e10ec3108d8913ce40cc10280031aca1c7ca76875303d504566c381d9087618842df850f2c820d6446e8e3f040a000c6b2871f0ea607ac08a94ec8097020c09580070b721d3c1e083e907f207646cf81f504c2012c8ec81bd0caa47b4ab882d5043e1eba025c1a329c60b4c9b28877064a4f4c038806f0096467401384292c2d07d60ec80830256001c2dc874f07820fa4ac383f903ea))) (q (ReplayFast.packedGroup 6 0x55f2119c6af236221a488b886f17a6314c14d92e0831f00d43308c8319d63024238818f189e44b4119418f87ae4cdc97688e116a60954671818d8796448204ec717000600d435e86610b7e049c93c80fd04a61abc8d888730ec2027416b82db075a05840c7818d005603048f786af236221a48a691dd10de1fdc4b38beb08ee1b2441985891232097412f84c3098254d40e842dba3de30c216bc6af236221bc3fb8871101219841eb88e1077247dc8f78c94813b1abc8d888730ec221a48a691dd10de1fdc43887f10fd200d435e927901fa13642df8475040a0b5c1d68161284e219c0c7818d0d16096c12f809d123207443b187650e821ef4057849085af1abc8d8887110121fa433091ef2bee47442a9409f8d5e46c443787f710e2202433095bd1226570cae3960f007e08bc251809e84a7198412991ef19310a5e1eb8f99077205b414b4253806a1af493c80fd0cc20814119887110d221cc3f487f1101247748a6876104a60eb40b08385031e0f0c6d6809723de144c1df936705da0a9404c83f51b11094e8f78c64846751741da83ad25062aba102c4750cc20f5c7cc92ed02b609540b78685097905be23a86610dd246c48cf932d10e1048651c91f114e502c628880b0822f1abc8d8886f0fee1ba43158349122502c6362946c815b1a74351811524f1027e0a1864880ab472cafb403994be28ecb148a548007000c2d4803911561c5c7454039800600e4a8985a90b621d3c04f84cd022e14fc29e83b727761b04215817510e221bc434882b222e472402a86af28260c3204fc74f01fa424c9dd817510de21a43ea911723920154b8c859500eb28340278a1e80ab28a41e38a16800700e4a8980fd016208142d485bf0b9601d445580030136143c26684db0a7e14f41db8cbb2dd61b042158261013e21c4439815b27b6573c0b7882b0ec201b409780a700aa02b4a368c1b144e083c65a40ad99fa3194307860b075a081c119818f031a02741294075816200e42e595130b5216fc4558003024e0edc266853f0a7a1b042158075206a198c04f815b27b605bc03680a7015a04840278a270c56504c14ad1c3251d04863318c1917ee18aca0986b1274e470c41583c3108e21848fb83bf052902b660e8c63109e09649418aee813f4764090847d00e2228203ac42b2a2603f4130887110de21a443987f11056445c3b091c9078606ec0df815b27b6573c056807500e60b5c357941305362f9451383ad031e027c9418a9c85af0f0c215843d004e089416b83c70a06427a16bcbe709365852130d45d072a46c201cc2d704c21c5c05882db00723a2a16dc26105ae02c419f803905b50cfe538817510d2445c01c831dabc628a216bc2610b521c5c16b88ab1d150b5e2d4826105ae22ac16dc2db27750c369bf829b14290b6e8ad817485af29c44668a1725c20f1c4558a2884c302c42d485bf0b960984455800301361c5c65d82d71b7a1984b7583b707420efca2e88710fd2202424d91d10a2619e43158aec85af4d048ca428587de0fa41f6871084c316a405885cb0b7e049c4558003076e09841ed81fd232a0b6c10e9035052a0f1c5588a27050a318a14acaa1183a3064142c09f0c56126c706421d850a09c410e83c7067e289c8d8862b10e22abcb1c8c2c843b08741d68500850b1c041d0945d10e221bc43487e9222e087491f833f05362abc8e88da0843b51744349117043907f617683bf03fa547c26b42618b520edc3808295232a098416d81ef0e02098416d8a7912ae0edc35783b5273a21c443788690fd21e0c88b829b04c20b6c53c86bd05090a6e91f928d144d0a1630181ed050a474458542958b521c0414d83bf05290a6e26686f323b20c3433a864f077e0a6a10ec21d0e0509861f883e9073a09c433b838f054503b635e84cd0b3603b4186859f071a265cab881fd04c20bb432a83ef063a0b5a1c6c0ed061a167cab882ed0caa4d92054c0ab2b5601bc054424b87aa4cdc1dd885309e900e61dc830311e245fc12583ef00724bb4a64865120c10c369a480ec834308f4a7640ed9096042407683f903410b6e571843f07f20e3214dc84b08fe0c3414d82da852b36f4ac68926834319dc0d041738f12511a058c5a9052a172c291851d0e2e18a42e585a909f6424c0b980b10a2d148ea8984cd0a7e14f436d84610c76048403993da8a3b16fc0934501876a2a4a1cac3ad067d02c635e86f3077214041818961016216442c986ab0dba17d430883948a0344ec1f49150852b16a4455851d052a1c5c3148e8b27761d5c0ba887110d2202488b95f709c728e49d4937e852b16c445580030d7a0edc14a86d92c321c444f3864b29550a561db84cd052a1e5c280863b02de05ac2308fff2962527214ac3b725062374266862907420fa41fb83f9052a148c29881a30a920b4c2718cbb2dd6126c33094a528b9138e3148537206a07ac27190248a6f517443491170a6d1526123831c8a6f14dca348dac8a6f4dfc8fc8707182d14c629f853d0d4648ec75c4523a3b206ec327847b08fa04aca42451d8b5222ac2df809b0e2e18a427d90930a2f4eec28b935502e9145e27d93bb27521984b8281748a031af4266859b1096167c4cb85008a27144c64c450ba562453c2024503893630b2058d13b0b22164c05844f78e4605d68d886b50d5e291a0b9d0930e06) (q (ReplayFast.packedGroup 6 0x1c0a1c6c165039a0f644b786d91b8200d4b904385870a16cc0b24389806a290a1c2c3850b7216cc2de838914d230546708cf906f2316c9974389809e16e42d9837928d2304c6038a13075a20321c2c5b90b6616f41c286830d0a0de45f1866307123384534847702c2497a1c4c04f23d6301a1c2c25b04b21acc2dc85b30b7a0e141c48b5f199a2efa1c4c6470d021a1402787032592301a1c2cae723d62b5a1bec0bb0192124a1a4c4cd22d647620aec71702b9081e10382df1b650cfe35786c32d190c360ae85bf024e28c216bc0030bd105765188c7d006a0c34a468c25075a31dc16b8ab7077e05742dd833e85af31f4334830d146200d4a468c25075a4e74438880902ba0c3463b83df0b764c2c16b8d40867f12741d2430d946231f463a830d184a0eb42c28c7a86370eb48b182591a420e244099696861b169c518803518fa3e641eb83b906064cdc2cb92f3165e2adc1da90cd0356446c3d642db827a3e6a0aec15d18fd0b5e63d862b18f10a7e08b944d13e9045e14f89e928a20f7c4f889f30cc2045c98585bb13d50a7ea3089ed07be49944f789f106c227ca136d0971f1641b48bb8f3e81ef011c07b828d11cd03de080840101ed00e6136803885370eb41d488de850b1d3490c4271ae162702133d0931b4a295a130c2671d91019603283a284bb03b450483c913c5083e6058ce9041e3142129d4d322fd092e2aa8c3483ef07dc50e423386c6283210ec08d10c9045e4f989e913de045c4f1420d898a595a0fec6d1233105d65298a3912fa291a001c5db000505663308678821b04a4086837502b105a620b861e80eb01d452340ff831e1432059c0ed142d0266203843280071c5c0598003082e026407f8e8b277605d443888690fd2445c4a3825c81ff03fc04cc0b30006105c04c8169277616843ab91ef1ad107de505804f147105ce04f8a2681db0f1c776409980061684059841701da05a404c8a5f14e21d5c51d847528d221fc3f485070905026620b8169031e3e648ab9123013105a653a8a3d04a629ca076c0030166056c2d0841707ae03b40fb818f02d225b44ff81730e0507de53a8a3d0d8e092a0c7c6c30d9e285a0b4ca5f10da29c204cc66106fa4d1c04c40ed877205a4212805481671c5c00185cb016616a40fb85bf024e00d4ac4853d0256087418d820d2a263ffc1db8417050a063c119818d0c5603b40f5933f24925b5a076c03503fa03b48ca81a304e20fdc1fc834107ea0b4a119cc63183a48fc8d28946843b05c490081150c9e51d2106c8ab197507de05985a90006172c2df81f7024e0834ac4853d2a26527c3608fff006a0edc0c78583006a0a141db826110d2445c8e4895703fa465410e420d882e5bac106826083ef02cc07fc8ab0b5102ce00185a1016603fc2d08fa9063607dc7d48417227208ca0fbc31b006a105c6338c2102c2198c0fb8af30536453441b8ccd03d50a6e20b82338fc6251a0fbc1612dca35e412c91190fc503fe2df8127082e07dcb2480ff0d5e46c41198871009e1fa44a38be081ff302407f8c4e846708cc613426d875a0ed455741f783ee33ac64382538d5e092e10691b083ef07dc3578253075a092c8e991b084a74e2443887e90b0a092e4a38c3083ef319464c8661075a083437e40b3800613fc2e585bf016600d409383032b9a4bcc1de834302d205b40d281f7053e00a2102c3bb04964852059c035000613fc2e580b3077254fc6de418fa47644a2090c5bf0b66049a009c82300250456010802708f6217a059c3b909fa212a058c3b926290276334866713a102664ee83b1140501964fb89cf074e272a02ad4c9250d00e663183a915dd000e38b80990006168402a8a7114ea00e42d984c514324eec37a83d700ca281405686b306c61aec93c86ab29b61b6c29e8a6d085602c2032d2f311c24cdc4ef8a6d0daa27ca02ac099000616842df8035024e1af42e684c524f2043404e811506363ea42df81270b6600d403283db00aa063436d853b086e0bc4a1c90a704da02cc34640558bd61b1431580550cd6081438184ab0ffd01563318c6700aa1c0a032c47503d604840c686db0a7610ac0c78161097e019461086c325ed01960278065040b4a0c579418f98ce2f6448a91fe831b5a0467f412188ea198c2f5862b02420584a949709184104862708c66822b13141298034813b00d46748c971a02307423a86630d9e02746318161078e4bda04ec3d711c24cdc9768cfb16c609540c640998e2e026400185a1013a297428c8a60813b026400184d90b7e027428785b302421abc8d8886f10d2445c10280ad0536225412e809f031e1b6c08a8636853719841eb936f08ee47bc51e86af236221bc3cc887110121fa43308a071436278424d891d06c60bec496825f92d2121a102c6af236221c440484c50a1e198426c86bd0a12081444a91ef147a027cafb8a6f0c521b6c83a92990c9a52e2102c20505ad09762718a3c831f0c34537409d81320484357818f0cc247bc04e418f947a4bd4518409da522295a04cc717013a000c01a85cd0b4216fc093818f04ba36ac35791b110d2453488b887110121fc43f48233075a126c8e895c304be02640f494bf26fd097e9418ad884671abc8d8887110121fc43f48bd318a608cc49080991645097626282538d7a0f5c97688e1052e194432d8415086a) (ReplayFast.packedGroup 6 0xd8464e8c6c8467030c63982330e2e0e22119cc6f18e21abc2878c6909c9030e1198b2d18de030c99b846e846731bc638824b0c521abc0619341156a2f741e5823327c5092e5ee824b1846013c637424b84962f748ff887f101238d41018ab484972e2c5ee897318dd08ce1da8a2e818700d451740b197de030c1258cad195632a40588233167502c633080b1186a12fc52040c381621c5c0614233a61e08ca125c24b016329041e68cad063a2cec5f783cb195232ac468937f016221ec560872319150f36654803507b24bb4b8b871704650c7652082ada66e00d2119c389116e3a5c65540ffab8221c2061c24b195902c61018035148101d638b80b104661bd403a85670a8e16fc53988bf118629d451e8661258a56f44388a6f0fd2202436d8dd30936251cafb891d08e2121c20c8633018617842e785e5070640141e68ef8816308cc25982ad01fe1b0c03a86b104661bd42b38547063a1b9c371835d0c56296c36d8dd3016227fc4078a10863b297c27b885a855b0ab403a80ff0d861ac411986f50ace151c381887d0fee1b9c371835d0c5629b436d8dd3016228144078a18855b01d498080ff846601d453884b301fe2972119c7170ace3a2c0fb82330e2e159c7458075258a21a488b9469063908ce38b8d6280eb159c03a8717149501d62b38a470d86151c03a8a490d5e08cc4e995150dc61b9c1ae833f0c5614dc24f83a12bda29144fd883d0dea1b6c27e42338ace291c52480750a8e1abc26d82ad0c524d0411989fa8a6f1acc3618cc880eb159c52386c30a8e283403a80ed266e4bf44fd453188aa116487a45238296138a28bc5cb0707176c2ef85d705ad098617f83828033006413045138032370216bc01905ad0d2600c834880070064001405580320152244c01909110a5e00c829682a700640a9431980320c62288c0191bbd143600c86e48a1300647b0450780325c4a281c01920c9140600c90da89eb0064a4e44e7803226d2271c0191ca9135600c9714895300648b543ed803213521eac01929690e3600c9484870f006488f42f780324452178c0190ded0b7600c87dc853700649114195803240620c0c0191f9d048e00c82f081ef00647df40a580323d5203cc019230500a600c802880c7006403c406180c23eb41c3406191023c4a02fd08f211101261ea90aa808b43742e090d880871af437886d925e24ddc2d2401b8cca0f2200cc01b05ba049c00d837f001a010c00c89908087566400d84e31316006c0068019803212a40248043008a127409183ec80bb127443540198302006438c4047893a427a00cc2dd006a017c02e80470086011403080630e2600641fd8197080610046f382d301ee54c49a082dd0536233c1da894e80330b7401a85bb00be0174021804500c2018cb3589d907720b7401a871300ba017c03085bb00c60114021966b13b2139c97982f7003202940c084a9032a1034adb82dd0036042c254805f00ba0184031857d2a6219dc8094195a2fa06062df801b024e0b7200dc01b03b2010c00d85b3008a06e4ac382dd071a0604024803500be0174030806307ae276426685450d460fbc1f4917e8037065400d80190086011438c89bb09ea05dcb3544f58e32065402180450b7a4a8a0cacdd5032a26ec38c419585ba017c02e803500c2018c27a819513b20ee48c597170e310b36a5282cc8953017403184a88637058418d44fd91fa45fa27dc2030069139e1f1972f269e484a271c6af236221cc392842f06c2260a091c12321e50b7645e82dd118a1984273815b09c622740b891431149138e27184e702b60b74462804311324c5ca2c81251126222c44783bf050d138e273815b05ba138c46244e785ba2314330805f00ba018403188990d9e139c7cc91571122222c35b8c5689eb0fcca6044e785ba369a271c3d707b6227414f812511310e362b3838c85bb22d4acc88ad008e010c271888f07ba12e433982d305ba222c16f826b26524432271c8b52b3222b4546889889c3488437e44db8d8652549bf44d791ca29aa261c305051909861309282898349c437d44bf875a49c4a2742c585fe0f1412d97090c56514c108815b0da620b408c8727058a070225ec3b510b112ae86f905d056e424215ecdf71bb20adc6e741158092045422140a18cce1ba494a887110d21fa43f89117228a49ec384870301420af4344883889471274691854280d31a140344491806a280a241c4ff10b90986212826088ff198435783ad260510560748415025911f634b8a2a88f70cb4355447586a204cc9d8443f806a0a7a21bc30f00691056295851f0225104e235938a880f38244f043ed922e38aa1eac5c121610f2612b82e326710ef6315841328a50ede3a087352e3602ba08dc0e706a6046a1d9c2bb09cd0ebe9b694ee80cb0ebc032428584860a121d2c165039b07341c4439d88d24f721c7c5d71ddd0e36022927c87130e34561838f186e0e749798388873b0e74659838f07b230da1d1c5bd0f650e366588a43076a290c658838f186e0594357838d0df50e76658838f186e290c01a839d04062b0a1cec39d167a2fc41e58a4318d60ed40b286c31d290e761c4838f266e30da1c7c379071e34e21cac3b310e10e3e6588bf102ca1ecc9878c9d167a32bc9a887f2871b21a488b8165039a2fc41c796c1071a042a1c7c1650d92))))) (q (q (q (ReplayFast.packedGroup 6 0x2784a18829f0ce2082a12aca73052a3a2c1dd834682eb29d452f866314e21b0c381887f101211c43f8848f085619e43158a6d2d36292435d862927764b5c35186db14aa0f5c390936f02b6277caa89431053d045e0ba809f022e29d453886c3277628644e38703291a1d3c533887d140a16e43fb882114a905d604f811714ea29c45248f6f14ce12cc9dd41178936198c12a811702ea097ca34887f10f620243918159258a18a49a089fb2896456450f425fa8d221fc43d88090e464b1488e89d30762411ca18911313f505d608b8255013e11c424d8663148e05d496283950e3221c443486290fd21fc440491170ac2121c33e841700ea097c4ee827912c61a24381425fa9ba09eca2d411784aa027c331825f0566045c24886b7014205942d08d9f04ce48a41d085092001045e12f82b313ba045c0b895cc822f095412f82b313ba22cc45784d9013e126c17282b5031e045c0b242e593ba099c381887f101257a40ac42b58b4216fc5148d1f0b5a52448c08a170436056c3278125034a4d9c14f42b384be131c12a86f309360ad435e82b30d561b043318703127221fc43d82e30e460a7c99b8a2907565ba434186fa822f045c9748386856b097c12a809f092244d4434911723ae294c6cf8718856701ac24f883c84bf501c12ac09f093629cc12a8a4b05660a5453996cd2d2a4c94434914d10de1e6443887e90cc619f4357847113c250c414f8a1b056a281c843836305f6097a15ac6af0de64cdc51696e52dd20bfc12c86912d3201ac0ad94b3249e295c1bd8a688567027c53986af0cc652f4afb42958d5e198c8d888710fd220242b0834b0cf1095604f8719013e095213dc42b091d095626c84b31d15045e33186cd1272475c43f880902b208f423887f1092602f4247842d00821fa42428e71128e1544180409f84aa22cc4578a71013e11c424d8663052a045c2de8a5304f61fb43f887eb23d21f94391881f108647cc33c867d14ba16bc0b285c30b8e1bf424383670aa2153413f81a084f719cc238848f086229ac36b827a852b0a542de8a52852b1ba42388663052a29ac41d8431091e1fbc3f591c3108646fc159867c852b1b5c337827b841620448f985bb14b9095604f82550ba6129212ec20b10e1095604f849b04aa097438b83a284bb1ba42df932510e20ad42dd91b684ab027c2da83a30b7a16ec52a82e914bd027e12e8c9d04aa097413d820d0db21c5c24d84a5013e4d3414f829514d509ee12e87170936095404f816514e2151c4bf827b14b90a5650b91750422415213dc5690ad60f7ca5596d50c963bbc279957c813f143c26c827b14ce229c04f8a6284f7131436c866304f6151c14a85eb0c561b14afb884710861fdc24586e30d5a1acc7308a05107a5a2c2374295873229b213dc471041a10ac13d8a6d264a51ec438427b8d8a0a5212ec717094a11c424d800d04f6106c172825d149d0b9646d90ff0a9e298a13dc00d0e2e129412a849b14e222bc4598a5302ca33dc2a6827b0dae19bc985820b269a0fc41f783f310e20a7c84490ab200e35c4a2382e51d8109ee5388a530dd211c424d866314d657448878431107618a43f690f30d761f9439192d529ba121c37e827b13b90a56331862b052a51b212ac2550a2e16aa1cac6632e0a4b1212ac39514e21c5c1ca849b094a291c37484710cc64b146ae887110d21fa4404881723ba121c33e825504f2025c16f816512a249d452e89dd14a619b4b6a83e905550e5624d84b5072a1ac438b97212c5a451c9698a5e896b126c25a839594921abcae19295072a291225ac49b0e2e1294b1690fd05aa15d48dc90c30db216dc26684092daa46449e984a90c9e196c1ec83f105560192250c18f0e050ad623886630fd21fc44048817090e49ec15a859c88df4d3408b43838706464221cd263028204cc908437b90f228f20aec15d149e42d438b8a5682bb295485a8a5706f6045c3398a530d5e0d848d88a5110e21b5c105815c86f7294c85a8a5714422954357849d087229342dd837b02b910e633091b128ce21c43478d3688330c2c02a43878a3212843318819108621a42e185c70cfa19e496284590282031c11e937c84bb097452a437b87be4c2c52a95c314a109765298361264a0e5452841c18bba000a0b9c6ed2cf1059e8ee914d2c0212d4b21400f801e546a067c1c10376033c05a40f59652059c5928b2701ea28fc590416781ea0a7c5948b2102ce0dea07acb29163a03d45928b27264a128443888692b86445c51386db28d22cac337820a81eb2c9c28788e90b7e097458f856703b2000c1c38b2301ea2c7436d8172870f0dec8f88b1c84bb2c9c1bd86610d5e46bc434911704ba4dfa1bdc717165503d626680f5053e12a401a416782ce475a12ecb090d620e1c591825d06f6289c315928d108e51cc58e437b870e2c8c12e837b078619bca558b2112a22ca21c3c37b09b21c5c8a3855c86f72cac20c825d16462cac58486c9224d09763588b2516120f0c12e85af16524c2c1bd425d96560e1c04d825c870f2cac3588b09099a2c7412e8663006a07ac94a887110de1fa49468a270db6346c1a483870936158421c841712e9106638085bf1b5a58b462f8b1c879b12ec2a5431d9d5a1672125c02f0f5101260248fd68467127491e87fe8187030c6398c7118de1c5c1c4823302ba) (ReplayFast.packedGroup 6 0x1c6c6a78d4700f6020403f8d0d1a0e033405a81b51a86046c69782cb0a6634cc6a880c7047a016a019c7c50fa6000468b803d00ae17ac22f82830456016c05f80cb1a1a34cca7994f505e209246a88d2f1a7a077c694400f8002345c2f58451089e114c2238d4b1a9235446a3815501b6104c0a995691a5e34f41168d28800b00c43e58d4f0002345c01e85ef0bda065c0cf8d191a1a039c01940019a9e06740008d45006217bc2f68d1d000a344c6a781b1034e343468c803b0176020407281790e36370a002cd1d0002351468185ed0bd603a4a69850f1a9e14940d881b3034e0e4429785351a9634346a18d191a8e114405d808101321f643e387bd0e8a107c6bb8d0f2a9613641588d331a5e45540898284800304a40028d4b001e34cc0008d490196015c68c8d4f033a06c40d98d1d1a1a350c2e08c8f1a1d00fe28792d4800b04a468c81e7005a05d468e84650296003c69980011a92032c02b8179007e0014040807f1a1a341c9d7822b243e112408f8d46807f05d468e803f02f2003c69980570766353c0d98d428003003c69984630002352c0e48d1d0c1206441158d19033606646a18d0d057602f404080af0e8a1f1c3b78779035e34bc1228241048e34f46948d51048604bca698d12839307242df80011a96052c7778d4c839300046a581c903cf52ec68941c9801e34cc06380011a9606140e484d90aee353a0e4c05703961d943a5941b1a3204a60d38d4e80271dc46a6400188c604a4000802d0056344c683814501b2018a000c0011aa211640078d33047a004c68e8279039100060098d1d001e34cc6818217000234bc0f38d4704aa09e411a825084f3010406380570bda17ac90e871f0ed21f5c219850f29a6344c12fc18522110956017825083cf102ca0f85f303cd0006117800083cf515c30d81e7233619720d7c5ef0bd606ba094c00f1a66004c68e806f00e608ac0948d51082634bc0008217889607266a3840b27aa353a0d7c215056e0ae46a181af1a1904a611580c700ae17bc22c80011a5e09141208d3d1a52081441887db0eda1d9c0f98437039100060638057000200fe12a8d0c800300fc2f785eb0572085439a87790e3e1d1400080ae8067020438d401388c6182406d81911a3208ac0a3800f1a6617bc2f5819b0332350c68680bd057635dc3a287790fb60854697824508ce34f41028d50801f17bc2f5800f08c603740198d3d002634740a3860905ba53d41158d511a5e04a46a58205105e1cd410b834d0336350a094c1290d7d004e00780331a7a004ca698d13030a097c6a58523229608ac1248d191a524f649e8824284bf003c0e18d4d0a8e000c1c04013801e00cc69e84630252352c00985bf070104a606e814b0a460b74a7a822b04923544697825f1a5100ce12780328027003c28781c3002609e422c8d5102520b7213cc54700ae5c040e9c0031a99004e2a3800f08c6004c13c850f00ae201c92b87730f921d9c1028d5104f6014c0e9427b9a2609e40e1827b00a2090c12840138a1e037402b81450a0e0b7403194f51a7a354411582491a5e34a412f8d4b0dc21164009820484f3003c06e8463030a344c0a285072a260b7469e84d909f235446a5820520d615920c2c18502f2341c4518d18801f35240ba8d1d0192003c6a584550b8209e428782950536344c0c281791a0e563468c429b80ae544c26c9252852b34746a48d4b0b821154064827b9a96347402b8d4d0006200cb80427984aa343401d94d31a2600b40ba8d1d1a92003c6a585c108aa03241ff8d3d00ae09e43b381cb006a4c5404d427980ae3cc43978d51046e09462fd8d2882834b546a3400f82ea34741ff8d3d1a92015c2f785ed029611940a08d5104a253cc14d8d0d01ae00ec683802b00fa09e48a5812d29a60384689884b001e13642bd42798a4a353a0a0c14b0192015c2f785ed047e115c13c8d290492018c84580d71a1a341c01d802b284601f40a083930e3509e611f802f0282452ca698d191a26090c9e8890884bf00bc2f5812f0282077c3ef42558362353a019c46301ba00ca0e6c4510399090e2f7831703e5084e128829a840b17ac370823f08b218d20e6c5ed09be107a0a0c5291a8e010402b812f089a507209cc0c9018e3524699824309c504be2f685eb0a1e14a46a3844d0865015e0e68d1d0266345c09c8d1301d204fc69e81411a96015c0978d030bda17aca69841527be143c26c84f91a8e54f46a241cd880234f409a8d1702eb06746a74159898a14fc2a285690879004636c850f022e16f49878035193a52240b2801111ea23e45ae8b59164a0eb41094011993a00d436c85bd02ca52241ef801117aa458462c4011839a00d42de801118260b14678401184b61bc436c937705f21984357847f075a5a641e291330d7a0044978815b1df5045e02a8a3481db0f6428640558936027c08b81750cc609548f88a5d1422013c51186f501da275c1dd8055040a0bb490a96dd21c10156508804f144609941dd829f23fe0ef443f8a5b07ae0c2c404866d072e01540ac8629299503b608b849b013e05d412a91f114ba2844238804f14461abc33191b125c221c443780ed0fd220243cc9337090e19f44ff827f04fa317212ac49b013e045c0ba866314e6298435792952522570c4388a5714de1fa440486db255a19f404b82df04aa)) (q (ReplayFast.packedGroup 6 0x5e6a480011a2e346407380171a1a020401940179a32005c03d807f2ade341a00bc0171a3a000468b80e7007a015c2f785ed0e3a1d9402995711a0d014e0bd918e802f003c6a580051a8a005c028c4f11a9900fe2f685eb06d1005e0028d45001e352c0aa84651a9e17442bf400f801e34740028d450002345c01e80570bde17b400b8d131a9a4fe427f8483285a346468380e1005601fc38e875500620472019c0051a8a000468b803d00ae17bc2f6871d0eaa123408e803f1a8d005e0028d450002345c00b8d4f0002345c071802d007a17bc2f688410eaa1c7403d959f1a0e01f403f8d0d03563462007cd4908aa03242e0800f1a26151c0028d450002345c019850f0a2a351c02884d92b1101460008d1701c6070ca7e8d4d0006042a019c0011a2e070c4208d4d0eba151c02b87e100065c02018c0051a8a000468b80178a1e14540a0400f9a92003c2a38016804717b42f585150865005e0e181d2801f1704004800f071100260028d45000f13fc6a640058bda00140038d4b08a2073420e841f1a2613646a680091a921204683885d1a3a000c2e0800fac5a0592004c005000e352c0e68d13001205346a68003248900260038d4b0bda0014228841f1a9a13640e68d130002345c2f593db1a32039c00480171a8e000c0074017a9c25054072400f800a001c6a581cd1a2617b4228841f09b235340048d1d0002345c9ed8d1901ce00c401e80570bde479422e83771a1a129c68389b3010203740bd871d0e3634cc3a1872b0e6e5bfc17089c0801317742524007800e352423480091a3a178caac4009800e3524004800b8baa3532004c0091a26001c6a4818508d2000468b800b1a7a055c9c9400b801e341c06080071a92000468b80091a26038c018800b088e351c8f28d0d0e723b4a007c007058e3522005c1850002345c01e805709d6232c69940078bda0014227841d0902341c9c78d4d09b2002c68e80d50bb25b742d180070ae9002e2f68005089e10742408d070012344c9c78d4d09b200c40008d1701c600f402b85ef0bda55c4686800b014e4f4c03d8d190e3a05e43b28e1c8017175c8dc4009800a015c68185ed02a200246a88453083a107c26c800b1a3a003c69e839d1a9212040648d0702224e6c6e989af00460074187833304ea029c6f08d291ab601bc36d82251a5d003e0048d51047e002c68e85ed000a114c20f84d9083a054401880011a2e00f42f78e8f02223464070839d1a9212044768d070e3a55c40408d0c801717b400280091aa2114c20f84d9083a2174683848128763522004c1510012002c6a485ed000a107c26c839c8017002c6a385ed000a002420e84811a0e55c42468d0c801717b40028009083e13640a88d0327ca374a004c46d02a217bc02c8053089e111c6a48d4705ba34cc0048d1d001e036c3bb80632ad21db469481f303e20c3c13a827d29f6341a004c46d00ae002468680d300661cd43b181d10b7e5c0a004c15105ba34cc23680011a2e002426a938b1a7a002c69740098bde17ac06c8d07051e34bc15c8271042900163e987cb0f7a1df43a08765000a3474004844500b2014c228844f08a6111c6a58d491aa2351c00b8d3304be344c01980d301b2343468389c105620ae453d8d2e8067000468b85ef0bd6054426a938b1a7a48c469740178012114c6a8844f1a9211446a58d4d0baa539a004c0051a3a1f2c3a987d30ee6000468b80091a96005c6898151006602dc06380c90272032c6998d491a5e346424484751a7900ce00b8d1300621f140048d4b0002345c01e805700b600cc699823b045e08f411a8d3d1a5e35446948ecf06661892019c0011a2e00f402b87c50062016c11580091a96005c68981510f7a138c6a480331a1a422c2368d512df208e46978d2905961d32019c0091a96005c6898151000a34743e7873b006212346a3803301ae341c4648d192792353200bc0310f8a001468e80091a961ef43b287cb0ea6000468b803d00ae17bc2f680e30e3601ec420850f00a2016c05280991a1a34cc03e8d0701ae005c69e848905e2352422f848d1a8d005e0008d17046e08c400b8d291a5e465c6a14051800a34743e287510fa61dcc0008d1700a2031c06080c91a66341c6a481850912040c69e830f0486410c69440a58002345c420850f007a015c02d80991a6602946a181a91a3205e488440a581a2000468b952101c6392c1a98d3d1a5e0b2c767874d1aa208e469440999a0608ec117823d046a34f46978d511a52535c0f085f92b3641fc19380a50d5500260028d1d0f8a1d440008d1700ae002468980e3020e137c21b8104801317ac0008d170f961f5c0728d4700621f140028d1d013234643a987410fa61f243b9803d00ae02ec036814f1a7a08146a880cb00b608dc118823b1a5234bc69981e10c36098c16482b10596350c6868e4b001202ba072c5151de1032e2f78051018e03046998d07066e24f413a81f11a5102ee01887cb0f8a001468e80991a321ef44008765017613640728d07010e35349e080cb01923522065c0870a8e347402b93c1000635242e080ca81cb00c43e587c5000a347404c80bb1a9a00142a3800300ae347406084d90f7a20043b280cb000a34742e095031a91032e2af81cb0a1e042a05dd3db1a3102663a980011a2e00f402b85ef0bda3b44073850f0a2a) (q (ReplayFast.packedGroup 6 0x21a48a696c5013e287200ec5bd03b2129436c83f3261601ac072803508020fec01981d5004200740ac810f0b56563c486406b88020fcc1fd803303b207540eb86bd01a21bc42de8e110db2192c03584c5059e4204a62406b8d7a557c8bf86a90a8a18c429f400b801603a2026c34f026a0f3a01dc361162900ce03581990336100c0268033032206740ec83fb0802041c169829f006a3e6407a871900ae4c2c67a80ab00763de41a68f8680772c440b0803b1c6502067168f75057e38ba01dcf791f023e44117803a80d706640cd8403009a0b4c019819d03aa041c14f803507f6100401f404d87f6066c0c8819d0806075c026874d01a24c2c98d8229060a249413780e529b60a94040404d8066066c0cc8191033a100c0ea81d729c601340318edf00d600d435e91f480d7090414380a900d60412054c0e529b65714040c0651b0901360cd8199080606740ec80772a661c62019c401009a00d41fd81d5006600fa01dc0bd076e0ea43c58272806706640cd840300660b4c1fd8191009a00d47cc819d03b2070c01d83490102015c98580a900fe02ae07a816116a62d441b08b5481530b4c7be8e2d1f1203d41d6823316a902067cb80351f320d24169807f01ea05845888b57009e2d4a01dc19b033a437c29c819b03320674a8190d48067013401a83fb010200cca8e945e80670204026803507f6067401d951322fe0cec3548032807702041fd819b009a00d40cc8191033a07642628033007602a4a92833a815300d408680a9060a4c2c38c40a9850e02a201dc1d503ae067404083fb009a00d42628033067a02ac9c584030332066c1878e7320f2428c81590e321ba00ec05e824a8157131403b856905224eaa019c2410e9a0fd4288803305210136026840101030fec0cd819d03aa428c85e808101ca00fe01f825281030c3c18994db1de90136089840107f6066c0cc819d0806075c7399079214642f401d80bd01020a1c3a6902b054a220c0178311124a0134072822921c6517c3d494c70a524372040c1d703aa100c0ce81910332066c1fd8113023239cc7cb80810802428c83c811b015637e208dd0bd04fe1e34481840705623bd4985830529b504667cc915709da24cc46382808227066c0cc819d08060b4c03f829e821b3e546fb8183217502862bc80a082170dd41b98062820f40e472d82b71cc5041612282410679040e127920281fb159c74740e980aa28f2073c6671331039601a80a481c738b47be40e184ca03841f9839a81c35b741a340d781ae433206dca33107e28f206bcf01062642ca068c1d90e31032e28b8718808b01147f840c982461012060c26526de4bb48929173241d02ee51483ab14e102de1e382ff0d9e057a052c05513f1026602a8a3a80ff414483c82b91ce501f60f78d24805b0094016407982c2059a02dc223210d01662b5810c80af00443d94053889614c2028c157071d00fe3538428806701c425b40318dda46ea016ca0914320eac4e64025804a0eb4b09402595260ed45ec4023831a33ea00bc24d002d004e60e83ad17ad002e02a81f6800b55c4002400989724fb2002c00500123db40058035073e0cc47c2813f06723dcc11b8da901820c3c009836d0f4e1d9c0e885bf05b5004e004839f006a001400583311f0a004c1f48f9480270d3c78481b11f3500260cf8008801f159c10d40099f360016002813107e6001600283fb001206c44fe4009800a0fdc00283fb002610441fc86ff2b7210dc8bb4005873e066401a830f001e001400482cb0509003e200839e800b00142008035000a0664011830f080600260ee800f0012060c8c390ba802f005c827402387f6001200bc24d1e920d448504005806a002c1cf8023066256e4002834d08210016011800b006a0e7c19c8017066256e411b832d1a160c3c01280132a2600b400283fd02860db43d187a50e6a1db415793a107f21bfc13e82bc805b534c0054025823206ec090813c804711e47db40179f4a05ec6e340139b2e05ec78e400f9b2e060c7a1400b83ca002c1fd817f0bfa060c6c5400b9d3a36a407e8097031605fc1fd81e48013365c6ec8da91bee45dc6f2400782ae15f2002c52b26ed0006000800b001e07046a640018002345c0048d1301c6002c6a5803105161d542f685ef0002345c0048d1301c6001c01e871d000a3514007846329e2341c03e86391a19002e009800b001d004e00780131b623432009c5ed0bde000468b80091a26038c003803d002e341c03e871d0eaa1d0c38d80131a8e003c02b88412a422704287842d056223ac11582091a5e08843a6801f1a52026411b8d33091234f2009c0050026351200bc0051a8a01440028d45001e388401093c1001d00260028d45001213e40a8839d001d002600780051a8a000468b8d4b006200246a6873d2a4e351c012844b004650b43e68d1d0eba3b4468c80030b46163c6a74007800a35140168d13000e00146a2800f005a344c0178d290056341c00b8d4b01b217ac19184630002345cac48e47081e17ec6a380791ece354428a8d3d0dc2261200bc0d908c6054427c8e4700c5003e0028d451a0617ac0078d4b08ca005c01683231a26054427c8dd30db615ea00bcd4f001e352c00b85c91a99005e00b800f1a9600146a28d4d09e24f246898575001e352c6a480011a2e143c290803f1a8d) (ReplayFast.packedGroup 6 0x327452e84a314d5044e08980f5053e001c5b183df023601740948b3f02a7143401a411b800e144c01a411396c61c5c0b28665053e513c43887e9244e2cd205bc6650f0e0f24b0d8cfa80bb294c093803500ba16fc08983e1027a04e405b4113969202dc66a805d02a2310c5688d831981017666a8c45075a01745a4811b10d245344a98c0080bb335404d85bf188a0eb44c48985056202dc6008153198255742dd86a10dae333c089811b108a21a48a6805d0cc21274701862d0ab6071c0e284e1047a53b49be825909b220cc0ad859882a73354622803506363334568405d8cc201720a6c007291104e6003936082271c8c0898cd4816f335466b8139188a0eb405b8c00827300d466a813910f61c8c9cf820315a104e666b950f266e2d2208dccd5075a044e9bd830c8183083c058405385de04e40299100800f1c5c36c87b30236001c36b80c114322854ade8a168183310c08d800702a6044c060814d077200d20a6c14d0dae05541da8c1921ce302a08dc00702a6044c0a6854f142e30741da811b10d247749918c431811055638690ca82a71a8c0a740c18db20032003cc430b4e0f6435186c10dae05340608c430e1a054c01a92ed0cb60ee420c9337060a379c36c86a102aa100400383751d8e08747a541558db24c54a69801682a7169c86f815325d60e5c14f836520ba12ac1a690c082a70e841dc83f7014a42cc17d86b7069a1bec43888251056296c3068a5c800f49dc00340c18e1a053436b80c114e229b42a78c431aa6297a0a8c3e525e600d2060c14d0dae1b6435086a307b2053c6218035266e0ee49768de7060a106432d80c1093a00cc2008f45095a40fa060c15b001a12740a8854f19f603046744151a1ba4034865905b16c243fc15f8189043a454c6b9414f87b24dba0a6c14d0db21c5c3d9414d829a1b5c36c86a307b24dbc0a7811915a22b3c35786610c562a3453e9663266e0e84545892b0df1053e0a686d70db2053c9cf83b510e21e0c0a9815502a22d1a0aac2ad029d054e0a983610299054e0a6814f273e21c43c183b50db205441568b4882a35604186414f8db2294c36b86d914a21b64507814d029e1b5414f414f8d5e1b643519663266e0e8494f8a0f014a21bc1b19692829b1b643518cd507b24dbc569814d17561acc34386d70db233446018cd50d8218ac33295c92ace521c1038b4a829b1b6435183d926de2b4c36b8cd11806335499b86d51695050e0a18bcc82970f2c07a40fb860e03ea0a1c143186230bc0a58a1d241221ec7b28c2f10f61c8c99a8b7b076a3334552414b985a050c61880f5079622a461741438286309c0a5930f01ea30bc0078bcd26d619846168c9d077a289a0a5c14b061a30b40a18c270b7630a42a7936b094a003487f414b8b7e026c50e4143985e30b435786610286476c1864143985e1abc98780f5021a1c5c61441418426119c169413f8b4216fc09381d9025504e622b845920bd04c63f3940f080904be235850a8257169c2d48567000504a628781290e3216fc093829e8253136438b89510749048e2b9857101ed047e2b382d70006125c0b492cc82332a8408e8aa30cc2044c54d8119152e003c8f78a9882332a8408e8aa323ae21ec3918118823b044c38b8a9a8227044c08f811d0059047e5518aa115c22a7a08ec11d152e047c54c8aa3154216e417b831907860e8438487890235047e5518aa123e22a5208ecaa31542047475a8a98823b143c4e68aa315422a5c8eb887b0e464cd408d8a87291a009208dd39d27122a7a089c11b153204741588112823b046c54c849d2cca202c54f411b939a2a843308c431526513c4398725023659942178a9e82372734550866118862a4ca278869152a11c42dd86e904b6149c1ef962a823319848d786af153d044e5508661022647bc551411394ee2a8438b8a9b153e1abc086d1b110e220243f88661093a519c8da868f12b101061a78f42807b010401e851a820f01cc7a540e39a120fa477940818102038a061c0550185041602a8a38820347cc52e40d783f2108434e942881a319848d788730e4a21c4404849d0b3a350427285c7047a11642a895ca812b0a6446c400f801e193c28b9180801f003c06885ad099a145c2f2912f06de14f410d9584801f145c06885ad09a6040403a9181001e035c04a816b071a00d2080c5ad099a44bc29e852d05ad035e2d6838281a3145c8c094912d5e19540d28e110016145ca4891810322193c2d683ed0256133401a84a90db6459416b88a301a2544c42840d18d7a4b744ae81fb104d033e73c85c11cfd02160808084818311dc21892a7296d02f633082cc80ff041c03f40ab8ce6471204fd0071c1637c40c4809e81531af423d409faa9e431202fc05f1f8d027600e809a80d71294adb40198032515200ec3f307f607640ea81c300d600d40728117003a027c2dc81970b4e02a451c8a3d147628cc89b8ae10b8a47bc06183a70a8e02740608a1c815300d408b80ab14ea02a4799939900b502ae8a08901103629748d98a7081535bbc7998a74814f0154519409f803a01ac01a840107e60fec0ec81d50016039418582f7021e169c06b401d80d6039401a83f307f600cc0ec840303ae16f4987930b1c220a7c3258657003a033c05a80a702b60aac04f8c432992169c500409f8132198435b80650df2)))) (q (q (ReplayFast.packedGroup 6 0x16ac0614009837a048c80b80e127da546435180cd03764c2c08e917f068605241ff875b2b3a00249774123800e4aba012d677004a5b9c0ab814a821b49dc21a93808083010438b805705be026408286610d5e03fc8d740c38e2e563c61540bf88063b1c29d80dd22d901060058719025a010420180c307e21064185812b00ea16cc16b842509921e5408740418246030c1f88419004204b418594c900820a7cae292a512e2032c28040418e32005c1588e9901860fc420c812d017e145c0868a5714c228f402084bb0d5e05648cf410d802e0ac4096810d04ae029c00b80c3021a099c09185cf0a2e3a641f88419025a02fc2a3840300c2057418691d71b6e22ea0aec6af02de0566714815b09d902fe52a80bf14e9048e06183f10832132418580170e32145c0918e99084a043e23e85050bee043a091c7190a2e030c1f887330831005e00580c30e32048c06582ed07fe0fc4a648419025a4dbc101935b09921a74351920f29b6490c2a080171436283c5089629141504b61f882f707e20c2c201812c8187032c061412da2b258cc0b893ef04d606dc74c812c818705640798509014e026432180c282230fc418596ed0222479c1018e9882b30dfc08b800f01d2029c0828d550185055e03e83ab14f1055624e81fd092a215a0a9c7170021054600e80f2823f068c3d98035035606a420288bb269a1a8c8bf93c9094a020a070c84b01e502de16895c4816b381405a409b8806038203cc5570749010603c804114e602dc27d8af080f329cc1568041808229cc6808c65075a16fc04d8385028600d467586bd183e517417f887110d201e43f48cb9023e3262020ca730b7e027453985171a020fcc201840107f603845788061076a485485d909b0322010460f414787563fea0a1c5bf001e049a094c81510ea3cb201fc147007d047601a80f2823747a43918b832345044e09380f381e6057204acdd7012a0cea086c05513a103ce005810d0226046c38b811701e6041208dc717022e29ac43c8a3682270f7c98585bb00aa28cc38b8117093a202c082410d87be1c5c08b8a71021a1274536930b0b76202c52f410d8862045c538854f0ff902fe51d962914bd02ee1b08a26810301540a140698166012c034915914b901a60348491009629c435b829f021a01a4248804b142e29c435b829f02ca1c5ca578a7280d3080c059404b816600d40258b630cc2080c07a80690e2e0594a2780bb10e101a658b80f516c62d946d686cf04d1012e059806902a2020463183df0e2e30740b283c5093a012c0e1823319d216ec25290d880970b7c01a83bf07be0544202811b06ea012c05f8009054a0ccc57140bf8e2e054401a86bd05be02fc1998e1b094a061c7d940bf8de2220c1528e111e9616ec386836b054206da040c0690166054437880350d7a0b7c1df83df0e2e0594089840506ea046c025849d023a02fc44182a51c2212947a58fb30b761c340be82a1010102fe0b283331c36061c05f411d8e2e05940598151093a0b7c01a811b077e0f7c2028009054a0ccc42580bf043a5772025c035077e0f7c16f8405010a0024152833315c60adc025411b877e0f7c20286f10d7a4c6c3a686d7193a4c2c152894b06d616ec9f68fdd036d044e03480b30e2e059401a81c3017f198424e85c7103e02ee40495e91a8101a601a80b304061c642df809b1b5a003c05d80bf18ca307c675825b075a0e2c0b08069239d02fe2df809b001e02ec33090d123de313a05dcd0118c63074674825b02c2213a059c0bb0e3201840598ac513ba02fc1ec800702a502fe03089dd15de19845408aaf097e046205dc71700c22774577866115022bc405d803911e62aba05dc06115e216fc0598ac513ba2a0401a8127027e0f5c1dc83d502322ba418291fc81670184577866113ba2a0401a80b3053a52345578705097e047457840b38c862bba030c0b700c20b8c14f4061817e02dc05d806107de0ffc0659077016629ca05fc0b70176044c1d080b7017619941dc8a73053e285c538818f237a1242030c0b7017609d438c85bf03b2046c1eb94c90966101474c935b053e29c452e812910fe21f443d878710121fec3919135092229cc12b88b3115e285c332818f0796366c16191c12c3619f405f820914d6115c1ea805d007e10e40304129aafe29ca08dc0b70176044e5398a1714e2516451440b7817602dc171811a816f02ec08980b702372d945b18b1707d61b3c8914113806a02ec1dc8dad07d21c6428b87b4816f09d405d8113016e1c6428b811b07e241c208dc11b1b5a42ea08dc0350606279488d90710f5a4db474c8103211502de01a8275076a00e460e8d0107ae1d3c7cc83cb23fe4bb4674815b10fe195c3c380b72c3633ec36d883f00b9044e05d81210e3102ee08d837902260b8c38b816504ea055436b80bb075204a442440bb86f2285c05d84d682ab046c1bc811304ae0b8c38b81650cca055450b80bb078a0c7413041558236044c38b8165075204a408d83790226095c171866504ea307442483c507ce098208dc11307be1c5c0b2811b00ba0b8c332859d108a1c8c0aa8a711452254489a8007148e1434248415585c619942ce88450e4647a413a932302aa250c6218ce882ab318c01c86fc8237059408d8c63145204a624e84bc82371b6412b82e302ca199428982f7006a) (q (ReplayFast.packedGroup 6 0x320c1d5820b10e24e72040cc9d009e198400380a7015a00e404040ad875a0eac4ee40a7934e0172027cce9192e029c67d871702ca244402e930f009e02ae04e8020814f325c674800718c61b5c3378c9d00ba082c4089169020100de6d68037009e34047d48023137230745b18c63137a496c383933f0422049412d82ff10fe21f4314862f0c5a058c3db87870f3e4d04160835b06aa12441738135062a0f3494d4037814e00dc5b28c6519fa002c02583ad11c900de0008dad00c200dc056826914d6101c055829e815b018407a8aaf144e02aeaf4933e814f36b460f8bd7006e09a450b409b8a2e001200bc203006a001c04e820307ae026c8ab80170b024f4c1a340a180aa036c186409d877e027204bc3db019101ae003800d01424c3c2de86d90e2e0b54378800100ae1af405393b5054218f40778029011a0f7c9858011012e1274035409780020c140408055053e274402080850756025a053c717001a16f416a83df0011028636c8409099a12a4000409d87760002034c0ab00d1019631580bc800300d4079800101ca0f04040800b07420bf42de83df017e327412d8065012e1984999890710e23374508409794e228641628a6c80cb33d40ad94e5247221d4a2e8a7114325c245364001813a0194000803501020394079804102a2025c08b800f0e2e358c999866110d2029c2028325015a028420340ad810203cc38b815100ea358c33080a7266621bc3cc82d7008202040a88d63080a0d7469881ed29b20a92053c3c307b64dc414f40a1a29a020412c947102e64dd204ec065006a03cc2d981170082025a032c03500ca039404083a701e600846b14097806a03cc2df8097013a00d41ef8151080a207400a409d806a358c04e80e50d6e00d40408a1b014e00d404e815107b6101401a80970b7e0c943128a3d094e1264862409d81ca1adc01a8081262e028401a8a0a812f00d407280f30b7a16e40a8808105fa025c53a809d080a0d742398a19078e1b3c056835706aa4b947ed9067026608bc1af409d87b6286414f86cf11a9025e35b8097013a0f6c50d80a789820a7a04ec09714c211dc35b82fd0b7e10141ae812926661e74434832123ba161c93a85a71fc641c406395d8812f384c98b8a10809f0184577401b87ae0f6c1ef83c3014e006c00596e70e32050c02780b3052601a435786fb10d247748a6842703d1013e1f883e9019641c200dc6bd07ae0f6c1f883c3013a1c6406583e9016e03440f593bb024e050c2068fa9012e006c08c8ab1009e2bba00dc66500c2095c9bf86c310fe21ec6cd8783226218a4315828919de289c0f686db0f02006a068c0d1093e018404083b5067d034608c8e090d9e050c1349649155102de05980ab0d5e0cfc970802c815702cc0f582e30232013c55840a787be0dfa048c2e3075203d2034caf305c62d9a031c0dd00c5016621f83d7053e4bcc18186bd291a0ee49768de729920c2c32886570126446c03481cf003a019c0908059011302242d495851a123a3cb38405987ae0a7c03483b92992379c976809300ce106426786bd0606065418580590ace04fca0184e7021d01a614f81270b7e019e003871880772c4c58c803b162d001e1ec8c43000e19cc09c933701a202ac03381ab016e0e84053400787b201a46f383b9000d01a6034843e800f310c38b8069087e4c140a680070b4a0242053c0351c22029c04c875700aa269c186409180d2065c2528b33053e0244adb406980d203461fc83ff008200d40038111262901a61ec80d1261601a2067c11b241502d602282bb019e3912034c2b101c201a40a682e30e2e00d405a805713be0d844ed40d181c21c5c07685bd00ae00d407280b501a10386070871701da1c5c02b866101ca03fca2340b58e2e0f9462182b1029e0eec8ab809b061205b420280b503ea169c27440e18e2e0384076c30307ca310c15883b9029a001c7cc89e5223616940d584e881c300d404c40d185620b8c059888913aa277c44286b301a1035e2d88422815b0f1c056409d813a0542066d48d052d026e1dd809a8187132c07d40ab87c602aa05fd30f00420efc21f4007800e03b2056c79f10fa1c1a010c3df003a007e2de8010802b431424e815280231b6438a86570c964c2c38b86f1002a007c010820d06ee0d1405f801123160e5c0568ec6817f002437886d90e2a192c32b8021098a14fc0788fdd01165634ad7832b0b01008626280e10ad6101415383352061007e38b8021002a002498581310db2546400f80870e2a19cc32a86570c964adc0df857f01e245ec93b80d70051008638b8009002a0e9400f965706ee16ac763401f8d52134426692fb1fb9005636c871526161c5c2ac8015019a008400f80f7074a02fc26680c30b4a431a061c6d90e2a19cc2ac80bf00120bd4b41851f037d02fe98586d90e2a156400a80cd0042007c07b80bf1b72151438b95130b56342406140bf8e2e0e9436c85ab017d03de17986d90de213140709657068a10f4230904d0d7a4ddc19787f481c315ac2b480f6819b002436c87150ce6156417a9683002a195495b80f703f213bc0c0810c801300240de930f27da33d40668405008204ac1cf40cd8e2e06f4004930f019a1bc467a93ed0db204749bb83291096038208ec717006a03862d380c2819b06eca898009037a4c3c9f687171096) (ReplayFast.packedGroup 6 0x42da00fc03f092e5c3c22e846b27fe1ec400f8f270519007e601806517fd00660048719002210040038001007e100c1878193032e4c2c014801927fe54cc2618227010a2c3a00cd09d216e41b40268f3e8023004438c802700324c2c00f80090e32001c02c80012bd21274010800d005601e42a78c470e3200849858cd10012075c2018059038608cc661808b058a0a945a583f5097100ae87f910b08d65c3a00fc719000e0004af48059183200840aa8c0280331c6400380590022009c24e80010012070c20185bb004200cc0cb801f046600c40618018804f0eb438c800700b224dc43987250012070c9b585c68023016400481c3093a004462a893680231c6400380590012004424e80270056007400f402b800e16ec00e930b188e289c3158154804f1c64003802d0752056c02c8009038608cc56e819726162bac55e862b2e125744541969f15a5004638c800700b20024008930b003a003424e802700560ea4569854f19ee2af2015ca27188e007c218854f022a43da013c719000e01641d680ba80231c6400380590012070c2de85bb093a004400f83a904662b7200fcc4710163142008c719000e016424e8009038619841d683b5019e2aa2004c0090962007a004c067003e000402c80110e324fa41ef849d001206f4ab88027094a0422013d4d3065a010a008c719004e00a401584a5002100ae000934d0dae1b6435183dd2aaa3d2ca69807306ea45fc1fc94ce8053127402c4011804e1c6402c8001003e0044014804900560fa41fc930b008a017c05a803b069a41548e382270086041a015c083009200041ef81bf261610140228305005e534c04a802a805f0f7c98580ab1a6a00b401c936d229e0d3445c81891b9900a600887190002007c9e4805b00560254b0f4011804e1c6402c8001003e0fbc1b983f706ea0ffc00893c9001a01440158043010e1aa418393f1009d004602f8083016a024407a83ad150600447a540278e3201640d1957100aa009c10e83df261622ecb42849d06b2027c014402b909a0a8a014c40503c6011402f903f02320b8c01d402780aa007c38c9571034601649a683dd0db2009c014802b023e1294023402b8e3255c49a683dd0db21b5c00680270052016424e800106e60ffc6c4802b106a129442680828057000435e91ac8053016424e82cb080a129404f402780b21c6424e934d0db2003436b86a30ce60f741588055003e55c40d1808d0de21c040ad8001061e0e841fb83f900ae023c1fa834101d6227c32e865f0052009c10c8443094a04dc02f80450876012411d81ad005600bc314863b0cf21114422872d0dbe53b489887c32bb60f42017c02b00a60182015c02f00563712030c23b0e5a1b7ca7687ab1eba0dc4030402987ea5bc403a802880af068c09b82b100020c3c252805f008a012481f83d32ac645c202ac7192ae2068c02c809d07be02ac985849d001a015425c82ed2ae9015604e821d1176020c1528405106a213200fc05500ae55c400f405780ce035c02a80350d7a01fc38c86f1063d007e00f806b0e31007e02a807f00b23b1c38c959507be007c0df92452ae5015602c805700aa04f4863405780b6015638c805700d6001c25295b71daa01541d6936a80ff01fc1cf813d07d200140de407f810201fc38c83df001216f4a699571036d022604e801b2bad02066b081e500ff04f40624075895e16aa030ce0704fa40b202ed11728f247fc07a4047808e00b202dc2d50e31016602b871880ab1274b5b404fa4d213d2005c49d00ad000e00b805500b20764005805d007a16fc1e184190616010401a81270d7a379c97692f300b619440018089006a1af42df81270ace04fc92196bc8007010401a830503b2068c8b282d700060ebc274400b8b7e0f0c0058041006a0f54093400b87ee002c00bc3b9009d002e0ec83c3000e10140308017060600d40054017802e015474c85170786532402e85bf000e0e5c03a86db024e002a03ac657298e188c16e85e9014622ea030c3c300aa1014a64935a80bb04840204055a66e013e01a80418016001c07987170132198464e930f053e0154ac7810514160ef451b400b801603cc0278f9902b65234050400b80161c6402783030b66007403a82d7266e0ee41eb805b053e01044f2918b08321a84202911b0cb640dc08580d300fd016e1eb8512809f000400380e901320294027933310d2445c250404f8002001c02e806100b6013c04c4061802e000202ec001000e1c640008007014a02640078017076219844eb91ef00b5013e05283b1074200040038017019627744ea92f50a12275a01ec00f028612cc0794031800e030400a80b10d621c5cb1684e50749005602780072502020400a8c4f19c600c402e811302aa254431480b11906039c41d841704b21ee456d4031802a4c3c03080ab15b5007e04e801e802b2d6c040804f0b7e12742528031261e16f401e80150ab60274059403da61e018400383a1004200e44ee4031893a198402e84bb134e11dc8ed811b019e1a0434187ed0ff2206c422803d0062123c1be85c30b3a350413b91b5089610c42a88323034102060278661000e1b5c3378c9d00ba020405389a7074200049418ccd29324b54a6340a78cde1b5c0278007189e029c1d68a5c814f320c330825d0df9020633786d7009e001c0408c4f15b6))) (q (ReplayFast.packedGroup 5 0x16fc09380090002000c07e85b3000e064416b84972a26131428b94db0d7a4b340d281a3028a003c38b800b0dea193432c869f0d4e221c29d8011001a116c06e9455080a0b642068333004a012c03485ff0c5202f2008c6590c9a1bd400086bd0006145c38b83a106720fe404e85ff05b234ec26e862900960b34034400d82064fea005c001000616cc00394db2a2606440d280fd05ae145c35e92cd08c600344518009092e0c3c0d1800f01d6056c38b8425019a05dcb6f80930cbe17cc336800b219e00441ff82d9006e009431580128017000400194db061e145c38b83a107f20b6401b801300ca002a009ca2700464e2443888691012453433e8013023201746d1401385c6576c58a40118002000c07e85b3000e064416b851729b61af4a8992cd08c606940a28405012e0eba006c4c50db648dca7780a908090026000800301fa16cc003819105ae145ca6d86bd2a264b3423181a503460514007864b0ca6195c45192ed0c7a002400885ff001a507c7ff94b280230ce410080630809003600084970a2e1c5c2ff862905ba23740a0812f055200dc1d080bd001701a403e907680131af41998373246e46b2003c001000603f401a800103b216cc16b853d274a5cb40df83e907de4a8400d40038002076400085170006358400581e48007000c00085170242147400381a30352143c01a830f007a002431e800d1c623424779821f07f21bbc02680f8801b0234a08809d0a06228c085856d05ad001e000803d024200d4004800d0006004404383370c7a4ed4277809d000d00460068001024200d428b80891ac1003600085171a12005c000803d0a2e07949da863d02b61d64684851d024200d41fc80e3013a0fa41fb80f901720aec27786ef00f6024c11d80af0e8a1d1c3d3879305d60034169890f0d1a152403b8241087a11041a085e11ffd003611d8035061e000428b87171b5a01a407a86af028e0bfc09d836c8013000428b80090bce174c06c8850801300040ed80090002145c0f28d09006a1474187850f07f2038c1fb80f901be1bbc0d1804d1c610026000851701aa00246b0800b800200d40908088801301c4037806d275e03540008087006a048401e80030c7a4ed427783e9000f0fbc28140038002145c00b83d7000607fa000c00907f600041f98008800300240198719000200542dd80090016001c20084a5218a3d6c86c90ab069e004a000c009003a0024008840308021c640038001061e0164380800d007e00642a790991e8242e4837834f22ee04d48b88f8d0f46064c3ba8e6905760f4a00cc0090e3200442008007000200fc201830f00b2006400f849d04da) (q (ReplayFast.packedGroup 1 0x409081bc8013076400040038002076400081210002145c003839f000600d428e86bd001206e4a898567259a257c16b4009800e026c00040078002) (ReplayFast.packedGroup 0 0x82000428b8007000a000c1f48009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37503 : (runProg 6 (evenMask 217) (s37503,get4 s37503 0) p37503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h39 h46 h47 h56 h64 h78 h79 h91 h96 h102 h103 h114 h124 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u55 := (R u56 (R u53 (R u39 Z2809 39) 53) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s37503 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,Z7472,(R u1 Z4 1)⟩,⟨(R u114 Z905 114),(R Z4792 u78 78),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5478 u91 91) u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6861,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u1 Z186 1),Z3885,Z7665,(R u1 Z186 1)⟩,⟨Z1093,(R Z5070 u124 124),Z1093,Z1093⟩,⟨Z1937,(R Z5680 u102 102),Z1937,Z1937⟩,⟨(R u57 Z2914 57),Z7038,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z459,(R Z4242 u124 124),Z7835,Z459⟩,⟨(R u57 Z1250 57),Z5203,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2181,(R (R Z5872 u124 124) u126 126),Z2181,Z2181⟩,⟨Z3211,(R (R Z7167 u46 46) u47 47),Z3211,Z3211⟩⟩,⟨⟨Z658,Z4603,Z658,Z658⟩,⟨Z1461,Z5333,Z1461,Z1461⟩,⟨Z2295,Z6737,Z2295,Z2295⟩,⟨Z3530,(R Z7340 u47 47),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R Z7518 u46 46),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R Z4817 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1738 u50 50),(R (R Z5508 u91 91) u126 126),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2660 u113 113),(R Z6897 u46 46),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z249,(R Z4010 u78 78),(R Z7701 u46 46),Z249⟩,⟨Z1121,(R (R Z5100 u91 91) u126 126),Z1121,Z1121⟩,⟨(R u56 Z2044 56),(R Z5758 u124 124),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2937 121),Z7066,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4314 u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1311,Z5226,Z1311,Z1311⟩,⟨Z2220,Z6329,Z2220,Z2220⟩,⟨Z3325,Z7209,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z741 79),(R Z4641 u126 126),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1500,Z5381,Z1500,Z1500⟩,⟨Z2375,Z6768,Z2375,Z2375⟩,⟨Z3579,Z7402,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R Z7584 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R Z4860 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1816 u103 103),Z5552,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2725 53),Z6941,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4046 u78 78),Z7748,(R u4 Z345 4)⟩,⟨(R Z1151 u55 55),Z5149,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u57 Z2100 57),(R Z5793 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2999,Z7089,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z564 4),Z4388,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1338,(R Z5275 u126 126),Z1338,Z1338⟩,⟨Z2239,(R Z6519 u46 46),Z2239,Z2239⟩,⟨Z3382,Z7252,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z757 79),(R Z4726 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5409 u124 124),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2472,Z6794,Z2472,Z2472⟩,⟨Z3610,Z7428,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,Z7633,(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R Z4882 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),Z5580,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6978 u46 46),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨Z387,Z4186,(R Z7792 u46 46),Z387⟩,⟨Z1183,Z5173,Z1183,Z1183⟩,⟨(R Z2157 u46 46),Z5822,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3072,Z7126,Z3072,Z3072⟩⟩,⟨⟨Z609,(R (R Z4502 u102 102) u124 124),Z609,Z609⟩,⟨Z1397,(R Z5305 u126 126),Z1397,Z1397⟩,⟨Z2266,Z6716,Z2266,Z2266⟩,⟨Z3456,Z7294,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R Z4767 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u79 Z1593 79),(R (R Z5446 u91 91) u102 102),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u128 Z2497 128),Z6833,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3651,Z7448,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,Z7477,(R u1 Z12 1)⟩,⟨Z922,(R (R Z4799 u78 78) u91 91),Z922,Z922⟩,⟨Z1680,(R (R Z5485 u91 91) u124 124),Z1680,Z1680⟩,⟨Z2623,(R Z6870 u46 46),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z207 65),(R Z3979 u78 78),(R Z7675 u47 47),(R u65 Z207 65)⟩,⟨Z1099,Z5074,Z1099,Z1099⟩,⟨(R Z1949 u46 46),(R Z5688 u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2920 57),Z7047,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z466,(R Z4266 u102 102),(R Z7844 u46 46),Z466⟩,⟨(R u121 Z1279 121),(R Z5208 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,Z6005,Z2186,Z2186⟩,⟨(R (R (R Z3235 u47 47) u55 55) u64 64),(R Z7184 u46 46),(R (R (R Z3235 u47 47) u55 55) u64 64),(R (R (R Z3235 u47 47) u55 55) u64 64)⟩⟩,⟨⟨Z666,(R Z4611 u124 124),Z666,Z666⟩,⟨Z1472,Z5339,Z1472,Z1472⟩,⟨(R Z2320 u46 46),Z6742,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3543,Z7353,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z7533,(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R (R Z4823 u78 78) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1760 u102 102),(R Z5525 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2666,Z6911,Z2666,Z2666⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4024 u78 78),(R Z7719 u46 46),(R (R Z279 u78 78) u102 102)⟩,⟨Z1125,Z5107,Z1125,Z1125⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5765 u124 124),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2944 121),Z7072,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4335 u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1317,(R Z5233 u126 126),Z1317,Z1317⟩,⟨Z2224,Z6361,Z2224,Z2224⟩,⟨Z3341,Z7221,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z745 79),(R Z4664 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1508,(R Z5387 u124 124),Z1508,Z1508⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z6775 u46 46),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3585,Z7409,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R Z7593 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4866 u78 78) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),Z5558,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u53 Z2736 53) u55 55),Z6946,(R (R u53 Z2736 53) u55 55),(R (R u53 Z2736 53) u55 55)⟩⟩,⟨⟨(R u4 Z352 4),Z4126,(R Z7759 u46 46),(R u4 Z352 4)⟩,⟨Z1160,Z5156,Z1160,Z1160⟩,⟨(R u121 Z2117 121),(R Z5799 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3003 57),(R Z7103 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4413 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1343,(R Z5282 u124 124),Z1343,Z1343⟩,⟨Z2243,Z6545,Z2243,Z2243⟩,⟨Z3412,(R Z7261 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4732 u126 126),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1568,(R Z5416 u124 124),Z1568,Z1568⟩,⟨Z2481,Z6808,Z2481,Z2481⟩,⟨Z3625,Z7432,Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3873,Z7644,(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R Z4888 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),(R Z5663 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),Z6996,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4197,Z7801,(R u65 Z415 65)⟩,⟨(R u56 Z1198 56),(R Z5184 u124 124),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2164,(R (R Z5835 u124 124) u126 126),Z2164,Z2164⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7132,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4512 u102 102),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1409,(R Z5313 u91 91),Z1409,Z1409⟩,⟨Z2270,Z6721,Z2270,Z2270⟩,⟨Z3472,Z7298,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z851 65),(R Z4775 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R (R Z5452 u91 91) u102 102) u126 126),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2502,Z6840,Z2502,Z2502⟩,⟨Z3675,Z7454,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R (R Z7483 u46 46) u47 47),(R u65 Z20 65)⟩,⟨Z935,(R (R Z4805 u78 78) u91 91),Z935,Z935⟩,⟨(R u65 Z1698 65),(R (R Z5491 u91 91) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,(R (R Z6878 u46 46) u47 47),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z214 65),(R Z3986 u78 78),(R (R Z7682 u46 46) u47 47),(R u65 Z214 65)⟩,⟨Z1103,Z5087,Z1103,Z1103⟩,⟨(R (R u39 Z2000 39) u55 55),(R (R Z5699 u102 102) u124 124),(R (R u39 Z2000 39) u55 55),(R (R u39 Z2000 39) u55 55)⟩,⟨(R u57 Z2927 57),Z7055,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4286,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1299,(R Z5214 u91 91),Z1299,Z1299⟩,⟨Z2191,Z6109,Z2191,Z2191⟩,⟨(R u128 Z3246 128),Z7192,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4616 u126 126),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1479,(R Z5358 u102 102),Z1479,Z1479⟩,⟨Z2328,Z6749,Z2328,Z2328⟩,⟨Z3548,(R Z7359 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3794,(R Z7562 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4840 u78 78) u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u39 Z1782 39),(R Z5531 u102 102),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u56 Z2683 56),Z6923,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z310,(R (R Z4038 u78 78) u124 124),(R Z7724 u47 47),Z310⟩,⟨Z1129,(R Z5113 u126 126),Z1129,Z1129⟩,⟨Z2083,(R Z5772 u126 126),Z2083,Z2083⟩,⟨(R u57 Z2949 57),Z7077,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4362 u91 91) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1326,(R Z5250 u102 102),Z1326,Z1326⟩,⟨Z2230,Z6425,Z2230,Z2230⟩,⟨Z3355,Z7228,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z749 79),(R Z4699 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1518,Z5392,Z1518,Z1518⟩,⟨(R u79 Z2431 79),Z6781,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3593,Z7414,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,(R Z7602 u47 47),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R Z4871 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),(R Z5564 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z6961,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4142 u102 102),(R Z7766 u47 47),(R u68 Z366 68)⟩,⟨Z1172,(R Z5162 u124 124),Z1172,Z1172⟩,⟨(R u121 Z2125 121),(R Z5809 u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),Z7112,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4418,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1349,Z5287,Z1349,Z1349⟩,⟨Z2249,Z6561,Z2249,Z2249⟩,⟨Z3420,Z7272,Z3420,Z3420⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4756 u78 78) u102 102),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5422 u91 91),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2487,Z6819,Z2487,Z2487⟩,⟨Z3637,Z7438,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3877,(R Z7648 u46 46),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 (R u39 Z1874 39) 53),(R (R Z5670 u102 102) u126 126),(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨(R u117 Z2845 117),(R Z7005 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4218,Z7818,(R u65 Z424 65)⟩,⟨(R u96 Z1216 96),(R Z5191 u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2173,(R Z5845 u126 126),Z2173,Z2173⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7139,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4570,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1420 u32 32),(R Z5320 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2279,(R Z6727 u46 46),Z2279,Z2279⟩,⟨Z3493,Z7305,Z3493,Z3493⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4781 u78 78) u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5466 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u114 Z2597 114),(R Z6845 u47 47),(R u114 Z2597 114),(R u114 Z2597 114)⟩,⟨Z3684,(R Z7458 u47 47),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7502,(R u65 Z24 65)⟩,⟨Z944,(R (R (R Z4811 u78 78) u91 91) u126 126),Z944,Z944⟩,⟨Z1723,(R (R Z5501 u91 91) u126 126),Z1723,Z1723⟩,⟨Z2648,Z6890,Z2648,Z2648⟩⟩,⟨⟨Z237,(R (R Z3992 u78 78) u91 91),Z7692,Z237⟩,⟨Z1114,(R Z5094 u91 91),Z1114,Z1114⟩,⟨(R u39 Z2032 39),(R (R Z5706 u102 102) u124 124),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u121 Z2931 121),Z7059,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z493,(R Z4302 u124 124),Z493,Z493⟩,⟨Z1303,(R (R Z5220 u91 91) u126 126),Z1303,Z1303⟩,⟨(R Z2212 u47 47),Z6253,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),Z7196,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩⟩,⟨⟨(R u79 Z736 79),Z4629,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1496,Z5375,Z1496,Z1496⟩,⟨Z2344,Z6762,Z2344,Z2344⟩,⟨Z3566,(R Z7384 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R Z7575 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4846 u78 78) u102 102) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1805,(R Z5548 u124 124),Z1805,Z1805⟩,⟨(R u114 Z2696 114),Z6935,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4042 u78 78) u126 126),Z7736,(R u4 Z335 4)⟩,⟨Z1135,(R Z5130 u102 102),Z1135,Z1135⟩,⟨(R u57 Z2093 57),(R Z5787 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2956 57),Z7083,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4366 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1331,(R Z5257 u102 102),Z1331,Z1331⟩,⟨Z2235,Z6471,Z2235,Z2235⟩,⟨Z3373,Z7243,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4721 u124 124) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u96 Z1527 96),Z5398,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u79 Z2440 79),Z6787,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3602,Z7421,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3858,(R Z7623 u46 46),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R Z4876 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),(R Z5570 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z6967 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4169,(R Z7784 u47 47),(R u68 Z373 68)⟩,⟨Z1179,Z5167,Z1179,Z1179⟩,⟨Z2136,(R Z5816 u126 126),Z2136,Z2136⟩,⟨(R u121 Z3037 121),Z7122,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z595,(R Z4482 u102 102),Z595,Z595⟩,⟨Z1365,Z5293,Z1365,Z1365⟩,⟨Z2258,(R Z6589 u47 47),Z2258,Z2258⟩,⟨Z3427,(R Z7279 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4761 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 Z1583 96),(R (R Z5429 u91 91) u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2493,(R Z6825 u46 46),Z2493,Z2493⟩,⟨Z3644,Z7442,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3881,(R Z7657 u47 47),(R u68 Z174 68)⟩,⟨Z1079,Z5059,Z1079,Z1079⟩,⟨(R u53 (R u39 Z1887 39) 53),(R Z5675 u102 102),(R u53 (R u39 Z1887 39) 53),(R u53 (R u39 Z1887 39) 53)⟩,⟨(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z7024 u47 47),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4227,Z7825,(R u65 Z431 65)⟩,⟨Z1235,(R Z5196 u102 102),Z1235,Z1235⟩,⟨Z2177,(R Z5852 u126 126),Z2177,Z2177⟩,⟨(R Z3180 u64 64),(R Z7159 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z653,Z4586,Z653,Z653⟩,⟨Z1447,(R Z5326 u91 91),Z1447,Z1447⟩,⟨(R Z2291 u124 124),Z6733,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3501,(R Z7329 u47 47),Z3501,Z3501⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4787 u78 78) u102 102),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5472 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u114 Z2601 114),(R Z6853 u47 47),(R u114 Z2601 114),(R u114 Z2601 114)⟩,⟨Z3718,Z7463,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,Z7474,(R u1 Z5 1)⟩,⟨(R u114 Z908 114),(R (R Z4796 u78 78) u124 124),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5479 u91 91) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6863,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u1 Z187 1),Z3886,Z7667,(R u1 Z187 1)⟩,⟨Z1095,(R Z5071 u126 126),Z1095,Z1095⟩,⟨(R Z1945 u46 46),(R (R Z5684 u102 102) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2916 57),Z7041,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z461,(R Z4246 u126 126),(R (R Z7837 u46 46) u47 47),Z461⟩,⟨(R u121 Z1268 121),(R Z5205 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2183,Z5914,Z2183,Z2183⟩,⟨(R (R (R Z3232 u47 47) u55 55) u64 64),(R Z7168 u46 46),(R (R (R Z3232 u47 47) u55 55) u64 64),(R (R (R Z3232 u47 47) u55 55) u64 64)⟩⟩,⟨⟨Z660,Z4604,Z660,Z660⟩,⟨Z1469,Z5335,Z1469,Z1469⟩,⟨(R (R Z2316 u46 46) u47 47),Z6738,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3531,Z7343,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7520,(R u65 Z31 65)⟩,⟨Z966,(R Z4818 u78 78),Z966,Z966⟩,⟨(R u114 Z1741 114),(R Z5522 u102 102),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R Z2661 u113 113),Z6902,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z250,(R Z4011 u78 78),(R Z7702 u47 47),Z250⟩,⟨Z1122,(R Z5101 u91 91),Z1122,Z1122⟩,⟨(R u56 Z2046 56),(R Z5759 u126 126),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2938 121),Z7069,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4322 u91 91) u102 102),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1312,Z5227,Z1312,Z1312⟩,⟨Z2221,(R Z6333 u46 46),Z2221,Z2221⟩,⟨Z3331,Z7216,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z742 79),(R Z4643 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1505,Z5382,Z1505,Z1505⟩,⟨(R (R Z2396 u78 78) u102 102),Z6769,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3581,Z7405,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,Z7586,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4861 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1817 u103 103),Z5554,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2731 53),(R Z6942 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4047 u78 78),(R Z7755 u46 46),(R u4 Z346 4)⟩,⟨(R Z1153 u55 55),Z5150,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u57 Z2102 57),(R Z5794 u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3000 57),Z7093,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4390,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1339,Z5276,Z1339,Z1339⟩,⟨Z2240,Z6533,Z2240,Z2240⟩,⟨Z3384,(R Z7253 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z758,(R Z4727 u124 124),Z758,Z758⟩,⟨Z1553,(R Z5410 u126 126),Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6795,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3611,Z7429,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3864,(R Z7639 u46 46),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R Z4884 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),(R (R Z5584 u124 124) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z6979 u47 47),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4190,(R Z7794 u47 47),(R u1 Z389 1)⟩,⟨(R u56 Z1186 56),(R Z5175 u124 124),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2159 u46 46),(R Z5829 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3073 u64 64),Z7128,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4506 u102 102) u126 126),Z618,Z618⟩,⟨Z1398,(R (R Z5310 u124 124) u126 126),Z1398,Z1398⟩,⟨Z2267,Z6718,Z2267,Z2267⟩,⟨Z3469,Z7295,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4769 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,(R (R Z5447 u91 91) u102 102),Z1594,Z1594⟩,⟨Z2498,Z6834,Z2498,Z2498⟩,⟨Z3671,(R Z7449 u46 46),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R Z7479 u46 46),(R u1 Z13 1)⟩,⟨Z926,(R (R (R Z4801 u78 78) u91 91) u102 102),Z926,Z926⟩,⟨(R u65 Z1689 65),(R (R Z5486 u91 91) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u55 55),(R Z6871 u47 47),(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3980 u78 78),Z7676,(R u65 Z208 65)⟩,⟨Z1100,Z5079,Z1100,Z1100⟩,⟨(R u39 Z1978 39),(R (R Z5690 u102 102) u124 124),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u57 Z2921 57),(R Z7049 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z476,Z4274,(R Z7846 u47 47),Z476⟩,⟨(R u121 Z1280 121),(R (R Z5210 u91 91) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,(R Z6016 u46 46),Z2187,Z2187⟩,⟨(R u128 Z3242 128),Z7189,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z669,(R Z4612 u124 124),Z669,Z669⟩,⟨Z1473,(R Z5353 u102 102),Z1473,Z1473⟩,⟨Z2322,(R Z6744 u46 46),Z2322,Z2322⟩,⟨Z3545,Z7356,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R Z7536 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R Z4824 u78 78) u126 126),Z970,Z970⟩,⟨Z1765,(R Z5527 u102 102),Z1765,Z1765⟩,⟨(R u56 Z2671 56),(R Z6914 u47 47),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4029 u78 78),(R Z7720 u47 47),(R (R Z280 u78 78) u102 102)⟩,⟨Z1126,Z5108,Z1126,Z1126⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z5766 u126 126),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7073,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4338 u91 91),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1319,Z5234,Z1319,Z1319⟩,⟨Z2225,Z6377,Z2225,Z2225⟩,⟨Z3351,Z7222,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),Z4670,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1509,(R Z5388 u126 126),Z1509,Z1509⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z6776 u47 47),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3586,Z7411,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3830,(R Z7594 u47 47),(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),(R Z4867 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),Z5559,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6953,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4130 u91 91),(R Z7760 u47 47),(R u4 Z353 4)⟩,⟨Z1161,Z5157,Z1161,Z1161⟩,⟨(R u121 Z2119 121),(R Z5800 u126 126),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3010 57),Z7107,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4414 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1344,(R Z5283 u126 126),Z1344,Z1344⟩,⟨Z2245,Z6549,Z2245,Z2245⟩,⟨Z3413,(R Z7262 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R Z780 u15 15),(R Z4752 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1571,(R Z5417 u126 126),Z1571,Z1571⟩,⟨(R u128 Z2483 128),Z6809,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3632,Z7434,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3874,Z7645,(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R (R Z4895 u78 78) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),(R Z5665 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),(R Z6997 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4198,Z7803,(R u65 Z418 65)⟩,⟨(R Z1203 u32 32),(R Z5185 u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2166,(R Z5836 u124 124),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7133 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4554,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1410,(R (R Z5315 u91 91) u102 102),Z1410,Z1410⟩,⟨Z2272,Z6722,Z2272,Z2272⟩,⟨Z3488,Z7301,Z3488,Z3488⟩⟩,⟨⟨(R Z859 u113 113),(R Z4776 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1637 96),(R (R Z5453 u91 91) u102 102),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6842,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3680,Z7455,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7484 u46 46),(R u65 Z21 65)⟩,⟨Z938,(R (R Z4806 u78 78) u91 91),Z938,Z938⟩,⟨(R u65 Z1700 65),(R (R Z5492 u91 91) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6879 u46 46),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z218 65),(R Z3988 u78 78),(R Z7683 u46 46),(R u65 Z218 65)⟩,⟨Z1107,(R Z5088 u91 91),Z1107,Z1107⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R Z5700 u102 102) u126 126),(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨(R u57 Z2928 57),Z7056,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z490,Z4288,Z490,Z490⟩,⟨Z1300,(R Z5215 u91 91),Z1300,Z1300⟩,⟨Z2193,Z6129,Z2193,Z2193⟩,⟨(R u128 Z3247 128),Z7193,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u79 Z733 79),Z4617,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1481,(R (R Z5360 u102 102) u124 124),Z1481,Z1481⟩,⟨Z2330,Z6752,Z2330,Z2330⟩,⟨Z3550,Z7360,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3795,Z7567,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4841 u78 78) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z5542,Z1789,Z1789⟩,⟨(R u56 Z2684 56),(R Z6929 u47 47),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4039 u78 78) u124 124),(R (R Z7727 u46 46) u47 47),(R u79 Z321 79)⟩,⟨Z1130,Z5114,Z1130,Z1130⟩,⟨(R u57 Z2086 57),Z5773,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2950 57),(R Z7078 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4363 u91 91) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,(R Z5251 u102 102),Z1328,Z1328⟩,⟨Z2232,Z6453,Z2232,Z2232⟩,⟨Z3357,(R Z7234 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),(R Z4701 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1519,(R Z5394 u124 124),Z1519,Z1519⟩,⟨(R u79 Z2434 79),Z6782,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3594,Z7417,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,(R Z7619 u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),Z5565,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),Z6964,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4150,Z7771,(R u68 Z367 68)⟩,⟨Z1176,(R Z5163 u126 126),Z1176,Z1176⟩,⟨(R u121 Z2126 121),Z5810,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),(R Z7114 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4420,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1358,(R Z5289 u124 124),Z1358,Z1358⟩,⟨Z2250,Z6577,Z2250,Z2250⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩,⟨⟨(R Z784 u32 32),(R Z4758 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5423 u91 91),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u128 Z2488 128),Z6820,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3639,Z7439,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3878,(R Z7649 u47 47),(R u68 Z171 68)⟩,⟨Z1070,(R (R Z4902 u78 78) u124 124),Z1070,Z1070⟩,⟨(R u53 Z1877 53),(R Z5671 u102 102),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2847 117),(R Z7006 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4222,(R Z7820 u47 47),(R u65 Z427 65)⟩,⟨(R u96 Z1219 96),(R Z5192 u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2174,Z5846,Z2174,Z2174⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7141 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z644,(R Z4578 u124 124),Z644,Z644⟩,⟨(R u96 Z1431 96),(R Z5322 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2281,(R Z6728 u47 47),Z2281,Z2281⟩,⟨Z3495,(R Z7316 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R Z888 u50 50),(R (R Z4782 u78 78) u126 126),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5468 u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u114 Z2598 114),Z6846,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3707,Z7459,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7508 u46 46),(R u65 Z25 65)⟩,⟨Z947,(R (R Z4812 u78 78) u91 91),Z947,Z947⟩,⟨Z1734,(R Z5502 u91 91),Z1734,Z1734⟩,⟨Z2649,Z6892,Z2649,Z2649⟩⟩,⟨⟨Z242,(R Z3993 u78 78),(R Z7693 u46 46),Z242⟩,⟨Z1115,(R Z5095 u91 91),Z1115,Z1115⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z5707 u102 102) u126 126),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u121 Z2933 121),Z7062,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4306 u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1304,(R Z5221 u91 91),Z1304,Z1304⟩,⟨(R Z2215 u47 47),Z6301,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3317,Z7197,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z737 79),(R Z4637 u124 124),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1497,Z5377,Z1497,Z1497⟩,⟨Z2345,Z6764,Z2345,Z2345⟩,⟨Z3568,(R (R Z7392 u46 46) u47 47),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,Z7576,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4847 u78 78) u102 102) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1813 u103 103),(R Z5549 u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6937,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4043 u78 78) u126 126),(R Z7737 u46 46),(R u4 Z339 4)⟩,⟨Z1137,(R (R Z5135 u102 102) u124 124),Z1137,Z1137⟩,⟨(R u57 Z2095 57),(R Z5788 u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7084,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4367 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1335,Z5269,Z1335,Z1335⟩,⟨Z2236,(R Z6480 u46 46),Z2236,Z2236⟩,⟨Z3375,(R Z7244 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4722 u124 124) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u96 Z1528 96),(R Z5400 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u79 Z2443 79),(R Z6789 u46 46),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3603,Z7423,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3859,(R Z7624 u47 47),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),(R Z4878 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),Z5571,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z6968 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4178 u124 124),Z7785,(R u68 Z378 68)⟩,⟨Z1180,(R Z5169 u124 124),Z1180,Z1180⟩,⟨Z2140,Z5818,Z2140,Z2140⟩,⟨(R u121 Z3039 121),Z7123,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z599,(R Z4486 u102 102),Z599,Z599⟩,⟨Z1367,(R Z5295 u124 124),Z1367,Z1367⟩,⟨Z2259,Z6653,Z2259,Z2259⟩,⟨Z3428,(R Z7280 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z804 96),(R Z4763 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5430 u91 91),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u128 Z2494 128),(R Z6826 u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3645,Z7444,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z175,Z3882,Z7661,Z175⟩,⟨Z1084,(R Z5061 u102 102),Z1084,Z1084⟩,⟨(R u117 Z1914 117),(R (R Z5677 u102 102) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 (R Z2881 u55 55) 56) u64 64),Z7025,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩⟩,⟨⟨Z436,Z4233,(R Z7828 u46 46),Z436⟩,⟨(R u57 Z1239 57),Z5198,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2178,(R (R Z5866 u124 124) u126 126),Z2178,Z2178⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7160 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z654,Z4587,Z654,Z654⟩,⟨Z1449,(R Z5328 u102 102),Z1449,Z1449⟩,⟨(R Z2292 u124 124),Z6734,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3503,Z7333,Z3503,Z3503⟩⟩,⟨⟨(R u114 Z899 114),(R Z4789 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5473 u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u114 Z2602 114),Z6854,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3719,Z7466,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R Z7475 u46 46),(R u1 Z8 1)⟩,⟨Z911,(R (R Z4797 u78 78) u126 126),Z911,Z911⟩,⟨(R u96 Z1653 96),(R Z5480 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6864,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3977 u78 78),Z7673,(R u65 Z202 65)⟩,⟨Z1097,Z5072,Z1097,Z1097⟩,⟨Z1947,(R (R Z5685 u102 102) u126 126),Z1947,Z1947⟩,⟨(R u57 Z2917 57),Z7042,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z462,Z4250,(R Z7838 u46 46),Z462⟩,⟨(R u121 Z1270 121),(R Z5206 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2184,Z5957,Z2184,Z2184⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7170 u47 47),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z663,(R Z4609 u124 124),Z663,Z663⟩,⟨Z1470,(R Z5337 u124 124),Z1470,Z1470⟩,⟨(R (R Z2318 u46 46) u47 47),Z6739,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3534,(R Z7349 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z7525,(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z4819 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u114 Z1746 114),(R Z5523 u102 102),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2663 u113 113),Z6904,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4020 u78 78),Z7707,(R Z275 u78 78)⟩,⟨Z1123,(R Z5103 u102 102),Z1123,Z1123⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5760,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2940 121),Z7070,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4330 u91 91),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1313,Z5228,Z1313,Z1313⟩,⟨Z2222,(R Z6336 u46 46),Z2222,Z2222⟩,⟨Z3337,Z7217,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z743 79),Z4653,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1506,Z5383,Z1506,Z1506⟩,⟨(R (R Z2397 u78 78) u126 126),Z6770,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨Z3582,(R Z7407 u46 46),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,Z7588,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4863 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,(R Z5556 u124 124),Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z6943 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4048 u78 78),(R Z7756 u47 47),(R u4 Z347 4)⟩,⟨(R Z1155 u55 55),(R Z5154 u124 124),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R u121 Z2112 121),Z5795,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3001 57),Z7097,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4394,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1340,Z5278,Z1340,Z1340⟩,⟨Z2241,Z6537,Z2241,Z2241⟩,⟨Z3385,(R Z7254 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z771,(R Z4728 u124 124),Z771,Z771⟩,⟨Z1564,Z5411,Z1564,Z1564⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6800,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3613,(R Z7430 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,Z7641,(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),(R (R Z4886 u78 78) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),(R Z5585 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6986,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4194 u91 91),Z7797,(R u1 Z392 1)⟩,⟨(R u56 Z1189 56),(R Z5176 u126 126),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2161 u46 46),(R Z5830 u126 126),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3074 u64 64),Z7129,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z619,(R Z4510 u102 102),Z619,Z619⟩,⟨Z1403,(R Z5311 u124 124),Z1403,Z1403⟩,⟨Z2268,Z6719,Z2268,Z2268⟩,⟨Z3470,Z7296,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R Z4770 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u79 Z1595 79),(R (R Z5449 u91 91) u102 102),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u128 Z2499 128),(R Z6835 u46 46),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3672,(R Z7450 u47 47),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7480 u47 47),(R u1 Z15 1)⟩,⟨Z928,(R (R Z4803 u78 78) u91 91),Z928,Z928⟩,⟨(R u65 Z1692 65),(R Z5487 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u55 55),Z6872,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3982 u78 78),(R Z7678 u46 46),(R u65 Z212 65)⟩,⟨Z1101,Z5081,Z1101,Z1101⟩,⟨(R u39 Z1984 39),(R (R Z5691 u102 102) u126 126),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u57 Z2922 57),Z7051,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z482,Z4278,(R (R Z7849 u46 46) u47 47),Z482⟩,⟨(R Z1282 u91 91),(R Z5212 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2188,Z6061,Z2188,Z2188⟩,⟨(R u128 Z3243 128),Z7190,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4613 u126 126),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1476,(R Z5355 u102 102),Z1476,Z1476⟩,⟨Z2323,(R Z6745 u47 47),Z2323,Z2323⟩,⟨Z3546,Z7357,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3792,Z7552,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z4825 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u39 Z1770 39),(R (R Z5529 u102 102) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2672 56),Z6919,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z281,(R Z4032 u78 78),Z7721,Z281⟩,⟨Z1127,Z5110,Z1127,Z1127⟩,⟨(R (R Z2081 u103 103) u120 120),Z5767,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2946,Z7075,Z2946,Z2946⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4358 u91 91) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1320,(R Z5248 u102 102),Z1320,Z1320⟩,⟨Z2226,Z6379,Z2226,Z2226⟩,⟨Z3352,(R Z7223 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),Z4672,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1510,Z5389,Z1510,Z1510⟩,⟨Z2428,Z6777,Z2428,Z2428⟩,⟨Z3589,Z7412,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3832,Z7599,(R u4 Z150 4)⟩,⟨(R u68 Z1012 68),(R Z4868 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),Z5561,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z6959,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4134,(R (R Z7763 u46 46) u47 47),(R u68 Z361 68)⟩,⟨Z1165,Z5158,Z1165,Z1165⟩,⟨(R u121 Z2121 121),Z5801,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),Z7108,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4415 u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1346,Z5284,Z1346,Z1346⟩,⟨Z2247,(R Z6553 u46 46),Z2247,Z2247⟩,⟨Z3417,Z7266,Z3417,Z3417⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4753 u78 78) u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5419 u91 91) u102 102),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2485,Z6812,Z2485,Z2485⟩,⟨Z3633,Z7435,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3875,Z7646,(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R (R Z4896 u78 78) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R Z5667 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z6998 u47 47),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4206 u102 102),Z7806,(R u65 Z421 65)⟩,⟨(R u96 Z1210 96),Z5186,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2169,(R Z5837 u126 126),Z2169,Z2169⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7134 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4558,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1415 u32 32),(R Z5317 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2273,Z6725,Z2273,Z2273⟩,⟨Z3489,(R Z7303 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z864,(R Z4777 u78 78),Z864,Z864⟩,⟨(R u96 Z1638 96),(R Z5464 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6843,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3682,Z7456,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7486 u47 47),(R u65 Z22 65)⟩,⟨Z940,(R (R Z4808 u78 78) u91 91),Z940,Z940⟩,⟨(R Z1706 u113 113),(R Z5493 u91 91),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2646,Z6886,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3989 u78 78) u91 91),Z7688,(R u65 Z219 65)⟩,⟨Z1108,(R (R Z5090 u91 91) u102 102),Z1108,Z1108⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),(R Z5701 u102 102),(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,⟨(R u57 Z2929 57),Z7057,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4293,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1301,(R Z5217 u91 91),Z1301,Z1301⟩,⟨Z2198,(R Z6153 u46 46),Z2198,Z2198⟩,⟨Z3263,Z7194,Z3263,Z3263⟩⟩,⟨⟨(R u79 Z734 79),Z4619,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1487,(R (R Z5361 u102 102) u126 126),Z1487,Z1487⟩,⟨Z2334,Z6754,Z2334,Z2334⟩,⟨Z3563,(R Z7366 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3797,Z7568,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4842 u78 78) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1793,Z5543,Z1793,Z1793⟩,⟨(R Z2690 u50 50),Z6933,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4040 u78 78) u124 124),(R Z7728 u46 46),(R Z330 u103 103)⟩,⟨Z1132,(R Z5128 u102 102),Z1132,Z1132⟩,⟨(R u57 Z2089 57),Z5782,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2952 57),(R Z7079 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4364 u91 91) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1329,(R (R Z5255 u102 102) u124 124),Z1329,Z1329⟩,⟨Z2233,Z6456,Z2233,Z2233⟩,⟨Z3359,Z7238,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),Z4705,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1520,(R Z5395 u126 126),Z1520,Z1520⟩,⟨(R u79 Z2437 79),Z6783,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3595,Z7418,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3840,(R Z7620 u47 47),(R u4 Z155 4)⟩,⟨Z1023,(R (R Z4874 u78 78) u126 126),Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z5567,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z6965,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4154,(R Z7779 u47 47),(R u68 Z371 68)⟩,⟨Z1177,Z5164,Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R (R Z5814 u124 124) u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),(R Z7115 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4474 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1363,(R Z5290 u126 126),Z1363,Z1363⟩,⟨Z2252,Z6581,Z2252,Z2252⟩,⟨Z3424,(R Z7275 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4759 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1581 96),(R Z5424 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2491,Z6821,Z2491,Z2491⟩,⟨Z3641,(R Z7440 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3879,Z7650,(R u68 Z172 68)⟩,⟨Z1076,(R (R Z4903 u78 78) u126 126),Z1076,Z1076⟩,⟨(R u53 Z1879 53),(R Z5672 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7018 u46 46),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4225,Z7821,(R u65 Z428 65)⟩,⟨(R u96 Z1222 96),(R Z5193 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2175,(R (R Z5850 u124 124) u126 126),Z2175,Z2175⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7142 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z645,(R Z4582 u126 126),Z645,Z645⟩,⟨(R u96 Z1432 96),(R (R Z5324 u91 91) u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2289 u124 124),Z6731,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3498,Z7320,Z3498,Z3498⟩⟩,⟨⟨Z891,(R Z4783 u78 78),Z891,Z891⟩,⟨(R u96 Z1644 96),(R (R Z5470 u91 91) u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u114 Z2599 114),Z6850,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3708,Z7461,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,Z7510,(R u65 Z28 65)⟩,⟨Z950,(R (R Z4814 u78 78) u102 102),Z950,Z950⟩,⟨(R Z1735 u50 50),(R (R (R Z5506 u91 91) u124 124) u126 126),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2658,Z6895,Z2658,Z2658⟩⟩,⟨⟨Z243,(R Z3996 u78 78),(R Z7694 u47 47),Z243⟩,⟨Z1119,(R Z5097 u91 91),Z1119,Z1119⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5753,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u121 Z2934 121),(R Z7064 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4308 u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1305,(R Z5223 u102 102),Z1305,Z1305⟩,⟨Z2216,Z6309,Z2216,Z2216⟩,⟨Z3319,(R Z7198 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z738 79),(R Z4638 u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1498,(R Z5379 u124 124),Z1498,Z1498⟩,⟨Z2346,Z6766,Z2346,Z2346⟩,⟨Z3570,Z7399,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,Z7578,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4848 u78 78) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1814 u103 103),Z5550,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2722 53),Z6939,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4044 u78 78) u126 126),(R Z7738 u47 47),(R u4 Z340 4)⟩,⟨Z1143,(R (R Z5136 u102 102) u126 126),Z1143,Z1143⟩,⟨(R u57 Z2097 57),Z5789,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7085,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4374 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1336,Z5270,Z1336,Z1336⟩,⟨Z2237,Z6493,Z2237,Z2237⟩,⟨Z3376,Z7248,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4723 u124 124) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1531,(R Z5401 u126 126),Z1531,Z1531⟩,⟨(R u79 Z2446 79),(R Z6790 u47 47),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3606,Z7424,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,(R (R Z7627 u46 46) u47 47),(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),(R (R Z4880 u78 78) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),(R Z5578 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6972,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4182 u126 126),(R Z7788 u47 47),(R u68 Z379 68)⟩,⟨Z1181,(R Z5170 u126 126),Z1181,Z1181⟩,⟨Z2145,(R Z5820 u124 124),Z2145,Z2145⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7124 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z605,(R Z4493 u102 102),Z605,Z605⟩,⟨Z1394,(R Z5296 u126 126),Z1394,Z1394⟩,⟨Z2261,(R Z6657 u46 46),Z2261,Z2261⟩,⟨Z3430,Z7281,Z3430,Z3430⟩⟩,⟨⟨Z811,(R (R Z4765 u78 78) u124 124),Z811,Z811⟩,⟨(R u96 Z1588 96),(R (R Z5444 u91 91) u102 102),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2495,Z6829,Z2495,Z2495⟩,⟨Z3647,Z7445,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3883,Z7662,(R u1 Z176 1)⟩,⟨Z1088,Z5064,Z1088,Z1088⟩,⟨(R u117 Z1917 117),(R (R Z5678 u102 102) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z7027 u46 46),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩⟩,⟨⟨Z440,Z4234,(R Z7833 u46 46),Z440⟩,⟨(R u57 Z1242 57),Z5200,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2179,(R Z5867 u124 124),Z2179,Z2179⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7163 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z655,Z4593,Z655,Z655⟩,⟨Z1450,Z5331,Z1450,Z1450⟩,⟨(R Z2293 u124 124),Z6735,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3505,Z7334,Z3505,Z3505⟩⟩,⟨⟨Z901,(R Z4790 u78 78),Z901,Z901⟩,⟨(R u96 Z1649 96),(R Z5474 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6857,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,⟨Z3721,Z7468,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3730,(R Z7476 u47 47),(R u1 Z9 1)⟩,⟨Z917,(R Z4798 u78 78),Z917,Z917⟩,⟨(R u1 Z1663 1),(R Z5481 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6869,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z206 65),(R Z3978 u78 78),(R Z7674 u46 46),(R u65 Z206 65)⟩,⟨Z1098,(R Z5073 u91 91),Z1098,Z1098⟩,⟨(R Z1948 u46 46),(R Z5686 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2918 57),Z7043,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z464,(R Z4254 u91 91),(R (R Z7843 u46 46) u47 47),Z464⟩,⟨(R u121 Z1271 121),Z5207,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2185,Z5989,Z2185,Z2185⟩,⟨(R (R Z3234 u47 47) u64 64),Z7173,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z664,(R Z4610 u124 124),Z664,Z664⟩,⟨Z1471,(R Z5338 u126 126),Z1471,Z1471⟩,⟨(R (R Z2319 u46 46) u47 47),Z6740,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3540,(R Z7350 u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R Z7528 u47 47),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R Z4821 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u114 Z1752 114),(R Z5524 u102 102),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2665 u113 113),Z6907,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4021 u78 78),(R Z7708 u46 46),(R (R Z276 u78 78) u102 102)⟩,⟨Z1124,Z5106,Z1124,Z1124⟩,⟨(R (R Z2078 u102 102) u103 103),Z5761,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u121 Z2941 121),Z7071,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z523,(R Z4333 u91 91),Z523,Z523⟩,⟨Z1316,(R Z5232 u124 124),Z1316,Z1316⟩,⟨Z2223,(R Z6337 u47 47),Z2223,Z2223⟩,⟨Z3339,Z7220,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z744 79),(R Z4662 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1507,Z5385,Z1507,Z1507⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6773,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3583,(R Z7408 u47 47),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,Z7591,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4865 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),(R Z5557 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6944,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4122,Z7757,(R u4 Z351 4)⟩,⟨Z1158,(R Z5155 u126 126),Z1158,Z1158⟩,⟨(R u121 Z2115 121),Z5797,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3002 57),Z7098,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4410 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1342,Z5280,Z1342,Z1342⟩,⟨Z2242,Z6541,Z2242,Z2242⟩,⟨Z3388,Z7259,Z3388,Z3388⟩⟩,⟨⟨Z773,(R Z4730 u126 126),Z773,Z773⟩,⟨Z1566,(R (R Z5415 u124 124) u126 126),Z1566,Z1566⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6802 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3620,(R Z7431 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,Z7643,(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R (R Z4887 u78 78) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),(R Z5586 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),Z6992,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4196 u91 91),(R Z7799 u46 46),(R u1 Z398 1)⟩,⟨(R u56 Z1192 56),Z5177,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2163,Z5831,Z2163,Z2163⟩,⟨(R Z3075 u64 64),Z7131,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4511 u102 102),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1404,(R Z5312 u126 126),Z1404,Z1404⟩,⟨Z2269,Z6720,Z2269,Z2269⟩,⟨Z3471,Z7297,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4772 u78 78) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u79 Z1599 79),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u128 Z2500 128),Z6839,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3674,Z7451,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z7481,(R u1 Z18 1)⟩,⟨Z932,(R (R Z4804 u78 78) u91 91),Z932,Z932⟩,⟨(R u65 Z1694 65),(R Z5489 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2639 u55 55),(R Z6874 u46 46),(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3984 u78 78),(R Z7679 u47 47),(R u65 Z213 65)⟩,⟨Z1102,(R Z5086 u126 126),Z1102,Z1102⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),(R Z5692 u102 102),(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨(R u57 Z2926 57),Z7053,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4282,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1288,(R Z5213 u91 91),Z1288,Z1288⟩,⟨Z2189,Z6077,Z2189,Z2189⟩,⟨(R u128 Z3245 128),Z7191,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4614 u126 126),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1478,(R Z5356 u102 102),Z1478,Z1478⟩,⟨Z2325,Z6746,Z2325,Z2325⟩,⟨Z3547,(R Z7358 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3793,(R Z7553 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4839 u78 78) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u39 Z1771 39),(R (R Z5530 u102 102) u126 126),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u56 Z2673 56),Z6920,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4037 u78 78) u124 124),(R Z7723 u46 46),(R Z302 u15 15)⟩,⟨Z1128,(R Z5112 u124 124),Z1128,Z1128⟩,⟨(R (R Z2082 u102 102) u120 120),Z5769,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u57 Z2947 57),Z7076,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,(R (R Z4361 u91 91) u126 126),Z546,Z546⟩,⟨Z1322,(R Z5249 u102 102),Z1322,Z1322⟩,⟨Z2228,Z6409,Z2228,Z2228⟩,⟨Z3353,Z7225,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z748 79),(R Z4697 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1517,Z5390,Z1517,Z1517⟩,⟨Z2430,Z6780,Z2430,Z2430⟩,⟨Z3591,Z7413,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,(R Z7601 u46 46),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R Z4869 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),(R Z5563 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z6960,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4136,(R Z7764 u46 46),(R u68 Z365 68)⟩,⟨Z1167,Z5160,Z1167,Z1167⟩,⟨(R u121 Z2123 121),(R Z5808 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),Z7109,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4416 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1347,Z5285,Z1347,Z1347⟩,⟨Z2248,(R Z6557 u47 47),Z2248,Z2248⟩,⟨Z3418,Z7267,Z3418,Z3418⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4754 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5421 u91 91),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u128 Z2486 128),(R Z6814 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3635,Z7437,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3876,Z7647,(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R Z4897 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R (R Z5669 u102 102) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2843 117),Z7003,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4214,Z7810,(R u65 Z422 65)⟩,⟨(R u96 Z1213 96),(R (R Z5190 u124 124) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2171,(R Z5844 u124 124),Z2171,Z2171⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7135,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4564,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1419 u32 32),(R Z5318 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2275,Z6726,Z2275,Z2275⟩,⟨Z3491,(R Z7304 u47 47),Z3491,Z3491⟩⟩,⟨⟨Z885,(R Z4779 u78 78),Z885,Z885⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5465 u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6844 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3683,(R Z7457 u46 46),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7501,(R u65 Z23 65)⟩,⟨Z941,(R (R (R Z4810 u78 78) u91 91) u124 124),Z941,Z941⟩,⟨Z1712,(R (R Z5500 u91 91) u124 124),Z1712,Z1712⟩,⟨Z2647,Z6888,Z2647,Z2647⟩⟩,⟨⟨Z228,(R (R Z3990 u78 78) u91 91),Z7691,Z228⟩,⟨Z1110,(R Z5093 u91 91),Z1110,Z1110⟩,⟨Z2030,(R (R (R Z5705 u102 102) u124 124) u126 126),Z2030,Z2030⟩,⟨(R u121 Z2930 121),Z7058,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4294,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1302,(R (R Z5219 u91 91) u124 124),Z1302,Z1302⟩,⟨(R Z2210 u47 47),Z6193,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7195,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u79 Z735 79),Z4624,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1495,(R Z5362 u102 102),Z1495,Z1495⟩,⟨Z2342,(R Z6760 u46 46),Z2342,Z2342⟩,⟨Z3564,(R Z7367 u47 47),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R Z7574 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4844 u78 78) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1799,Z5544,Z1799,Z1799⟩,⟨(R u114 Z2695 114),Z6934,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z334,(R (R Z4041 u78 78) u126 126),Z7735,Z334⟩,⟨Z1134,(R Z5129 u102 102),Z1134,Z1134⟩,⟨(R u57 Z2091 57),(R (R Z5786 u124 124) u126 126),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2953 57),Z7080,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4365 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1330,(R (R Z5256 u102 102) u126 126),Z1330,Z1330⟩,⟨Z2234,Z6469,Z2234,Z2234⟩,⟨Z3372,Z7242,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z752 79),Z4708,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1526 u32 32),Z5396,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2439,Z6784,Z2439,Z2439⟩,⟨Z3596,(R Z7419 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3854,Z7621,(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R Z4875 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),(R Z5569 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z6966,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4158,(R Z7783 u46 46),(R u68 Z372 68)⟩,⟨Z1178,Z5165,Z1178,Z1178⟩,⟨Z2131,(R Z5815 u124 124),Z2131,Z2131⟩,⟨(R u121 Z3036 121),Z7118,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4478 u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1364,Z5291,Z1364,Z1364⟩,⟨Z2254,(R Z6585 u46 46),Z2254,Z2254⟩,⟨Z3425,Z7278,Z3425,Z3425⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4760 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5428 u91 91) u124 124),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u128 Z2492 128),Z6823,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3642,(R Z7441 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3880,(R Z7656 u46 46),(R u68 Z173 68)⟩,⟨Z1078,(R Z5058 u91 91),Z1078,Z1078⟩,⟨(R u53 (R u39 Z1885 39) 53),(R Z5673 u102 102),(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨(R u56 Z2878 56),(R Z7023 u46 46),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4226,(R Z7824 u47 47),(R u65 Z430 65)⟩,⟨(R Z1231 u120 120),Z5194,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2176,(R Z5851 u124 124),Z2176,Z2176⟩,⟨(R (R Z3179 u46 46) u64 64),Z7143,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4585,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5325 u91 91) u126 126),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2290,Z6732,Z2290,Z2290⟩,⟨Z3500,Z7323,Z3500,Z3500⟩⟩,⟨⟨Z895,(R Z4785 u78 78),Z895,Z895⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5471 u91 91) u126 126),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u114 Z2600 114),(R Z6852 u46 46),(R u114 Z2600 114),(R u114 Z2600 114)⟩,⟨Z3710,Z7462,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,Z7516,(R u65 Z29 65)⟩,⟨Z956,(R Z4816 u78 78),Z956,Z956⟩,⟨(R Z1736 u50 50),(R (R Z5507 u91 91) u124 124),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2659,Z6896,Z2659,Z2659⟩⟩,⟨⟨Z248,(R (R Z4002 u78 78) u102 102),Z7699,Z248⟩,⟨Z1120,(R (R Z5099 u91 91) u124 124),Z1120,Z1120⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5754,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u121 Z2935 121),(R Z7065 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z517,Z4310,Z517,Z517⟩,⟨Z1310,Z5225,Z1310,Z1310⟩,⟨Z2219,Z6313,Z2219,Z2219⟩,⟨Z3323,Z7200,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z740 79),(R Z4639 u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1499,(R Z5380 u126 126),Z1499,Z1499⟩,⟨Z2347,Z6767,Z2347,Z2347⟩,⟨Z3575,Z7400,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3809,Z7582,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R Z4859 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,Z5551,Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z6940,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4045 u78 78),Z7742,(R u4 Z341 4)⟩,⟨Z1146,(R Z5137 u102 102),Z1146,Z1146⟩,⟨(R u57 Z2099 57),Z5791,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2982 121),Z7087,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4382,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1337,(R Z5274 u124 124),Z1337,Z1337⟩,⟨Z2238,(R Z6517 u46 46),Z2238,Z2238⟩,⟨Z3378,Z7251,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z756 79),(R Z4725 u124 124),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u96 Z1537 96),Z5402,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2454,Z6791,Z2454,Z2454⟩,⟨Z3609,Z7425,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R Z7628 u46 46),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),(R (R Z4881 u78 78) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),(R Z5579 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6976,Z2753,Z2753⟩⟩,⟨⟨Z384,(R Z4184 u126 126),(R (R Z7791 u46 46) u47 47),Z384⟩,⟨Z1182,Z5171,Z1182,Z1182⟩,⟨Z2151,(R Z5821 u126 126),Z2151,Z2151⟩,⟨Z3062,(R Z7125 u47 47),Z3062,Z3062⟩⟩,⟨⟨Z607,(R (R Z4501 u102 102) u124 124),Z607,Z607⟩,⟨Z1396,Z5297,Z1396,Z1396⟩,⟨Z2264,(R Z6673 u46 46),Z2264,Z2264⟩,⟨Z3445,(R Z7283 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4766 u78 78) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5445 u91 91) u102 102),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u128 Z2496 128),Z6831,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3649,Z7447,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3884,(R Z7663 u46 46),(R u1 Z180 1)⟩,⟨Z1090,Z5068,Z1090,Z1090⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5679 u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z7028 u47 47),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩⟩,⟨⟨Z453,(R Z4241 u124 124),(R Z7834 u47 47),Z453⟩,⟨(R u57 Z1248 57),Z5201,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,(R Z5868 u126 126),Z2180,Z2180⟩,⟨(R Z3183 u46 46),(R Z7164 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z657,Z4595,Z657,Z657⟩,⟨Z1455,Z5332,Z1455,Z1455⟩,⟨(R Z2294 u124 124),Z6736,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3527,(R Z7339 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u114 Z903 114),(R Z4791 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5476 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z6858,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,⟨Z3725,Z7469,Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37503 ok37503)
