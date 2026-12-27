import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s33024 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244349) (lf 7969786164642314584102) (lf 90117)) (node (lf 783718705347707014) (lf 1144046255808168048) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 112163609419908) (lf 8043744298613848326220) (lf 112163609419908) (lf 112163609419908)) (node (lf 1892579) (lf 846777891659677752) (lf 1892579) (lf 1892579))) (node (node (lf 1812045835) (lf 3359091) (lf 999920076843630662) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 15435874388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1144031961552814166) (lf 130305886822541) (lf 130305886822541)) (node (lf 893029) (lf 6051171644292049518604) (lf 893029) (lf 893029))) (node (node (lf 10134659219) (lf 1035922479140667399) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 963864884968865836) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972254741) (lf 1022413881966198798) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 990896381156114446) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805797005) (lf 1144026463994478599) (lf 10805797005) (lf 10805797005)) (node (lf 9224227823600260169882) (lf 98962758074420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439131) (lf 1022407286104293408) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195149) (lf 8191291199919214952470) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3440973) (lf 7969840213335401267248) (lf 1204363)) (node (lf 11342766245) (lf 136350985551916) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 1035940071327170636) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1022424880169648188) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887652990688889487364) (lf 3506557) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403519221903) (lf 139652607492186) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624729743) (lf 8855473103149164445786) (lf 13624729743) (lf 13624729743)) (node (lf 16175194343) (lf 7969741114352389636108) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925139) (lf 1035923580733145134) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 9371981911925203976236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110882003) (lf 1022413882368851988) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147481) (lf 7674584206371291693076) (lf 8121147481) (lf 8121147481))) (node (node (lf 14832279693) (lf 981902375437156438) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 891800693793931296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326229) (lf 990883188224344096) (lf 3326229) (lf 3326229)))) (node (node (node (lf 122887) (lf 3227993) (lf 7969930289725995352120) (lf 122887)) (node (lf 12550774955) (lf 12080283700) (lf 12550774955) (lf 12550774955)) (node (lf 972891882211819716) (lf 1144031961552699476) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13282196226605524254760) (lf 1022431477373730878) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 11745239183) (lf 1089620) (lf 11745239183) (lf 11745239183)) (node (lf 11216124826914795126800) (lf 6862972516317008347180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396644407632368042000) (lf 1144050653250650212) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177937) (lf 990900779068473356) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214797333) (lf 98962757812231) (lf 2214797333) (lf 2214797333)) (node (lf 7986470951) (lf 1116988373153251374) (lf 7986470951) (lf 7986470951)) (node (lf 1777753) (lf 1022408384944848918) (lf 1777753) (lf 1777753)) (node (lf 25502253116) (lf 999920073488187412) (lf 25502253116) (lf 25502253116))) (node (node (lf 1319057) (lf 1035947770123173978) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 9371864826031473524794) (lf 1564833) (lf 1564833)) (node (lf 53332690018337) (lf 846766896543399972) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 7231979448788838760480) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253511) (lf 3457381) (lf 990910677894496316) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 131953878499386) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 1144040757645852756) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 124809335324742) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 16643981317) (lf 11879456911) (lf 11879456911)) (node (lf 434227) (lf 918828887621337132) (lf 434227) (lf 434227)) (node (lf 8855446076609772716176) (lf 1022420478901846028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007219) (lf 990879888481452046) (lf 2007219) (lf 2007219))) (node (node (lf 7969822190145161576596) (lf 1080966174076698682) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 1144009971320258606) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570648) (lf 1022405086678351898) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1974497) (lf 6936768487716607623190) (lf 1974497) (lf 1974497))) (node (node (lf 55528894341157) (lf 131948912345095) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 8486511182484352008250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961617) (lf 1022431475763118118) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309873) (lf 7010591500505180471332) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286727) (lf 3359043) (lf 7010609516003201613862) (lf 286727)) (node (lf 1035923583015338118) (lf 1144050653854679160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 8855401037858544992332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1022424879901212728) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 9150666042126304673878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892973) (lf 7969633027961332547596) (lf 892973) (lf 892973))) (node (node (lf 10403111059) (lf 1116987273641295879) (lf 10403111059) (lf 10403111059)) (node (lf 11363464596172608782356) (lf 8265123224305089069100) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1531272257522401300) (lf 1022424877082640398) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040503) (lf 990906276760911886) (lf 1040503) (lf 1040503))) (node (node (lf 12684845205) (lf 123154228576340) (lf 12684845205) (lf 12684845205)) (node (lf 4094124077) (lf 8043744285419708792884) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 1130500274231050272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 6494001596149522546714) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3211601) (lf 8191210149419573297200) (lf 1597587)) (node (lf 12416524453) (lf 112161863598126) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 8855473095452583051340) (lf 5436416069) (lf 5436416069)) (node (lf 8121098343) (lf 1022431477239513148) (lf 8121098343) (lf 8121098343))) (node (node (lf 9887797121270329483268) (lf 3408255) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015105872015) (lf 136354475212896) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040845455) (lf 9372026973210245202010) (lf 16040845455) (lf 16040845455)) (node (lf 1958119) (lf 7969786150348663422988) (lf 1958119) (lf 1958119))) (node (node (lf 5838659603) (lf 1144009971319816197) (lf 5838659603) (lf 5838659603)) (node (lf 9002857884217955877012) (lf 9371756733043346669614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 1022421578950361108) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130745) (lf 7969822183543728963604) (lf 16712130745) (lf 16712130745))) (node (node (lf 990879889287708812) (lf 1035945570965700694) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8523341871) (lf 1144013269855141940) (lf 8523341871) (lf 8523341871)) (node (lf 123710025195735) (lf 1130517866417356832) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277079) (lf 990888685782564896) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171591) (lf 3391835) (lf 8191327247407931654200) (lf 1171591)) (node (lf 11745452171) (lf 12080414772) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 1117012562409111636) (lf 1679563) (lf 1679563)) (node (lf 892971) (lf 1130522266477199422) (lf 892971) (lf 892971))) (node (node (lf 1140973581) (lf 14362402902) (lf 1140973581) (lf 1140973581)) (node (lf 11879702701) (lf 8043591158634331406380) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 1022395190134030348) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367919390896) (lf 999920072951316492) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972959257) (lf 1035926879402246196) (lf 5972959257) (lf 5972959257)) (node (lf 11437512784544167936022) (lf 8855401021365870575662) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 66526963769429) (lf 1022420479572934678) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563509310) (lf 7010483406417541988374) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2885984291) (lf 1117012563415990362) (lf 2885984291) (lf 2885984291)) (node (lf 1548449) (lf 1144016568389894202) (lf 1548449) (lf 1548449)) (node (lf 1585320401457315872) (lf 1022425978070679588) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162407) (lf 8191210140623480274976) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3178857) (lf 7969930293024530235454) (lf 1253509)) (node (lf 97318390292621) (lf 117661435084876) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 8265123247394833252438) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958059) (lf 124809335406672) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 17046683653) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 918828888695078956) (lf 12550840499) (lf 12550840499)) (node (lf 5704933395) (lf 1022431474018287628) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 7674593210272011567118) (lf 2023603) (lf 2023603))) (node (node (lf 1270064574753816586) (lf 963882479369502796) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11584834534455804051498) (lf 9372062977818008420398) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1794139) (lf 1022418280818081818) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 7969822184643240591382) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499043) (lf 139646903238756) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734412161093) (lf 1080966172667314234) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 1022439172344627238) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408183) (lf 7010609514903689986084) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 990899681301659686) (lf 548883)) (node (lf 3825541159) (lf 112161729380396) (lf 3825541159) (lf 3825541159)) (node (lf 14430052551) (lf 981896875664425036) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 1022435875017654328) (lf 7986798663) (lf 7986798663))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 131955757547606) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415751) (lf 8486511200076538052698) (lf 14027415751) (lf 14027415751)) (node (lf 131957301805228) (lf 6493974566855176880140) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 14161240211) (lf 1144008872412823596) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740197) (lf 9371927868729675431980) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317923927) (lf 1022435872199081998) (lf 65427317923927) (lf 65427317923927)) (node (lf 17114800375) (lf 6789077440436839301140) (lf 17114800375) (lf 17114800375))) (node (node (lf 14832607387) (lf 131948912214021) (lf 14832607387) (lf 14832607387)) (node (lf 12685107373) (lf 9150548929844295155764) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 846764697520144416) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 6125057710773940551712) (lf 3260687) (lf 3260687)))) (node (node (node (lf 172037) (lf 3375445) (lf 999920075367235632) (lf 172037)) (node (lf 3154485291) (lf 123156980039726) (lf 3154485291) (lf 3154485291)) (node (lf 663625) (lf 9372026965513663807564) (lf 663625) (lf 663625)) (node (lf 8121098341) (lf 1130522266342981692) (lf 8121098341) (lf 8121098341))) (node (node (lf 13758505101) (lf 3539327) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 16643981412) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159822) (lf 8855473106447699329120) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958063) (lf 7969822179145682452492) (lf 1958063) (lf 1958063))) (node (node (lf 963853893275631750) (lf 837768495663366196) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228325415) (lf 9371783754641110941742) (lf 4228325415) (lf 4228325415)) (node (lf 135804250415255) (lf 1130517865612050452) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521802424) (lf 990895282047123476) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 990895282853150860) (lf 1117010364258517078) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200551866543) (lf 9150666023434607001652) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603743) (lf 120957017284640) (lf 17114603743) (lf 17114603743)) (node (lf 3244315) (lf 7969822190140798730272) (lf 3244315) (lf 3244315)))) (node (node (node (lf 139271) (lf 3162463) (lf 7969849227131725791292) (lf 139271)) (node (lf 1417261) (lf 139650057355316) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 1080987063388209236) (lf 1663171) (lf 1663171)) (node (lf 811083) (lf 1022425980218163268) (lf 811083) (lf 811083))) (node (node (lf 2214731789) (lf 15033491552) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 9371756731943835041836) (lf 16174686383) (lf 16174686383)) (node (lf 15101206729) (lf 720652912837263372) (lf 15101206729) (lf 15101206729)) (node (lf 811091) (lf 6125012664882062114830) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 1144013269854748679) (lf 12416393367) (lf 12416393367)) (node (lf 8120639529) (lf 8486484154289517969454) (lf 8120639529) (lf 8120639529)) (node (lf 103972048106303450790821912) (lf 1022425977131155478) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114587327) (lf 8191075027137100775446) (lf 17114587327) (lf 17114587327))) (node (node (lf 12013838499) (lf 1035951066443415559) (lf 12013838499) (lf 12013838499)) (node (lf 1450145) (lf 8855401027962940342330) (lf 1450145) (lf 1450145)) (node (lf 123710025212121) (lf 1022439172210409508) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457325) (lf 990906277968871456) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384593) (lf 3359083) (lf 8191327250706466537534) (lf 1384593)) (node (lf 130304007577765) (lf 126457528238156) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 9371927891819419615318) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056363) (lf 120960775381080) (lf 2056363) (lf 2056363))) (node (node (lf 7674638256168252850316) (lf 783720902088310828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 981879282807242796) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 1022439170599796748) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 7674638246268285353998) (lf 1859795) (lf 1859795))) (node (node (lf 14698111123) (lf 1035940073407561804) (lf 14698111123) (lf 14698111123)) (node (lf 11584834533905444192282) (lf 8855274923874838855732) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 50033349713947) (lf 1022424877887946778) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 7969840199041750106134) (lf 3383707) (lf 3383707))) (node (node (lf 810740302977712260) (lf 1080990363466727526) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926090784102505085681668) (lf 963882476215369804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272225) (lf 1022421580829409328) (lf 15101272225) (lf 15101272225)) (node (lf 3277113) (lf 8191201135623248773156) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 6936804530807277813808) (lf 1335429)) (node (lf 335909) (lf 123156845821996) (lf 335909) (lf 335909)) (node (lf 127008023044291) (lf 8486511192379956658252) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846534) (lf 1130525564609478712) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510351) (lf 14630551642) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027382927) (lf 1035947767908565082) (lf 14027382927) (lf 14027382927)) (node (lf 7584210991) (lf 7231862344203410636812) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 95666572001326) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 1080958476085919788) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 1022405086275698708) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 7674566191972782178324) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684894349) (lf 136348502523988) (lf 12684894349) (lf 12684894349)) (node (lf 12685058221) (lf 9371927873127721943092) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1022421579755667488) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 6789149504627947126816) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3359063) (lf 8191201146618365050936) (lf 1220741)) (node (lf 3959775267) (lf 136351119769646) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 117654455763028) (lf 14564270279) (lf 14564270279)) (node (lf 8120999977) (lf 1022439173821022268) (lf 8120999977) (lf 8120999977))) (node (node (lf 1215980696489771014) (lf 12080685108) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 62125695688749) (lf 139653412798566) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 1080990361923141732) (lf 62128917192781) (lf 62128917192781)) (node (lf 7583965233) (lf 7969840193544191967244) (lf 7583965233) (lf 7583965233))) (node (node (lf 1677910037) (lf 963869282075574279) (lf 1677910037) (lf 1677910037)) (node (lf 7986421783) (lf 963865983540953134) (lf 7986421783) (lf 7986421783)) (node (lf 9076798002144061571222) (lf 1022401787874983958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3113068) (lf 8191210134026410508308) (lf 3113068) (lf 3113068))) (node (node (lf 158336117121048) (lf 1008926172224684122) (lf 158336117121048) (lf 158336117121048)) (node (lf 12819308721) (lf 8265060181606887161914) (lf 12819308721) (lf 12819308721)) (node (lf 17114587351) (lf 1130525562998865952) (lf 17114587351) (lf 17114587351)) (node (lf 3244321) (lf 7674692299359418548256) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3490145) (lf 8191246184813662093372) (lf 598033)) (node (lf 33538393350157) (lf 119859250413626) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504331) (lf 136347495727188) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 1022439174357893188) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 16107044869) (lf 5436088337) (lf 5436088337)) (node (lf 16174686377) (lf 8264979109117012951084) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 1022408384273760268) (lf 16174948497) (lf 16174948497)) (node (lf 2023669) (lf 6493974567954688507918) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 981886982274367546) (lf 14563877013) (lf 14563877013)) (node (lf 12416622761) (lf 8486511175887282241582) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043081) (lf 1022435872735952918) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089185) (lf 7674593214670058078230) (lf 2089185) (lf 2089185))) (node (node (lf 8338730055520019054755) (lf 1144037459715145824) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97322144410151951708749891) (lf 981886980059775034) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321433) (lf 1022420480646676518) (lf 15101321433) (lf 15101321433)) (node (lf 3178801) (lf 6789194542823244169252) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1646761) (lf 3375473) (lf 8191327254005001420868) (lf 1646761)) (node (lf 103915460010125) (lf 14362001492) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 9371954913417183887446) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194661) (lf 1130525566756962392) (lf 7584194661) (lf 7584194661))) (node (node (lf 3422724115) (lf 981879285692973100) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834789) (lf 1116987273641623596) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698569875) (lf 720654012348891150) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 7969822180245194080270) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073868947) (lf 1080976069815566412) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 8265060178308352278580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558295504352788506) (lf 1022435873004388378) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 990899680227917846) (lf 3260681) (lf 3260681))) (node (node (lf 6912598055) (lf 1144040758115811430) (lf 6912598055) (lf 6912598055)) (node (lf 112713432342723) (lf 1035940071327039564) (lf 112713432342723) (lf 112713432342723)) (node (lf 827491) (lf 1130517867491098672) (lf 827491) (lf 827491)) (node (lf 3440955) (lf 990910676283883556) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3309885) (lf 990888686185218086) (lf 155653)) (node (lf 8486285992611741450374) (lf 1144050653250650117) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 8265105227498765598796) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 1022420481854636088) (lf 1859779) (lf 1859779))) (node (node (lf 2885787659) (lf 3391859) (lf 990910679236673616) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 16107044948) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 8855473100950141190230) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693645) (lf 6493893502061884063756) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 1035922481355735084) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 8855401020266358947884) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522516036) (lf 1022418280012775438) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 991351) (lf 7305793436785970806798) (lf 991351) (lf 991351))) (node (node (lf 12684894363) (lf 1144026464598868044) (lf 12684894363) (lf 12684894363)) (node (lf 1548349) (lf 1080962874132299828) (lf 1548349) (lf 1548349)) (node (lf 121510733373595) (lf 1022408385615937568) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 990910675344359446) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3457357) (lf 990895283926171696) (lf 1335435)) (node (lf 11879653543) (lf 139649520484396) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1080976068271964236) (lf 5436416071) (lf 5436416071)) (node (lf 7584145509) (lf 891816086956720188) (lf 7584145509) (lf 7584145509))) (node (node (lf 9887797105876965343236) (lf 3539325) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105904807) (lf 15033204832) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966939791) (lf 9150621008329054142554) (lf 14966939791) (lf 14966939791)) (node (lf 1974511) (lf 990883186882166796) (lf 1974511) (lf 1974511))) (node (node (lf 12147957909) (lf 1080959577006932014) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 9372026947921477763116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1022418280415428628) (lf 119311441748167) (lf 119311441748167)) (node (lf 8120901689) (lf 990882087907393556) (lf 8120901689) (lf 8120901689))) (node (node (lf 14832607381) (lf 1008923973335646294) (lf 14832607381) (lf 14832607381)) (node (lf 4228341807) (lf 1035926877187637300) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701911) (lf 1022425977802244128) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 8191102054232423186464) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3277145) (lf 990906279579484216) (lf 188423)) (node (lf 11611234443) (lf 117659824472116) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1008926169741606996) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 1130517868430622782) (lf 909421) (lf 909421))) (node (node (lf 11745222795) (lf 1106004) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 8264925065921484406828) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716465226405969936) (lf 9372026979807314968678) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177905) (lf 990906276626694156) (lf 16175177905) (lf 16175177905))) (node (node (lf 3825410069) (lf 98965107015732) (lf 3825410069) (lf 3825410069)) (node (lf 7986274327) (lf 1144009971320127534) (lf 7986274327) (lf 7986274327)) (node (lf 53332287348821) (lf 1022413882503069718) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 7010456384819777716246) (lf 2089087) (lf 2089087))) (node (node (lf 1843361) (lf 1080983766262743130) (lf 1843361) (lf 1843361)) (node (lf 12685090993) (lf 1008908577555513402) (lf 12685090993) (lf 12685090993)) (node (lf 53332689952801) (lf 1022420480512458788) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 7674701306558673305632) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384583) (lf 3506533) (lf 8191327249606954909756) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 136351925076026) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386436) (lf 1117024657037197396) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958115) (lf 1022439174492110918) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 16644087928) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 7896125292435443646508) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1022421578413490188) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 6936714440123032567822) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 1116994971095728186) (lf 1269787) (lf 1269787)) (node (lf 1116994424494424216) (lf 8855473078959908634670) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117012018962432152) (lf 1130491477735243802) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139654621692128) (lf 7969786155846221561878) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 88253503491431971867082756) (lf 131950455947364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 8855446063959214129210) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 1022435873809694758) (lf 15101305049) (lf 15101305049)) (node (lf 3375413) (lf 7674674287159932289060) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 7969840207837843128358) (lf 155659)) (node (lf 1384489) (lf 95669054717996) (lf 1384489) (lf 1384489)) (node (lf 12027736550504451858438) (lf 9150548943038434689100) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 6778560549) (lf 1022425979412856888) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 123159664394326) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132620) (lf 9372026971011221946454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177933) (lf 990869992742436876) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 1144008871808172037) (lf 12013723795) (lf 12013723795)) (node (lf 11363446580124630417428) (lf 981879283478380588) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761367) (lf 1022425976594284558) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 990910674807488526) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832328853) (lf 123154362794068) (lf 14832328853) (lf 14832328853)) (node (lf 4094074925) (lf 8265105214304626065460) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675162) (lf 828750299010629664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 7010510430214329516058) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3244369) (lf 990906279042613296) (lf 1597603)) (node (lf 12416589993) (lf 11677630510) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 9150621000632472748108) (lf 5973286981) (lf 5973286981)) (node (lf 7584145449) (lf 1130517868296405052) (lf 7584145449) (lf 7584145449))) (node (node (lf 11610988683) (lf 3441023) (lf 11610988683) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 139653010145376) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159878) (lf 1035951066443448416) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911023) (lf 990888684440387596) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777027746147745798) (lf 1144009971790233646) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424645268) (lf 7896044228741662457902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 1130507970007253012) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712114393) (lf 990893083023835156) (lf 16712114393) (lf 16712114393))) (node (node (lf 990895282853200020) (lf 1035945571099918422) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819325103) (lf 8855473082258443518004) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 972865487086747680) (lf 15101321435) (lf 15101321435)) (node (lf 3326231) (lf 8191147090228696973344) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3440987) (lf 999920075904106552) (lf 1237127)) (node (lf 12550758563) (lf 126455917625396) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 1144034160575987796) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 124809335259198) (lf 909411) (lf 909411))) (node (node (lf 2214731791) (lf 14630821978) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849709) (lf 8264952087519248678956) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206733) (lf 1022398488668962828) (lf 15101206733) (lf 15101206733)) (node (lf 974947) (lf 6124994650483552600078) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 1080962875541815348) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 9150548926545760272430) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 1022421579084578838) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884026638398) (lf 7674566193072293806102) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 87650737709102135901454371) (lf 1144034161046044762) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12416589985) (lf 8043744288718243676218) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401457250336) (lf 1022431475628900388) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326247) (lf 7305793446681575456800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1384581) (lf 3260777) (lf 990906279982137406) (lf 1384581)) (node (lf 95119232770189) (lf 119860458373196) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531337228) (lf 981902373222563926) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1859787) (lf 138003474939984) (lf 1859787) (lf 1859787))) (node (node (lf 11879587985) (lf 17046741118) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 8855355984270085161004) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1130517865075179532) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 7969741115451901263886) (lf 2056419) (lf 2056419))) (node (node (lf 1270064576834265106) (lf 963882479503720524) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 11584834534455804051482) (lf 7896044232040197341236) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909905995) (lf 846761398985261082) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 990893083158052886) (lf 3260675) (lf 3260675))) (node (node (lf 99517413531813) (lf 139646433263623) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505183301) (lf 1144016568390025274) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101304993) (lf 1022418282294476848) (lf 15101304993) (lf 15101304993)) (node (lf 3424567) (lf 7674692301558441803812) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 990910676418101286) (lf 77978150488493595035746308)) (node (lf 335911) (lf 11543412780) (lf 335911) (lf 335911)) (node (lf 15503794375) (lf 8486484170782192386124) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 120958627897400) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 136353804124246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966989003) (lf 8855446081551400173658) (lf 14966989003) (lf 14966989003)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 810743599364210734) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 8855446056262632734764) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 124809334865934) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 7969669061156398088212) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805747853) (lf 131950321729620) (lf 10805747853) (lf 10805747853)) (node (lf 1548475) (lf 9371909858729212428340) (lf 1548475) (lf 1548475)) (node (lf 123709890977997) (lf 1022420480244023328) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293455) (lf 7010501426313609642016) (lf 3293455) (lf 3293455)))) (node (node (node (lf 303109) (lf 3424597) (lf 7674692312553558081592) (lf 303109)) (node (lf 3959791659) (lf 11677761582) (lf 3959791659) (lf 3959791659)) (node (lf 729161) (lf 9372062994310682837068) (lf 729161) (lf 729161)) (node (lf 7584129097) (lf 120958896332860) (lf 7584129097) (lf 7584129097))) (node (node (lf 13758734477) (lf 11543814188) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715618958) (lf 17046683748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065127054) (lf 9371981940512506298464) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1974385) (lf 990893082486964236) (lf 1974385) (lf 1974385))) (node (node (lf 117657945956486) (lf 918833288956182580) (lf 117657945956486) (lf 117657945956486)) (node (lf 4228325399) (lf 8265060175009817395246) (lf 4228325399) (lf 4228325399)) (node (lf 122609976533143) (lf 1022435872601735188) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 8191201126827155750932) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 1117010364392734806) (lf 1318945) (lf 1318945)) (node (lf 139650796044462) (lf 9372026952319524274228) (lf 139650796044462) (lf 139650796044462)) (node (lf 14967070935) (lf 124809335013408) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 990893083829141536) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335879) (lf 3318163) (lf 990896384243122236) (lf 335879)) (node (lf 24741897609229) (lf 112162668904506) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794251) (lf 1144037459110920276) (lf 1794251) (lf 1794251)) (node (lf 811051) (lf 1022431477776384068) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 15435874309) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 7527109346167288709164) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 1022405085738827788) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 6493947546356924235790) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 1144013270459334708) (lf 14563877015) (lf 14563877015)) (node (lf 8120639513) (lf 8855419035764380090414) (lf 8120639513) (lf 8120639513)) (node (lf 103972048137830297584074776) (lf 1022431474689376278) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9408965512754617893054) (lf 6936714444521079078934) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11476983971) (lf 1080987063388209159) (lf 11476983971) (lf 11476983971)) (node (lf 855787295642878112) (lf 9150548933142830039098) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101321437) (lf 1022413883576811558) (lf 15101321437) (lf 15101321437)) (node (lf 3522861) (lf 990910676015448096) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646737) (lf 3391851) (lf 999920076306759742) (lf 1646737)) (node (lf 103915728511117) (lf 131955086458956) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 1008923970986836054) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 124809335472216) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 837764097616855084) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 1008900880974118956) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134467) (lf 1130525561656688652) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 990888684574605326) (lf 1859763) (lf 1859763))) (node (node (lf 12550627467) (lf 1035940073541779532) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 9371783757939645825076) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558297154224275530) (lf 1022425977399590938) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178761) (lf 8191201127926667378710) (lf 3178761) (lf 3178761))) (node (node (lf 810742502000967812) (lf 1117019160351539302) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 981896874993287244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101206689) (lf 1022424879364341808) (lf 15101206689) (lf 15101206689)) (node (lf 3309881) (lf 7674701308757696561188) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 7969822198936891752496) (lf 1138823)) (node (lf 3825606697) (lf 11543543852) (lf 3825606697) (lf 3825606697)) (node (lf 15503909063) (lf 8855446073854818779212) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720846502) (lf 1022421581634715708) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 126458467762266) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040845521) (lf 1080983764853358682) (lf 16040845521) (lf 16040845521)) (node (lf 8523735143) (lf 7674584201973245181964) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182981044251920580612) (lf 981880385204600878) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973625493) (lf 1144008871808630828) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1130491477332590612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 7969714097152671875092) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832377997) (lf 139646433132549) (lf 14832377997) (lf 14832377997)) (node (lf 1548469) (lf 1008905279289163828) (lf 1548469) (lf 1548469)) (node (lf 123160135155916) (lf 1130507970812559392) (lf 123160135155916) (lf 123160135155916)) (node (lf 3227925) (lf 7010510433512864399392) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1351813) (lf 3424599) (lf 7674701319752812838968) (lf 1351813)) (node (lf 3959775243) (lf 139649654702126) (lf 3959775243) (lf 3959775243)) (node (lf 14027399365) (lf 1035945568885194836) (lf 14027399365) (lf 14027399365)) (node (lf 8121098281) (lf 1130525564877914172) (lf 8121098281) (lf 8121098281))) (node (node (lf 9961448974183116652550) (lf 12483338298) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 136355548954736) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750395921) (lf 1117019159478976612) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510795824) (lf 7674701295563557027852) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797335) (lf 981883683739484212) (lf 2214797335) (lf 2214797335)) (node (lf 4228276247) (lf 1008901980485746734) (lf 4228276247) (lf 4228276247)) (node (lf 9076770979996205891734) (lf 1022405086409916438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25502253116) (lf 990906277163565076) (lf 25502253116) (lf 25502253116))) (node (node (lf 158336117121040) (lf 1008926172358901850) (lf 158336117121040) (lf 158336117121040)) (node (lf 12819308705) (lf 918836585276473402) (lf 12819308705) (lf 12819308705)) (node (lf 1144037465621479638) (lf 1022408385884373028) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277089) (lf 7969840204539308245024) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335897) (lf 3514795) (lf 7969930291925018607676) (lf 335897)) (node (lf 33538124849165) (lf 123157785346106) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 139646433263700) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 1130525565414785092) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 16107217008) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 8855274919476792344620) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556937) (lf 1022413881831981068) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056437) (lf 7010483402019495477262) (lf 2056437) (lf 2056437))) (node (node (lf 12416458905) (lf 102261292744709) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 8855446057362144362542) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043033) (lf 124809334931478) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712081633) (lf 990883187553255446) (lf 16712081633) (lf 16712081633))) (node (node (lf 1351717) (lf 126452763508836) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 8855419042361449857082) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 1022421580158320678) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 7969786163542802956324) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7379454317793767374980) (lf 3408241) (lf 999920076709412932) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 14630469716) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1035945568885309526) (lf 130306155323533) (lf 130306155323533)) (node (lf 925805) (lf 124809469722718) (lf 925805) (lf 925805))) (node (node (lf 5570207763) (lf 981879285827190828) (lf 5570207763) (lf 5570207763)) (node (lf 33538661834773) (lf 1144008871808499756) (lf 33538661834773) (lf 33538661834773)) (node (lf 981902380672499858) (lf 1022405085873045518) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 990893082621181966) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868939) (lf 1117004866700378188) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029082) (lf 9371864822732938641460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350227) (lf 1130522264061280282) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293449) (lf 8191237156723686408214) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 1144040757645852679) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 1080976068271833164) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843875) (lf 1022435874480783408) (lf 843875) (lf 843875)) (node (lf 3506491) (lf 8191327236412815376420) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 7674674288259443916838) (lf 90119)) (node (lf 1035920284480454790) (lf 1144050653720461432) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12027664485213765386246) (lf 963882477154910284) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859747) (lf 1022421581366280248) (lf 1859747) (lf 1859747))) (node (node (lf 1812062219) (lf 3424627) (lf 999920077514719312) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 16643981396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 9150621006130030886998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 6936615359831718608908) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 1080958476085460999) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 9150548925446248644652) (lf 33538661720085) (lf 33538661720085)) (node (lf 1531272257522515988) (lf 846754801915494414) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800679) (lf 7969885230639977381902) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832378011) (lf 117656804573268) (lf 14832378011) (lf 14832378011)) (node (lf 33539064504365) (lf 1116991671688134708) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245066907) (lf 792721501991600160) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 8191327228716233981974) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3490125) (lf 7969849220534656024624) (lf 1597579)) (node (lf 12416524455) (lf 98967723868206) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 1117004865827799116) (lf 5973286983) (lf 5973286983)) (node (lf 8121016421) (lf 1022425979681292348) (lf 8121016421) (lf 8121016421))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 126458870415456) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966907023) (lf 9371981937213971415130) (lf 14966907023) (lf 14966907023)) (node (lf 16175194287) (lf 7231916387398939181068) (lf 16175194287) (lf 16175194287))) (node (node (lf 810731505810817156) (lf 1116988374025961518) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 9372062976718496792620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 846758100450377748) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693419988264353848) (lf 7231952420594004721684) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14832607373) (lf 117654455762951) (lf 14832607373) (lf 14832607373)) (node (lf 8523341883) (lf 1080962874132430900) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 936836690067718176) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 7010555469509138186272) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3293529) (lf 8191291218610912624696) (lf 319495)) (node (lf 11745452195) (lf 119858847760436) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 119853479051348) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 972881979761164350) (lf 893027) (lf 893027))) (node (node (lf 783705509597364358) (lf 14362386518) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914660876304) (lf 9371729710346070769708) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396716473473078722576) (lf 9372063008604333998182) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057660081) (lf 990910674673270796) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893717) (lf 1035926879268028468) (lf 5972893717) (lf 5972893717)) (node (lf 11437512784544570687526) (lf 8043744282121173909550) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 66526426882133) (lf 1022418280549646358) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640414) (lf 6125039690877872898070) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1335331) (lf 1080983766396960858) (lf 1335331) (lf 1335331)) (node (lf 1548473) (lf 102261292957754) (lf 1548473) (lf 1548473)) (node (lf 53332287299617) (lf 1022421580024102948) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260709) (lf 7969849211738563002400) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646727) (lf 3424615) (lf 999920076172542012) (lf 1646727)) (node (lf 97318390292645) (lf 139650460008506) (lf 97318390292645) (lf 97318390292645)) (node (lf 12248998395249496195084) (lf 1144046255204073556) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056431) (lf 1022435876628267088) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 16643981319) (lf 10805715085) (lf 10805715085)) (node (lf 483379) (lf 8043699245025388494892) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 1022424876948422668) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7305649321597894688782) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 1144016568389681157) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 9371981913024715604014) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843141784) (lf 1022408385213284378) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3162371) (lf 8191147084731138834454) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 136347495727111) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505150531) (lf 9371954898024021098554) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890961569) (lf 120957419937830) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424565) (lf 7969822192339821985828) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 7674701309857208188966) (lf 548875)) (node (lf 2751782949) (lf 98967589650476) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504384708614) (lf 9371909871923351961676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13134568224772871192612) (lf 1022431476971077688) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 14362116182) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 9372062999808240975958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 7969669056758351577100) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 1144008872278605868) (lf 14161207443) (lf 14161207443)) (node (lf 11363464594523139899412) (lf 8486484153190006341676) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 52232775721043) (lf 1022431474152505358) (lf 52232775721043) (lf 52232775721043)) (node (lf 974951) (lf 999920073085534222) (lf 974951) (lf 974951))) (node (node (lf 12684845197) (lf 8926298196) (lf 12684845197) (lf 12684845197)) (node (lf 1423171021246464044) (lf 963869283015376948) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9224371956933029609626) (lf 1022418281220735008) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 7010555466210603302938) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 990910677089189936) (lf 7158066364012550996100)) (node (lf 828759099802173604) (lf 117659421818926) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 598085) (lf 9371981929517390020684) (lf 598085) (lf 598085)) (node (lf 8121016393) (lf 972880880249536572) (lf 8121016393) (lf 8121016393))) (node (node (lf 13758472331) (lf 3473791) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 15435874404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 999913480043151502) (lf 1080987063388242016) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2089199) (lf 8191147079233580695564) (lf 2089199) (lf 2089199))) (node (node (lf 118207768879251) (lf 1144009971319816199) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228325427) (lf 8264979110216524578862) (lf 4228325427) (lf 4228325427)) (node (lf 135804250415303) (lf 1022424877485293588) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114361) (lf 7231970434992514236436) (lf 16712114361) (lf 16712114361))) (node (node (lf 990895282853200012) (lf 1080981567239487574) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 17114325179) (lf 9150620987438333214772) (lf 17114325179) (lf 17114325179)) (node (lf 15101321431) (lf 1022435873407041568) (lf 15101321431) (lf 15101321431)) (node (lf 3162395) (lf 7010591498306157215776) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1368199) (lf 3473755) (lf 7231979464182001549372) (lf 1368199)) (node (lf 12550758539) (lf 131953475846196) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 123152013983828) (lf 14698520779) (lf 14698520779)) (node (lf 909387) (lf 138003474792510) (lf 909387) (lf 909387))) (node (node (lf 3288473615) (lf 14630838362) (lf 3288473615) (lf 3288473615)) (node (lf 11879702697) (lf 810742497637990444) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 1022399588180606988) (lf 16174948557) (lf 16174948557)) (node (lf 974931) (lf 7305586271203111387150) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 1144013269854748677) (lf 10268893333) (lf 10268893333)) (node (lf 3825639465) (lf 9371909855430677545006) (lf 3825639465) (lf 3825639465)) (node (lf 66526426865689) (lf 1130507970141470742) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884494345342271550) (lf 7969714098252183502870) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 11208532131) (lf 123152013983751) (lf 11208532131) (lf 11208532131)) (node (lf 1515697) (lf 8265105217603160948794) (lf 1515697) (lf 1515697)) (node (lf 12986944728738332016672) (lf 1022435873675477028) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375405) (lf 990899680899006496) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3309929) (lf 8191291221909447508030) (lf 1646725)) (node (lf 103915728511141) (lf 123158993305676) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 8855419057754612645974) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 1022439175163199568) (lf 1859755) (lf 1859755))) (node (node (lf 14027071633) (lf 17046683655) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 9371864818334892130348) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 1022435872064864268) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 990883187016384526) (lf 2056403) (lf 2056403))) (node (node (lf 1270064576834265098) (lf 1008918475777507404) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 11584834534455803985946) (lf 8264979113515059462196) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52232909905947) (lf 1022420479841370138) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 8191183113528157863958) (lf 3416479) (lf 3416479))) (node (node (lf 6641602578041397330052) (lf 139647037456484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 9372026955618059157562) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101272273) (lf 846773493613166640) (lf 15101272273) (lf 15101272273)) (node (lf 3473719) (lf 7969840206738331500580) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 8191327237512327004198) (lf 1138821)) (node (lf 3288670245) (lf 117659287601196) (lf 3288670245) (lf 3288670245)) (node (lf 14430036163) (lf 9150566957436944203852) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563297027211302) (lf 124809335210040) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 139652339056726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027415695) (lf 9150593986731289870426) (lf 14027415695) (lf 14027415695)) (node (lf 7584211047) (lf 990879888347234316) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 837765197128482862) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 9371954890327439704108) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1022439170734014478) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 6789122476433113088020) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684894357) (lf 131948912214023) (lf 12684894357) (lf 12684894357)) (node (lf 12685107381) (lf 8265123228703135580212) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 1130506871300915232) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 7674584212968361459744) (lf 3326223) (lf 3326223)))) (node (node (node (lf 565253) (lf 3473749) (lf 7969840217733447778360) (lf 565253)) (node (lf 3020251147) (lf 126455514972206) (lf 3020251147) (lf 3020251147)) (node (lf 13490512069) (lf 981902372551442516) (lf 13490512069) (lf 13490512069)) (node (lf 7584129065) (lf 124809335242812) (lf 7584129065) (lf 7584129065))) (node (node (lf 7527046280383705464964) (lf 11678031918) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 131956831289446) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770662473870) (lf 9372026976508780085344) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584211025) (lf 7010609501709550452748) (lf 7584211025) (lf 7584211025))) (node (node (lf 117657878806662) (lf 98964972666932) (lf 117657878806662) (lf 117657878806662)) (node (lf 7986470969) (lf 9150503890549486485550) (lf 7986470969) (lf 7986470969)) (node (lf 9076798002144061571270) (lf 124809334915092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 7969849205141493235732) (lf 2056411) (lf 2056411))) (node (node (lf 158331889188880) (lf 1144031962022789206) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819341473) (lf 9372062981116543303732) (lf 12819341473) (lf 12819341473)) (node (lf 140202699612375) (lf 138003474546720) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178785) (lf 8191183119025716002848) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204817) (lf 3375457) (lf 990899682778054716) (lf 204817)) (node (lf 33538393350181) (lf 12482936890) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663115) (lf 126450683117652) (lf 1663115) (lf 1663115)) (node (lf 614443) (lf 1022435875822960708) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 15436128358) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 837764094328520748) (lf 11879686289) (lf 11879686289)) (node (lf 16175079633) (lf 1130491476795719692) (lf 16175079633) (lf 16175079633)) (node (lf 679987) (lf 7010456380421731205134) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 918836587491065914) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119897) (lf 9371927869829187059758) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297449857048) (lf 1130517865746268182) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089209) (lf 8191093041535610290198) (lf 2089209) (lf 2089209))) (node (node (lf 12013854883) (lf 1080987064931844192) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 9371909862027747311674) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 1022418281623388198) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408175) (lf 8191327234213792120864) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384601) (lf 3457387) (lf 7969930296323065118788) (lf 1384601)) (node (lf 130304812916909) (lf 136353133035596) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 8486511197877514797142) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 138003475005528) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1543675923) (lf 837764092583575559) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 94564711563308) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1022398488803180558) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8191147080333092323342) (lf 1728691) (lf 1728691))) (node (node (lf 14698111115) (lf 1080976069681348684) (lf 14698111115) (lf 14698111115)) (node (lf 105015911211163) (lf 918833285667848244) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 1022431474957811738) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211529) (lf 7674701301061115166742) (lf 3211529) (lf 3211529))) (node (node (lf 810742502202318980) (lf 1117019160485757030) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 97926681115941660810297348) (lf 1008918473160163404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 1022425978875985968) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3359035) (lf 990896382632509476) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 990893084902883376) (lf 1204359)) (node (lf 401449) (lf 126455380754476) (lf 401449) (lf 401449)) (node (lf 8486466154191170060422) (lf 9150593979034708475980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071983720075411622) (lf 1130507972691607612) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 131956025983066) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988943) (lf 1117012562409193562) (lf 14966988943) (lf 14966988943)) (node (lf 7449927727) (lf 7969732107153134878732) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981059645284720644) (lf 1008901982968873006) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702591025301) (lf 8855473077860397006892) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1022407285298987028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050661371723990) (lf 990879888884105236) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14832607393) (lf 139646903238740) (lf 14832607393) (lf 14832607393)) (node (lf 1548461) (lf 8486511179185817124916) (lf 1548461) (lf 1548461)) (node (lf 1826911) (lf 882793494539173920) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 7674593220167616217120) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3178841) (lf 990896383974686776) (lf 1613957)) (node (lf 11745468587) (lf 102266661453876) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 1080981565829988436) (lf 14564270277) (lf 14564270277)) (node (lf 13282160192310947151912) (lf 1022424880303865918) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1215997189231337478) (lf 12483354682) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 11215841098488869093392) (lf 139654083887216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843418129) (lf 1144040757645852772) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194321) (lf 990896381021896716) (lf 16175194321) (lf 16175194321))) (node (node (lf 3825410071) (lf 1008905279020367879) (lf 3825410071) (lf 3825410071)) (node (lf 3422871575) (lf 95664223191086) (lf 3422871575) (lf 3422871575)) (node (lf 9076798002144061472918) (lf 1130491477466808342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3113020) (lf 990910675210141716) (lf 3113020) (lf 3113020))) (node (node (lf 1297089471455625232) (lf 119853479051269) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564857) (lf 8855355991966666555450) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 1022413883442593828) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 990895282852429856) (lf 3326241) (lf 3326241)))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 990906279847919676) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 12483067962) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 1080990361923141716) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056429) (lf 1022431477910601798) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 16107044871) (lf 9731956877) (lf 9731956877)) (node (lf 8855234388183685070992) (lf 9150422824656682041388) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579145) (lf 1022418279878557708) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 7674566188674247294990) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 102263507681338) (lf 14563942553) (lf 14563942553)) (node (lf 16711622837) (lf 9371954891426951331886) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454570696) (lf 1022439171270885398) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2040049) (lf 8191102048734865047574) (lf 2040049) (lf 2040049))) (node (node (lf 55528894275619) (lf 126452897726564) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 9371927876426256826426) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 1022424878693253158) (lf 15101321425) (lf 15101321425)) (node (lf 3244337) (lf 8191147092427720228900) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3457393) (lf 7969930297422576746566) (lf 1138699)) (node (lf 6936768500368374268044) (lf 15033172052) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 1080981565830103126) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 138003609256030) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812127763) (lf 94566926286892) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 8043744281021662281772) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 1022407284896333838) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 7010609502809062080526) (lf 8523817079) (lf 8523817079))) (node (node (lf 981886983751221386) (lf 1144026463994478597) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 963869282075836468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350171) (lf 124809334964250) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 990900779739562006) (lf 3326217) (lf 3326217))) (node (node (lf 96218610196643) (lf 1144040758250029158) (lf 96218610196643) (lf 96218610196643)) (node (lf 109964384813188) (lf 1117004865827668044) (lf 109964384813188) (lf 109964384813188)) (node (lf 811075) (lf 124809335144496) (lf 811075) (lf 811075)) (node (lf 3522875) (lf 6789194543922755797030) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 990893084231794726) (lf 155655)) (node (lf 1035923583082487942) (lf 1144050653250650119) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12027736542807803314182) (lf 8486466156383682871372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 882806688678707256) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885902347) (lf 3506547) (lf 999920078051590232) (lf 2885902347)) (node (lf 8707709976289488437388) (lf 17046683732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 9371981935014948159574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893005) (lf 7674485122781442850828) (lf 893005) (lf 893005))) (node (node (lf 14161191059) (lf 1116987274514333740) (lf 14161191059) (lf 14161191059)) (node (lf 11363464596172608782372) (lf 9371909854331165917228) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1531270608053633044) (lf 1022420479036063758) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800663) (lf 990900779202691086) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094669) (lf 119855827861588) (lf 10403094669) (lf 10403094669)) (node (lf 4094124085) (lf 1144013269855010868) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 1022413883174158368) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 999920073622405142) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3178833) (lf 990896383437815856) (lf 1335443)) (node (lf 11879653541) (lf 102266258800686) (lf 11879653541) (lf 11879653541)) (node (lf 598087) (lf 1144026463994675276) (lf 598087) (lf 598087)) (node (lf 6913040457) (lf 936852083230507068) (lf 6913040457) (lf 6913040457))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015105904783) (lf 131956428636256) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040648847) (lf 9150666044325327929434) (lf 16040648847) (lf 16040648847)) (node (lf 17114718439) (lf 7674638245168773726220) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 1116988374160179246) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 6862999539014284247086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1022420479438716948) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130777) (lf 7674674278363839266836) (lf 16712130777) (lf 16712130777))) (node (node (lf 846764701211852940) (lf 117656804687958) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823216705583) (lf 1116991671688265780) (lf 69823216705583) (lf 69823216705583)) (node (lf 1576329145255452758) (lf 1022431475360464928) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3227927) (lf 7674638256163890004000) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3359067) (lf 990910677626060856) (lf 581639)) (node (lf 12550791339) (lf 123157382692916) (lf 12550791339) (lf 12550791339)) (node (lf 6107521035) (lf 1080983764853276756) (lf 6107521035) (lf 6107521035)) (node (lf 893003) (lf 1022435875420307518) (lf 893003) (lf 893003))) (node (node (lf 1187857) (lf 14362001415) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 7527082324569524437036) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553901350691461164236816) (lf 138001326563388) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16174948529) (lf 8191327223218675843084) (lf 16174948529) (lf 16174948529))) (node (node (lf 3825475609) (lf 1035926877187244039) (lf 3825475609) (lf 3825475609)) (node (lf 11437512781245633052694) (lf 8265105211006091182126) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 66526963769431) (lf 846759199962005526) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640382) (lf 6789122477532624715798) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2617548835) (lf 1117012563281772634) (lf 2617548835) (lf 2617548835)) (node (lf 1548465) (lf 1080966172667183162) (lf 1548465) (lf 1548465)) (node (lf 1585320401457315920) (lf 1022424878559035428) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 990896382364074016) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187973) (lf 3457383) (lf 7674728344649111994430) (lf 1187973)) (node (lf 103915728511147) (lf 13690896460) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531386380) (lf 1144050653250650196) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958091) (lf 1130522267685158992) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 16644104312) (lf 11879456909) (lf 11879456909)) (node (lf 417827) (lf 8265060173910305767468) (lf 417827) (lf 417827)) (node (lf 6107603027) (lf 1022425976460066828) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 6936723447322287325198) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707979) (lf 1144016568860000314) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638710399003) (lf 9372026949020989390894) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454455960) (lf 1022413882771505178) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3195139) (lf 7674674279463350894614) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414891845003001860) (lf 139646433263621) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042021443) (lf 1035930175722520634) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305041) (lf 124809335062566) (lf 15101305041) (lf 15101305041)) (node (lf 3473717) (lf 990893084097576996) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 990896382766727206) (lf 286739)) (node (lf 3288670247) (lf 102266124582956) (lf 3288670247) (lf 3288670247)) (node (lf 13490512067) (lf 8265123241897275113548) (lf 13490512067) (lf 13490512067)) (node (lf 1892455) (lf 1130517868027969592) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 126458199326806) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898083468) (lf 1008926170010091610) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 8191029985643268849676) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 1144008871808172039) (lf 12013756563) (lf 12013756563)) (node (lf 11363464596172608667668) (lf 8855419034664868462636) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 52232775721031) (lf 972855591482097678) (lf 52232775721031) (lf 52232775721031)) (node (lf 974935) (lf 5903633724897170210836) (lf 974935) (lf 974935))) (node (node (lf 14832328845) (lf 126452897726548) (lf 14832328845) (lf 14832328845)) (node (lf 12685107381) (lf 8855401024664405458996) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 1130504672277626912) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 999920073890840602) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106501) (lf 3342673) (lf 8191327243009885143088) (lf 106501)) (node (lf 1400875) (lf 119858445107246) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 9150666036628746534988) (lf 5973352521) (lf 5973352521)) (node (lf 8121016361) (lf 1022435875286089788) (lf 8121016361) (lf 8121016361))) (node (node (lf 11611021453) (lf 3506559) (lf 11611021453) (lf 11611021453)) (node (lf 8781442908838841073806) (lf 16107044964) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074081079438) (lf 1144037459110953056) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718383) (lf 7231952416195958210572) (lf 17114718383) (lf 17114718383))) (node (node (lf 83573018345606) (lf 1144009971924451374) (lf 83573018345606) (lf 83573018345606)) (node (lf 3825623063) (lf 8855274920576303972398) (lf 3825623063) (lf 3825623063)) (node (lf 119311441649815) (lf 1022431474555158548) (lf 119311441649815) (lf 119311441649815)) (node (lf 16711884985) (lf 7674692292762348781588) (lf 16711884985) (lf 16711884985))) (node (node (lf 990895282450497676) (lf 1080981567373705302) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17114325167) (lf 9371981916323250487348) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862871) (lf 1130522264463933472) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195163) (lf 7674674284960909033504) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1630343) (lf 3490139) (lf 7674701321951836094524) (lf 1630343)) (node (lf 6862972516324592599178) (lf 136351522422836) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980235) (lf 1035951066443415636) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 1130525565012131902) (lf 909355) (lf 909355))) (node (node (lf 5435957263) (lf 15033475168) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 8486313016404165951532) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1022401787203895308) (lf 14027432081) (lf 14027432081)) (node (lf 974899) (lf 8191029986742780477454) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 1144013270325116980) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 8265123225404600696878) (lf 8120639541) (lf 8120639541)) (node (lf 103971162662587912732344344) (lf 1022424877619511318) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114718431) (lf 990879889018322966) (lf 17114718431) (lf 17114718431))) (node (node (lf 11476967587) (lf 123154362826848) (lf 11476967587) (lf 11476967587)) (node (lf 1515681) (lf 963872581550260282) (lf 1515681) (lf 1515681)) (node (lf 1585320401054597152) (lf 124809335046180) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440941) (lf 990900780410650656) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253521) (lf 3342697) (lf 990910678028714046) (lf 1253521)) (node (lf 97318390243469) (lf 13691027532) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 9150566962934502342742) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 1130525566220091472) (lf 2056395) (lf 2056395))) (node (node (lf 14027202705) (lf 17046757502) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 963864884029325356) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 124809334849548) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 6936768483318561112078) (lf 2056371) (lf 2056371))) (node (node (lf 12550627475) (lf 112156897542151) (lf 12550627475) (lf 12550627475)) (node (lf 11584825526706189451290) (lf 837768493448773684) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232909840411) (lf 1022421579353014298) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7305757412386998288406) (lf 3514795) (lf 3514795))) (node (node (lf 774711505958748292) (lf 1080990363332509798) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55531042086981) (lf 9372062984415078187066) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 1022420481317765168) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227961) (lf 990895283120865316) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 999920074696146982) (lf 1204357)) (node (lf 3825541157) (lf 119858310889516) (lf 3825541157) (lf 3825541157)) (node (lf 15503777987) (lf 1008918473428697164) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 1022439173552586808) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 123159932829786) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966988999) (lf 9371954915616207143002) (lf 14966988999) (lf 14966988999)) (node (lf 8523751535) (lf 8191075021639542636556) (lf 8523751535) (lf 8523751535))) (node (node (lf 46732801155093) (lf 95666437783598) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 1035922479141126188) (lf 103916265447589) (lf 103916265447589)) (node (lf 65427317907527) (lf 1022399588717477908) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783975) (lf 7010483405318030360596) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832378005) (lf 136347495596039) (lf 14832378005) (lf 14832378005)) (node (lf 12685107373) (lf 8855419039062914973748) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 855771896774901792) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 990882088712699936) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3490133) (lf 990895284463042616) (lf 1155205)) (node (lf 3959808043) (lf 131953073193006) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 1008923970718318676) (lf 14027399367) (lf 14027399367)) (node (lf 8121000009) (lf 999902478013808700) (lf 8121000009) (lf 8121000009))) (node (node (lf 1171471) (lf 11678048302) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 9372063005305799114848) (lf 1712209) (lf 1712209)) (node (lf 7584210993) (lf 7674692288364302270476) (lf 7584210993) (lf 7584210993))) (node (node (lf 1253401) (lf 963869285229969460) (lf 1253401) (lf 1253401)) (node (lf 3825524759) (lf 9371864819434403758126) (lf 3825524759) (lf 3825524759)) (node (lf 8191327264458147414166) (lf 1130525562193559572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 990896381558767636) (lf 2056379) (lf 2056379))) (node (node (lf 1297089471455625232) (lf 1144031961552699399) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564861) (lf 918836584202731578) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 1022439171941974048) (lf 17114587355) (lf 17114587355)) (node (lf 3211553) (lf 7010609512704666730528) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335889) (lf 3408225) (lf 7969885255928744820796) (lf 335889)) (node (lf 26941055082509) (lf 117660227125306) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 131948912345172) (lf 14698504387) (lf 14698504387)) (node (lf 13355938164704931299370) (lf 124809335308356) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 7896044227642150830124) (lf 16174686381) (lf 16174686381)) (node (lf 15101206673) (lf 1022407284762116108) (lf 15101206673) (lf 15101206673)) (node (lf 1666396739890462770) (lf 6125039686479826386958) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416393365) (lf 102263507550266) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 1008901980754280494) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 972859989528608790) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089201) (lf 7305658333195195957270) (lf 2089201) (lf 2089201))) (node (node (lf 12013887651) (lf 1144037459580928096) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 8265123232001670463546) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 846767996055027750) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457327) (lf 999920074293493792) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646745) (lf 3285391) (lf 990906280384790596) (lf 1646745)) (node (lf 130304007577741) (lf 139651667968076) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 8855446079352376918102) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1022439175700070488) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 94566926155820) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579221) (lf 1080958476085788716) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569923) (lf 1022399588314824718) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 7305739393590442262542) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698373275) (lf 1080976068271767559) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 7896125296833490157620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224209946) (lf 1130517866014703642) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227913) (lf 990896381692985366) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 1144040757645852677) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904068) (lf 112156897607756) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859683) (lf 1022431476434206768) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 990906278237306916) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 7010609521500759752752) (lf 1335431)) (node (lf 466985) (lf 131952938975276) (lf 466985) (lf 466985)) (node (lf 1646665) (lf 9371954907919625748556) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 882808887701962812) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217707533) (lf 3473789) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155279) (lf 136354072559706) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730767) (lf 1144034160576069722) (lf 16040730767) (lf 16040730767)) (node (lf 8523735087) (lf 8191093036038052151308) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268876947) (lf 1008901983103090734) (lf 10268876947) (lf 10268876947)) (node (lf 103915996881045) (lf 9150620983040286703660) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 1022408384810631188) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2039929) (lf 7231862348601457147924) (lf 2039929) (lf 2039929))) (node (node (lf 12684796045) (lf 139646433132551) (lf 12684796045) (lf 12684796045)) (node (lf 12685058221) (lf 8855446060660679245876) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 1022424878290599968) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293461) (lf 7969741125347505913888) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3211609) (lf 990899682509619256) (lf 1105927)) (node (lf 11611234467) (lf 112162266251316) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 1117010363385823316) (lf 14564335817) (lf 14564335817)) (node (lf 13282196221107966115880) (lf 1022425979815510078) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1215997189164187654) (lf 13691314252) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 91882494582086001678942224) (lf 139654620758136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192721) (lf 1144046255204073572) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194289) (lf 7969876222341210996748) (lf 16175194289) (lf 16175194289))) (node (node (lf 5972893719) (lf 98964972798004) (lf 5972893719) (lf 5972893719)) (node (lf 4228177943) (lf 1080959575597416494) (lf 4228177943) (lf 4228177943)) (node (lf 9076798001593970114710) (lf 1022407285433204758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25502253116) (lf 8191327227616722354196) (lf 25502253116) (lf 25502253116))) (node (node (lf 1297089471455625232) (lf 119853479051271) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564849) (lf 9150503897146556252218) (lf 1564849) (lf 1564849)) (node (lf 53332690018385) (lf 1022418281489170468) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359011) (lf 8191201133424225517600) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1187975) (lf 3424613) (lf 8191291220809935880252) (lf 1187975)) (node (lf 90673421184014633310388236) (lf 126456320278586) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 42336231399437) (lf 1117019159478976596) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941707) (lf 1022435875957178438) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 16107233392) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 9371783753541599313964) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 846753702403866636) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 7969714093854136991758) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 102261292744711) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 1035923578652753966) (lf 16711622825) (lf 16711622825)) (node (lf 1008925627905540248) (lf 1130525562327777302) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2040033) (lf 6789194535126662774806) (lf 2040033) (lf 2040033))) (node (node (lf 55528894308389) (lf 131950321729636) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 1008908577824047162) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 1022425978204897318) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260721) (lf 6936804524210208047140) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1006739467) (lf 3482023) (lf 8191327255104513048646) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 819284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 1117010363385938006) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 5903597691702104670220) (lf 7584194605) (lf 7584194605))) (node (node (lf 3422773267) (lf 94564711235591) (lf 3422773267) (lf 3422773267)) (node (lf 33538930286629) (lf 8265105209906579554348) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369429) (lf 1022408384407977998) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 7969840194643703595022) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805797013) (lf 1144026464464650316) (lf 10805797013) (lf 10805797013)) (node (lf 9224218816401005428890) (lf 1008905279020630068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733439179) (lf 1130525562596212762) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 8191246163922941165590) (lf 3178765) (lf 3178765))) (node (node (lf 127005338427555) (lf 1144046255673950320) (lf 127005338427555) (lf 127005338427555)) (node (lf 112163408068740) (lf 1144026463994544204) (lf 112163408068740) (lf 112163408068740)) (node (lf 811043) (lf 1130525564072607792) (lf 811043) (lf 811043)) (node (lf 3195197) (lf 6936768496512700645414) (lf 3195197) (lf 3195197)))))))
set_option maxRecDepth 524288 in
private def p33024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c40d5808b0169479e024804d055d479634281e104b9478e38a86a3114b180445251e1809e14da8efc6050cda07c41404fcd9f9a182c7cb51dd8d461124258401f80c6007c0f846cf874e1b3a8edc2d7050d1b3e34f86cea2b71a048ad51d98d021cea8ebc2d704820a023e8c87f0fa1427e11b909ea3ab07dc15b8292a1f313ac2d285748d9f1cec87c86cea09b182c82647f58b4a1d123b8c7710fe9434628090d0a3a70bcc37b51d1846e0e8c1b451cb807200ec8e551cf807200ec17483950651473601b803b059608f414051cb86ba47261cd8320a36b46d402e51c780ba46d405451c58d42186a430c87f10c144f62d0913ca3871eec0de51c18f7a13123bbc8890eee01723dec82f036e20143de51bf898a465e8cb805ca33301748cc81e2a37b217c448889ca377054403d489b907a1e8e44987a29107226c44186d68ef31de402e51a7836e469c3d350d18aaa046c41f8799912a1e623c0c78121a20b1256cc38715b146e6568838715bd15562158554a36f017405091b5a3461dd28d9c7b9037d1e4e3f088530f2546c607a812aa35f054c09751ad836a43a687487808fd722443f551ab8b3606c2442c891110a1b5a8d4c7b50f17224c3c54841836e21048d3c8890f71469641491a3912a1e028d0c15d01d601ea8cfc049009e12ba8cec0ed00f5466e2d08c6aa3331f043ba47798ef2046c43b879ca32f1ddc444882a8f8722243e149ed93d227b403d519581c601ea8c9c15f00f5464616d82d900f50db6119838906d9463e35282b0a31b4524849518b842a078a8c4d16b0b1e19d427c84f7048608fc016518785e20bbc8905185874a216241dc8911075460e077807a8ffb201c3fe518185920ab2433c87f10cd43fe1d290fea2ff1a5c8bec7090e8d229620d86188d9f22943fa87470d9e0da28bdc8570b9145e685f8896a2ef13ac2cf8572a2eb447433a5173872605dc8ac517182ee42da8b7c39322b145b6382869b0e8945ae33586f10b1d45a62298674a23f212488f51678d6219d28b2c4cd095d44962248484a1171cdc845837f211a0bbc17891248f5b224c3d651638f7643be877805ca1171cdc339824b049a422a8b0c7b90fdf22243f747f390a61fca8afc4eb0a3921d634b87448caf21d432b51238d1a114c89a48998e6e1bd417782f1224616423b6c76d11314576343910c8ee31dc48adc8970e75456639b824707560df28abc2470ce945564248847223d454e26585f4a2a31cdc12383b10d5e0de43748752a2171a3c885514f84820e5c885c0b30505211e8858846a29b229c423511f8aee15d4326911ea2971a8c86c48598e121d22424c8a511521dc43b688971092452a3b7c76f10b143c602e90f106ad452e2bb91498c8e1ce28a3c1090269451634b91438e121d12439c68910e545062a1851ca27f0adc1e9513d8d12158689487448abb157403b8560a2771a2439f51398e6e0eb43a9453d8d0e44c229bc53d0dce14da89bc69f0e120ea43a351358d4619d2899c45508a200b2898c739222244be382869b0e8d18562fd8614a25b1804354841b0e361882895c449222d44a6888873e84071804302820290e31dc44388656909f1dbc427512791362122892c4592247115c0165121889e112c01650b9a1722122432c8651155447e3668744a23b180c302802ca237227c411c87f1045446644c889b10f53f8610f82191fc121e68488878a22f1a3c86c51158d2e1d1a889c2470561444687c88a4a21f1d1c886c8a522171dc4884c8970e7121964488864a20f08c415c8292a20b0b5c13f5103873a09fa880c0b3050943fe1728368a1fb08dc1728370a1f7211c87cc8a7112d1f5e43f87d6a1ef08043558204a1eb040409250f3809a080435590cca1e31fc4877c8770ef10cae01d8221039a07c2190c3210dc20caa876c14101ee04640dc90eb8f3243a644a87b682db13c42c5416b82da002c0b550e781a206d2082c107020a1bda872c2e906f1438e0a3814b1dbd438637486f50a69437e01c815700f543760e681eea1b7088c110827e9f97109c2168fca85470a8c1ba81d3049d436639b82410ce9435e35484490ce93e4610982191f214356026822500f5434e2c38674a1a322543ed418382fe060c19450cf832606641944fa5877a0f347d247c1912a1f02865c04d21954336110804d039a081214dc29b2191432e102801900f543260268223040d00060068005000201742028773102b224c40a50c786be0d8403d50c5a18a1d0444b87710fea22041b486530dad431632286490dae0da444288910ff1430e037855ea1831ac425a50bf914e1fd285ec2e50e120dc48528746a17742a42e350b98eda22a2844d0890b2142de39b824107220df284ec5f90d0a427285ac2e9065142ce2a185c6a1631cd4226858ea15f1d14856c64d0ae542ae1ae8324a153424442a50a78e6a13c42d984530b11428639a84f10b66114c2c8509b8d120e2c39d47f7a1421dc444b909b0fee1db4454874b0c861cea852c8a92147226c3fb50a18fea22941b586cf0e91427e1718368a13b0784306509b86da192439d50998e6e0e4c1bc5097908e21243b8876d112e22a484ac7390c861d12413c78b1126209a439c69f04621d1c32b88a9113621ca849c4e70ae5424645388a4a11f1a2439c508d8b1e1bd41bf508b8b1e422627b84f90059) (ReplayFast.packedGroup 6 0x2c4a968c6fd0e914b3e4218550a3df47bc1bc51a581aa131c8d280a4a59b042409850ad8d9a42b2965c8af11424b263a586430e714b1e37e92a8914b1aa438d88a4a58b0b8444252c38bf2221291ac4e70dfa48d284fc387213d4b061c8925aa57f1bfc44252bd847a0ac295dc23d0ce94ae606880a895d71a1c5754b198d021a2458c52b789ce15d295ac6af07621d4a959c3ef0c194ac61ca928ea55f0ba48f790e4a55b44cc33a52ab8fba1fbc1ab52a98e7244443a452a7a3de0dfa952c71b0ded49163549244a54719442b952a1811200b2935c6af24d54a7e3898620a53b1a7c5b1529b87564a2a94cc2e125214a5e2a2851ca23f15148af5097a12e447a94ac14d025d2bae3448aeaa5271c2492352918bf61c34442528f85d20dea424c8490e914a36126837ca517091c920528990a21c92943c0b30d1e08f41648282a50b191439c5283826a451c085837aa5031dec44b5163a2c606d293fc07900ea159a8a0c4e5228142ae37c90aaa4fb19cc141527b82a604ca8bac225040d0dd60bd817906ea45d293cc64b0e8949de3568752a4eb01bc270527385d20c92938c4530b11484e1cb9212a4df0efc3a9526d829e04ba935c3af0ea549a63cc8772a4cf01bc2b35265875a492a931d18b21f62252930c1772115497e226923ca4bb05dc92c525b84820de292cc44d0b2e163a92bc2e90ded4956218821f232f465c26152538726058c8ac52518dfa48ea927c76d0e7149363408738a4970904920524983d209fa923c4e7246943f622690fca48b106c25552438e0e150c91b85c8a4830e3c872523f8756482a91ec68f0166122a91dd0970ae6191c326873922221d1291ad201212e15cc4549234a4730aa4310523790ae21543b69091212942be84890aea46b19343a2483987de13942818831107248ce28d84030c3148c63558618a45f07440f6522d82ee0e4c845522b906e22821b5c73b22f20daa914c6a70e2e1862913d1270ae548961f89223900a0172910c095095d1b5e42786d6a43f0fbc846521d8122031290dc76d11194866084921782a204ba90ac15f0acd484e120837ea423150c8bdd20122f5483e15882b3048a0812906c7e10ee9482e12383788aef48142bb520981ae481e3ba87e1058542368468894a40b43ec3a052038b2e1212900d1270eda46328ffc54323fb139428151fb8ece1e328fcc7a30ed5476e265844909550b3e16782cd00f5475e2229176a38f140c8d8c83710c5462e3438738a17b114c85e51078d0e211c88351898a92171a883c4eb220311142b950fd8b26162285ec5950b11424e11381f485ab0b54169807aa11b140c419884aa11304240974fa58eea1f8416244ad8cce12b2453c3db083922562229092912700bc8e348918e6a462204ac0490129223e39a9088911319ec88648878e6e4232440c3a5217921fe02191b090fb1a348ed48778d1a475a437c033231521b634c910690d71a3c880485f874643f242dc3cf1f490466018811883cb00cc0f241e78066079a0f1c03303c50fce01a83f287e300d41f843f5806a0fd2052c02f0149029e01780a6814300bc05040a3805e028a054c02f015104ae021812a8177010405d40b9808202e205fc041017d02f602080bc83f701140fd411d806204721fbc03507ed046e018811a880f011c2034409808e1022202c04708091036023840c8817011c205477b914e1dea1ecc8a707b1072e45381ca9073229c41c401390ee004a3e2c8770f891e1643b8784905b21dc43547df90ee1f7a3c8c8770f21206e43b882c903321dc40d476991121da2407c889101d1e9e44487a68f3722243cd4807911220623e9c8070fa520de42d8836904b216c412465790fe195a429c87f10f92146448888e8fcb22443f24833912220ca409c89110bd20164028812905f2014437481f900a20ba406c805103d2026429886c9007214c40147e190a61f823e3c8530f8d1d9e44a87668fff225440647c9912a1ffa3d7c8950f5d1d9644987648f7f224c428477d91261f2236bc8870dad1dee44086d687b320241ec41cb8f7e072a02ec77d00b91dd63bd805c8ee71dd402e476b8ee60172009c76b00251da63b480128ecf1d9c00951f787de1a0c234809d050a076c306c5f90c1946be02591aea38b18048e251dd899a47728a7c68f229d43ce11090f2a1ef013487b50f5807243d28a3c04b228d05b639a816ca1cb1cdc87250dd84424372151c097054508060268200840b01341024209809a082220ec04f08391d4e3998752840f013410341ef807607ba2c6c7350b19162e39a858a87031cdc1c045918e6a16422c4c7350b11163e39a858e83b318140ec43e18c060f82310c6010c4104c60258130826b012c09a4133809604ca062c049018902d601b80b4824b00e4092412f809604ba30fc6010c3d1876300861c8c37180430d46198c0218620f6c03b03d907d601d81f483e300ec0f841f3807607ca1fdc03d07f50ffe01e83fe87fb00f41fe4401807a10021bcc73706f10dee39b837a86fb1cdc1be437f8e6e0dfa00fc03b003d473634691cca2d71cd48b54203809a080a3b2c765002502560628093012a19d28fac05d02321e643ba51f3883a180c1ef86f6a3e31bdc08991eaa3df19b4126824b0dee47b627984f5005947ae33691eaa1a3051401a90d0a3d719ac04d911ca3d3)) (q (ReplayFast.packedGroup 6 0x3902a2bc09122394c1e0659306a8ab35e42e28d74a89b19b4a264d4b9c0a376c19b8d4aa8a717147085451a85a36fc70183051a45513e0658d0ca89b0a14a188282a8971ae46d354499a3205146d64c558c523152a23c46101aa02a2a22c30102860462a00c601288a50041f78c2f1857188c61554458c62189461483ef18b92e9e3008ba3174e18a45d25443860a4ba2a20c149028234caa1fc66d0c02181486dd0db040950f63ce811aa8770374a1cc089018950de01d803705091fc687787230fe20d5aa1ac0d12867020405054318c0a4c2a99bc1590acd322606d80cd1a1931fe3008c89266e31fa9fdc6010e464fea5d8cbb1175950be1828b80a85b50b469382ff1a3950b618083031b8550ae6ec83011a3d50a62f3933ea84f38a42e28e2ea84b08641098dbaa84710c42168e52a333071c8cc5421828a46d2a0fc0d101b233a2993c799264d507623f83fea837500c63f862918f950669f08c3ea82f198c33584aaa82b0c6c9de5413808a010467f53cf8d724f3aa08c21d0426374a9e8c43927a1503ea078dad1b6e16fc6d3540fa81e39942e08e6ca81f17142e18e76a81b34cc2e28d2ea81703dc8685409a79a1edaa03ce69280b1ae46fe54038c0231ec6428631190550063008c6327ff31643118c5e97f32ff45fc862517ed4ff6095889b0a9d4fee5d68ba71763188c5d853f9974a4fde3128baaa7eb1e2c05d53f3a1d206da9dec60527794fc670a87231ce54fbe9f78cab0c6232c29f7c6250c5232b29f6d0bf0fc54fae7068e0908c233729f4c60b1b3d4f9e09d812aa7cb011c0218d50a7c7035c7d253e18c0230ec3128c38a7bf1b94378853b092e14e29eecdb327b739a42e28e72a7b3367c2808daca7af167c2758574a7ab180c1fe51df80ce01c407480ef23bd4f4e4048774a7a31804301852708394f3e14682bea79b468c05053cb88e610ec1fd53c9866e34ea9dbc039276d4f1e21d83fc87ef017440283f6a78b10ec074847709c14f0e3008c5b18ca188c63049d39b7e182c70449d18c0227344e8862313a54f0610282aca67f03a499f520da41a0af29dfc32b05594ef611481f0a77722ac89753b99cc639dc28a8d5ca76f040c045911ca76b05d40b8802ca7671a5c37e8746a76316942d08bcc97972f2c2d18bd6a75f196433082b0a75b075417953ab8872158a4f2c7230c1627929d4c3db07f94e9e22984b0837b06f43db879902314e963f791b2a747089410253a18202053409850f5829a43d29cfc1cd03d93ffe1488ffea0b713ac82d539d8656186a9cdc2ef04960de29ccc68f050905ee0bd928ca72f1c4c30c53958e521cb437b43f98d1613741fc8488a7271b1c1e9539182ee165c845538f81be48729c6c8090f3d226637a8898a71719cc125824d111d4e2622484cd24894e1e2268588a70b08a40fa5383804e07c28bdc54922f54e064458724a6ff1c1c275923aa6fb0b84387877aa6f7009c10053798b6a1d4a9bbc151026522662c8845911314dd62788534a6e7106c38d85348feb1c1c3fa53718b0a422a86bc777236516a630090d682db16a40b6536f8b5243f29b6c0d3057a02848d187daa6d71d1c3278368a6d31f944288885061213fc39253678e3618629b2c86110994d8e4128862a6c30b843bd535f84660da29aec6e906454d6e176812106494d663738730a6af0e1c39d487990f21d129aac4f124b14abe39b92aea6a7138407184b4821b043408586f6a577112435892ba8f2b10144068794891f123c32f84868907120c23886748f7b03643de84c0a6a300441f9534f85de092c1bf53398fe61e7a1f8c42107aa046c99c83f0a69b054411283628f97184c0fd840b101a1f2a9a5c02f01aa1daa9a4c6610ce6122a9a3c31b02494d1640687aa896704541818501064e2e02256c4ad09653dfe02380431efd1f863538752857f1dd43f082bea6870fc44028788a68303bc270533f88f2138299ed33902354cee2cb925e960b1964333848a95f32be42a4854715dd2be657c854316094aee34792baa67320143d053378c46321299ac4270eed4cce32f867304fd11ee1ac83d288db11b423d8674a6631124245532f8bda1382981c0dd2605043e08786f6a65b03d408d532b83a207c2994c22104014c9e08c800b01414c962f68566a647142c2af47878f8e1e1a990c7c30f06028298fc0f702354c761ed83faa63721fc3d293198f32046a98bc7c70f3d4c3e03f930ea62b468c3c652df82324b7c095531380fe02ea987c0b9261e1e32988c0fd02d204ac3d387b0a61f468c05146cb8d961b4c986c747214a0da2985c22703e14c2611481ee90931684424530782764bc407e878f0f4e04aa982c42f0b8a03648df5303811202d2980c44925ff166491e52fd89e214e297dc5a524a1416e38085470b3e146a7ddd06320b6170c7dd52f98b46169464752f78c861d1a97ace3b0b7e38aa979c0cd01963e9a978c08501714bbe06c80cf1db13c7e018803500663c7a976ce5f0c26378a320c77510121902975cfa9205740b42e2902aa437486c39e48a7886a229a974c1c703c5466e13781ee990332048cd8c7296031a043448b00a5cf1c2495452e584820df2971c4e50a094b860a78132a5bf1e643d252dd8d5219d296dc76f0b914b6610c90eea5af1a0c95952d5888a11a2967d0ef259d4b4e5cf8cad03c2) (ReplayFast.packedGroup 6 0x540c1fe55358bf654d28e9c4530b561632014c0290056474aaa3c249048a00b28d8d1b10c19551628392d5022a02740d346b587de17e4222867d1046195c35a8462aa87116422b94c5005a07a4191553d889a54f2aa0c1150a094d8e9b192d49c27384c9b4553f89e21bda8b4c6b122d154f626585ab2a771ac4255553981b2469aa9bc507013a04540d755358e162212a7fc2eb29fd54ce35387170c3554c62a28504aa5f040c092552d8b6249daa7fc23f29fd121e2478435090d13ee27d817caa5700ec01b827caa5302c405680c488bb117435d52978e024a5aa93c02902f94b1638192c4aa4b1c6c8e2552381ce02d244cc24706f912069c5889906fd11be23784810ce9199e1f786672023139c22285789ef31dec42e4667a6ca183219ec4e70bf20fbc19e43438cb2199c242433d888a3de4808857906860cf436b5521887a0ff2a8fc7130c3554760d880e723d1546e38085450e494f4e21893d2aa3305640924419809e106401655178d620ab2910c6690cda19cc91055158c5232f2a89c6ab03fe186aa88d0471e56140481f550f89ce15e2870d0e1235e14fa27dc02509f554362738882aa174e2c44c8380a44f1fd427585a5244e22a23f6c23705ca07e41a282930fae1fb28eac6a10d9247548e2535d8db24d72924c23f249154263278746aa0f1654a82d503276a162c2c684f908b200b2a81c4f708ae1622a80c44d01661a3c24654ff83d20762a7ec2e9242553eea7d86f50b114cce190933304fa061c2c754fb8b1a162436f84f7064607a49da54f98d1a090413f54f78d4a08f4165868d055a0cac13f54e38d020e1c17191d929de225c32794e2a9eb08f43468674a603132c98052618b2a49828a5c68d08a6452a9b7c4f126dd4c2e347939926160a0a2bbc4450aed53ce1c582310572426ca78d1e50fa71f4c45154efa2521d1aa76d35722f2427a9afc2e3070a4d7a62ac63118a94a9e39b92a6a3df1cdc8f743758e6e0dd28bec67b22f9539e33d94e6a9d310fc98f43e982820fa22a8c1450aa10c76210831c814f0834053431382ae0c4aa1fc65b287d51760a0945c8f97109c3e5530582924c128f9c04f23e5535621994d4a34f03f48d353b18dfa15825e5d3b117954dc62bd93708d97192c36552118b3e4842846c4e7211943b601890eca8eb0b94a74519d80964672a35c14328d551a60699468a8e710b4a394787827e1e1a052c0cf0149510e1069442a8db050408d43d98bfa0f620e5c5ff03950c461148310a89b175ca3a53f58e3251b2974c20d25d10fe622583f8a3bf196c8ef53478cb65132979c157268d466e113919aa5df033c979528781b64bba575c67b15d52c6633d8b1890ff0e7494347d9827221fa161c0cd05864fd43ec546f81ba51ba9d4c435275153ae21e93d48fc31c5c3f050f3839a43ca86ec03b21b953a611983a506d145f6886917ca98b0bb4a625121a242461c0b7837ea9cf44a48be54e582c62242a71d0bf06d153863408c4ca9bf190c324930ca32708ac8c954dd8d5618720f6c22703d9536e21780db0ed5536603c807304de466c01180b483cb010c09f8776838f084c30581c703c9535e35884aea9ab087c0a58776a9a71a3436454d181c24872413c0c900fe170c05c88270981533e3348673096943a687490e6a99b1964334827ea9971f7c3dd54c98e2a14fa04cc099012e19d2a63c5f10acd5316175802ca653073499454c387b64f2aa60c6a308921a2c33a54bf8d0e1114231519d829e467292bc73724ad436690990d9297b05cc0b7911ca977038404a51198a921c9436685028567446435d42ab856619a415548718bf61a5443854b98d5e0ebc12383d1056152de1e09276a96b0ba41c790aa890f4ea424354b3913e218430654b189e216d42c454af8cf64d5aa56c23711014cb609c932ca957468ca4554a98c4a0d5a9e9d3d30c7d0446a3b841c821f044408754a780fe0324051426b84d619d2a52c035085243ba9f9d3f30145528e21c807aa94300bc06c922582764892a4fc45b2915527602390d6a937203402e5019a03e0ccc80c549988b6028aa4bc72b0e4e04322f2c08129190a1e2f2815d0acd09f613e8661050d0fa603f805923461e6405183e9023552569a28408a6331ea440c84048aa3154498c883ea9270f542025481a9020462a48c3db086a0feaa47c43d0abd1eb63d68168a91b035423080a2a917020405154898e3216e493b5487884610128d3c13b234e04aa987c0c9261d521632f84b4a90701fc06480b8a9031e643db81b4a8ff1edc0df547d8a321012475c8ef11d601ea99ac047266951ee00b801d00f54ce60e882f2802b005400d807aa64f468c993411da6720472912c04322c50c7602383d524490c4618881f086270494189831d0ded51e645394778d52186a98fc4770801023e0a0931e811b02340478674a8eb10fc0a9852b0abd4e7e110939e8ef300c43bc547387aa184c20340a580fe11840525471892a127c33a532f887e4cbaa37c6b1287151b62dc92b489430f741ff42a18942129c33a429985320a8433a47878a2a04aa053c0a70f0e4ba2a35c0f706060462a34c2570149519e015802707fa01dc0925465821246ba861c0732185518e229858ea8c308340e381e6a8bf035c86b545d836e43ac08d545b810a02eaa2ccce90b8a33b2723ce470b8a))) (q (q (ReplayFast.packedGroup 6 0x13941d282e50e06227444285f9195d2d6660b95bf26f21d5c35383a316b618a45ac4c17874a2aaa601c10d026922c64588a5a97c3493c4464bb98e3e1d8c5f28bd717c244bc454876d23162ee45efc5972b0d2f3634b917c95ff03347d249d9ab762202458c71f179a2f7c3b1870305ca1cd4b0a88b10c02305c2ae8aff0d1a27648c5889d112e4244b098c790e8e1a7caeb8b4693b31c7c2ae89d91832165c60184e50a8a3914b054c198e3e157483795870a8a300a57fc71f0aba2bfcb0b8c76982f1c7c5ef876305ca22c45ebc4f10b66584485049d9983e165c60f887f073a1a84059950110fa4ea4994861c91631c0c60b8bd7116232cc60c8c749163305c458859713b21a1c8c59131113a559463c48b18e06585460b8bd718ee1c7c2ae906f11621514343913118f131de58a8aff18331394b054c178e06305c65990a70b2e30648c58897212242fc3a3864f2c01305e853859713b21a1c8988c7693b3307c8988681182d22c64588c1f180644bc2728cb091630b5c1ce910b1162090c11f84e309f213dc95f93bb13b132c6a9a88aa91634e1c92c910b0b3a058c11783710ffa22c48c28cb318ef18946574bdf85ca1d5caf9870329122f5c5ef859718ee306463a918b09ca4a0263bc629183631dcacb918a97bf1c7c2ae906f0a8a31dc3148c7497af1c7c2ae85fb1c8a151463a4bcd8e3e2f343b18bdf19622f5aa9bc1ad02c62202658c7031961447e8c295ab1156192c4424cb189ce32c42fc86450c961ce444b90910e8e32ba658d60b110a22749268cae97af2f7c3818bd7192e5854584868d073a32c439c889f112e218441190910e8e193434f8b4f10fe08f460791f7191d32c63408c8e97bf0b9417095a317ae2f94ad28b6d0b3a0e6c65891310e722f849c48bb90b3654dc5ef4cb18d022f7a5e6c757179a447c656c70309ce32b433d8739113a221495f85f92b2232aa656c4e7195a227495f9591196132b69268cacac2f1514722511f979a1c0c649867b0e72227488f888509ca5224634561584660e24af7917906d1447e2fc8c8e979b0b945f1867b0e722274428911f2a3652245e6511f85ca2f8c33d8739065e18a45f087172912447aac8c7e10d4e1c5c2ce92332b21584e27285451c8a2212852d0a506e1584638d841b26e6583ea32853eac1b193c1b8560b91062214454889d25ed4d864289565065a546a87cd09b26c2225a85cc6fd10e91fd687c90b90fe9582634b87f4ab571d1445595ab11514fb6171823303c20dbc9f6830ca61b0e9c34f82372619557e341955eac0f22144258572ab9b0e24ae6913aac0b0b441555603872648fab00d5bb06e157fe8538185214157f62cb90a6abf719a414153878b2e4e1a9d8c69f27614bde97b873886ab15341aa8724abf305d422c8590abef1a3414155f58d361852ad2d5a517c9579e1c482330d121b3aaeec5a51515447e44e911f0d4e1f842ce92331515447e44e883b2bba579c88f52338e021514272883b246557ce2db87e0abe3165ca8055ef871244eaaf6cc77220e306aaf5c2e325024d5aaf4d0fb256d579e2ce9276ab2f559444e511fa23e18a4acb8c74a23f32c463b86ff223d57960be81a6abc7088c16e55e196321ce2aefc6dd21ba0c8aaeecc930c523242aedc6872b8d57660bb9212abaf08f48b455d586560abaae9cc170c62306aae8c40108761b22ae7c6832b7157368bc836cab972b9c58a8687258d27664ec89d7005957262c481910b21571e2ce92a8ab8b13c42da8590ab8705dc85055c1807600e419455bf8d5e4de2adec5b724ed4de638c9378ab77058c85055b986960fbc40988332566076c3918321022a1422adbc69f29dd56d63748752ab672e548c5954d113956c638d92a6ab5f29b41f78aa2ab5b07e430a55ab910a449c95155a98d46133436455a78b4a491aad2cbcb2b45551e34f87468ff345acaa3858e8d971fe4455936a8ca7194c36551578d4a455aad1cbd7246a2f92a7ac6a529e9568621e8566ab3f02cc0d6559d8d1600f401b958cab3705dc9585599a6d22272acbc5450e02457aacad52923b956261cf9588aa8f13dc27c95470ce94cc634584cd2661564e0c58320ab2316e4545558f85d20e54abd5537912e453444e8833113e208c273901107de058ca9b92d48f67004c3d9558d899a562e2248488ab130b2c11e910aab0f1334224923cab0b10ec2005583813a09f2ac0c739249a1a1c60b514989ce449c3b691490af147e68fc812aaaff106430c557d8c4a2ad2abdc3b124154d863819360aaf31a9c30c55778366069aabac27d03420c8290fc4e7243d54c62729530aae71134245557182ae049297fc44d25fd4afe2fd92beaadf20cc2fc83ef110a1c84281556d8dda1bc4a60556b8cd61bda862c2e52189474e2ca91d2aad31aa430c5567a98a1bdaab2c4e52a69558e32986d306d15586229858ca18b1394862555f83b64acaaaec71525f9556e2888884835300dc01c81a8aab310c486b53598dbe4d62aabc4310eed555621884c0aa8b0fbcaa255538dc21ba439855418bea06ac2a09540a18b1c3c8624621809a013c3105551aa9a227439e554d8e065532aa7c687088a119aaa6c2e126d121b60fc886c82db16540bb816c9c270b8470953f3810203449f9554b81ee04620dec0f7028206f2aa4c031006a141a26dc5dd09b6) (ReplayFast.packedGroup 6 0x1d8438189ad1607139463a49ad85ca0e94b0a8703135a26bc5818c0f2a0e53fc0f4823f03ee21ac6048687231631f444e95b918d1303e17283a52c2a2c0c2ca859d0bba461492f88a918122d663b6918a96af1a7ca564b4f914a28d2196c32d169e29943818a59248e169452b4b4f835e1d845308629168f229452f4b3382c620e2584d541035a12dc85242e78bfe0b9c3bd4ac3815a113c245432d835e247c196461f8c3e100c28f491f82ee474a196c1af0ec2247c584832d17da18c45f5432d94c20ea453685950e062b0c45e88bb144e295c44e889709ca15145ac88510c521c942ce8a5f06620cb4a8381ff1bca1dea584c76114ca4dbc0e185950e6a0ea45308a57117a22ec5138b590b3a4e1ca8386df0dea1b9c265953d0bea10e4a8991f2923f06bc48f8a6495cf0fb486b4ac3a316294a536c595214d247e3b08bcd14c12476a6f94ee9163225c32790bf21fd221e11b8c1890e7180472246d38d564d9a2b7d111249906be45881af075a2aac44388b1035e0eac38183a1230e139c63a856f05be484a2b7c4e716ae491c63a856f14321b4c4398a30910f221c86281af11620eb455588b1035e0eac1d6870307422f34561488791620e4c0d783ab075a1c0c1e08887123a303c64b8a6d169d247655581770e0606bc1d0891d18ea139448f90a1168d247e64888a90eda560248ec1770e0606bc1d082df2bb20dfc48e8c9111521db4847918b15cd247648f891d1666576c9c548878726305c4438c97169e2c2464886892219221e345873702ee11342cb959d110e06b484584cd01624a8a5cec01d173943164588393152e233c4689390837717f42ff81bb1b61042e085813498331dc41b448b19162139c52d82e50e063062458c8b1152d384e092807503e1324e1a894da98f3139c63ad60b0c8a192c8874c1b82c6217a5adc71f0ec52b0e65a8b5b14da306a458c8b115852f7eaba933297731a5ca7348b1835e0edc4584a6da316444464848b194da22c43ab81af07422ee463c8ba117ca0e1c8624bb997be296a458c75711620b5c3468a6d035e0ecc11e827f03b62ee41728bdf18ea2e8444e834f070e307e3f2830697bf291c329c3870ca52ee60d783a1177122c60d783a114b622c450c4aa58b2e567a536c703035e0e8452d82e52c2a28645ef8a6d0d0e2a9454584e5183326e45514aa5874230648988bd71549306660c875705ae1a345f283b3183e31d411e889f04fe32bc430955e9833165c226958929620eca458c2e52c2906be4588393035d0f76381834f1c2506be0d788b107ba4b043749277116206bc1ee92c10de61d5c649859d05be1c0ca4486ad183244ac54b95ed191f32c463b4b9d80c204921eecc93254a0f7445881af0e062e741be837b0cd20b7c3748c8f0ea616742738cb12bc12e760b181af23ce16743f095e1113a225c8a68c8f09ce543c32892c51739324e45881af02ee0dec37495bc87bb22c4acd92b102c64a5c952939b1926062c0c383dd02c6323c41c95d287bb22c49cd8163252e324c08a90e50ce619b433081af2692123421d83e307fa0f7492b8719183257849158506992749cc85a835903dd323e6478c92a54b1d5c0d752a3809e488294bc8b121ca19a40d786d90eae1d4c2ce91e7a52e479c647c631191d4a5e64991e7abd2578287dc06f05b932ae89384e70af21944a864c1785ae453a0d7c1af155526e62fc9281249920e68c590fb202106be41c85691956166c60b870311620e4c4dc9187006e00e40d74cab8e3e1d8c41c959d182e1c0c45889b987264e6c2738569248e16948f382df0dd20bc48c3837d0cd209344dc85f90bf63204abf8caa9373582c44283a9113a26e28f3c39306f6461e0b18b56982f22c41c9923f05be20e48c38ac311620e4c91f86f32736091c16886a523ce305a8c3c4e72b022274551956f14d9305e12387370d165674890915696f310541f04b57a29228c44548c9082f30bc40bc837a95872a9c3188aa2937349345ab483993722a5c45883932b3605dc85b837d06f6456433486730dd21bd42c8925d0b3a20e46578ba1162a2de463c48398e0620e45ce834f182e2d5c5a38ac316f317e427290f890731c0c5bc834f1072305e1d48c91182e572c455838b2a9920e65ab8b4710722cca5bccb8b17362de441cc545107132461d49546937322c438f8763252e22c417495c3191e2e544dc85f9069e1a2c3468c0f16120e2cad949b991620ba46478b95069e26e43128c909373323c2fc88b105d22e54374839327361a849ce89b9181e56cc1c58b0905ae53e24dcc6e90d42188417886f50de61cdc92e89b9230e19d430c824d08314a5e1c9837b02ee2a5a8bed5bb10bd429604e84669c8b13c49524653869e0e9417286fd0d96194caa64cad874a0b942c4858f0b3a058c639d0a50e912e765ce8625173531a63f583449833139c2728c68982f1c7c2ae85f91c8a15146394b5989ca42e4455883b10a230620ddc013037522c64588a5b22fa305c5ac8caca49f0e6c1924cad85ca32b454b517d8eae305a658c89d112e22148a692a298331c0c2a2951b066614720ddc7bb037306e402a81ba96b330645ac875715161394658889d107621449b0951b154a0ccc3f0859d252d32c65538c778cf61ce260ccb59074a31e41d283a316ba306463ad5ef23162c5443f8c1e9833)) (q (ReplayFast.packedGroup 6 0x1fac428914d0b3a552428287252a1e49ac1a9816702ca2d3c08c83a30f2e1e343b243479372221444e87390cf62aba0ddc759035d02fe19680bf03762a82173c703069e0e1c90d872483771acc285870305ca139c3b081af0a9226e40dd85fb0c8a194439c889d112e20cc428914d0a0a140c392950f085a0d4c1a8834f02ca18f49c6811883771c0c27382e513721524359832d2a1a22143bd87e9111a212c44e88310e4a1ce48c5873d211e1414281835306a20d3c3238af5085a543c0b2836702320d243ce882d0c7a07e46138b1b10fe2d8205fc32d15421c7c3b184e70a160cb438182e503761664587889d112e32c441987eb110a4a448a690bf05ce5524328950f02ce05942a683dd0f7e06741cd839d017e1c0c022804312a20d3c1a340bf8b7a02fa3dfc5bd0bd636440dc87b50b4f1efc2d3454d8bfa0cb42cc8b0f113a1fac2de870305ca0d9c3c687690eca1ee40dc81c31b2e178c2f383bf077a36ac6d28d851b16153464943dd85ca47420ddcb0d070616f4273832d0e060b9439e889d112e20cc442914d2a921944a8783c502ce05941cd81c307ba25440dd4b45a17e0dba587c739231619ec6184b0d89ce1c0c1728b0d0e7a38cc9404b0d85ca1c0c19681c30b7a139c58689b9070e2c3c613918b113a225c4198885229a14146d890ed20212c3e196870305ca4c04587838916352c361728703065a070c2738b0d161e32fc613867b2316111444f889d112e32c44118833229a16745789010961f139c4dc4b0d8a82070c584c5ad22a52bd607a92de95e3058c58446cb8fd61b2a572cc430a8e30d2165c2cb0d912b8e35184ae95c312e433e86ba959303448b149ad810209649b6437188921232196c37126c20e9438182e5135a31d4196859715ca1924321868711022b840b184e521422b8a196c9ad065a16f457a859a935b2b24381845313592b962298b5295932c341b890ff070e4d84196910f074a1c0c5648ae50d0e1a045744ae5967a1ce45728b0b15e2276444e4b0d8e062bd422689ad874a0b944d64af586e24d841968b0d0d022c2c9a48af4961b1c0c1d2832d26c20dc45878b3d221a0e948c2912f0b3a168c586938915f92b265668b4515912c3e9b08b0f17ef2c648864b5398ea138c95487390b3a225c2c89091217e2fea5a8c7230b92171c06c8431257d2d163408b3c935b31d42718cad0b121924ae3488ba46e171a327c88d11161db484892f68b17532c0da4371865a0e9438182e5135a1a0459e858b231614f463a92a9112e138c2ce85a3212242fc3a3864f06e2058c59f8a9b114a2a224ecc8512665162e38183a5065a26b43408b3d16060b942c58c75249a4aa489884e3112e16742d19091217e1d1c327837102c6276459f8b5293b332442cb887f16a22a749c48b448b1726b43408b03065a0e9438182e513b22d4c5fb859d0e7231d444b84e3212242fc2c58bfb8e8e058cb064bf78e060e944d6868125512d4e3408b3d17e631d489884e51826229460049d98d020e944ec925f2a0210ec1fe95c72a05276643f83a50d0227648868c9093b32cf4ac38b52935b0e9438182e517f626b4343918b255231d444b859d09c6424485f87470c9e0dc40b18b3f153126b65fd8b03065a16f488783a50e060b944d68c75188a166c5fb84e5180a311c324864313b1311e8988bd7184131162cb8c9b05ae442c33484cd29a526b65fd8b03065a443c1d2870305ca26b42a48c7509ca311460890a71809311617283a518ea138c0598c45255248dc2e486490c8606cca9b4c458b3a4e1cac38c9a97f70cb49a48a7e97eb1a8c9564b5782c62cfe2298590967b168495449ad935a2fdc6228237089a497ca808cad087613dc1fe4b3b8e6a45a2552c13f27f91e360228043069102fe2ff85fd0ece1da440b87b70f1a1e0c20681b9017e368467c85e729224c0c6d28d9d291a33424d6cbf710fe2cf2196c3a5179a0cb24c4c73508a645a42c7817122390cb688783a50e060b949b0832d131226b462894e115e63134a718aa505ae17e45bf8bf5221656241178b3b0d3e32445ab88ad11564d9c32b49ad874a1c0c17289ad0ec22bdc9808bfa935b26b43418aa5a552462c63a856d112e424485f8c96935b1d8462b4989865a0e9438182e518f10cb69b0910f06ca0cb49b789ad18a2310c4c5898915e62fd416b868d10fe11342cb910b167619a4a728b56935b443c1b2832d03861d846238af717f621fc55289ad167d4dbe8878365065a4d841d2870326de31446218af30d1a457439a912f1922313c59d86012bad4dbe8878365065a1d8454153678ae222129b0c38921fd4d26381911ea6671524adc8724a57f0d4c1a89162a54b08cc33f8656a23f0b942d084e7223d4a8e06b9162a52f12e42e34c51835e31428f3c23d04fd474e2a385c6a30f10cc3bb510f870643fe381891ca1cb16848804b0f874a4ecc8c285a1161d4316351868b099a0f1c364491d85ca0e94458d4df0e7622c448e50a580d2048ca8e508b847a0aba722c4a30ce9379613282710ce9325ea84837098d3437c0d84c1782065462329c6a10c390cb63a181af065a194c5818761153926b60b18b568ca71d0c19681af0ec229b44d6865316070e945e64653874a0b94381865316062e3a4d6c1af0e860cb453689ac981f0f3413f49ad874a06bc5e682e5074a) (q (ReplayFast.packedGroup 6 0x20060a094808c9f139caa2435386a61be455845cf8e1224721a9ca7f23ce28cc400895b035e1a7c37e89bd0e8e22a43b687390cf619dc324873d211e22bc3b788ad0fae1524327872506a602fc10f82f50db22abc8ea91c5096e07dc2e7829301ae0b143ed87c9071926f61d4880092b720044ad8897212244dc90d495b8dbe42f44ad88010dfa0d4c4de8ae917b257bc58549bd92b6462c9808bba92b7462c4ad82511379256e400918b0dfa0d4c574908f12b62c2a574d18b248e169439c908f2bc21674580938915d12bfe1d0924090032acc0dd91d115662bfc44b87390cf64ab457f889710aa20c41b2854906a62acc17a84e70a0a2c5c2ce85c90b8e05044004aff95fe16745598353162f0eb43f04affa29a0d4c55986a70dc21b641c783ad06f61d5c92581632bc24adc44e92332b7a522463549bfa652186a4deca6f2602286a4adc6e10dbe497226dc3a12b350d4e8c6921b0dbe26f44df8353197a2f9c37e869f074e1d1c45488af0eda1dbc8c595ef18422c5c9c3933b09b6167425b9189035d0d4e90d918d137a2bfc3b081af0d6615241a9462f8b3a4e1a1a9c69d0dfe02fc0fc910f12b6257c1d491370c9e18bc3169131115a1c9432486890fae0d4a57fc9bd0c52459a4dfc9bd231a02fc52f92db035e18a43b08be8937b486c97b92ff0dfa1a7c8eb8c99137a26fc1d4913703f222b445588a90fae21443b68629193618bc3168761035e152439c908f0e4a19241a9c353052a2bfc14951d7871e463437c91d70ec64b7c4ee89db24c1475e5568761035e1524359921b25fe1a7c37e91d707421d1c3279131115a22ac39286490d121f5c419862f0c5a07e41a98295052601040668fa5266700c401a8508a3af492c1d491d722614bfe8c68ab2a5ef463455986fd195a06bc3b08aad25bf18a4557525dabb2497457452db97d62f6437e8caca5971b7c85e52bf8db20eb49208757249619a4af087531142167496d52ad8eae499c64d5281875a566a938c3ad248219a43a9518d955a18a43ab8aae9003498c273873d211e46341c6884b100220cc3cd880f0a0a140c08c842926a1499eacd875124bf1b8436f839502ee0dfc3398590a43728cc8f3d29b23a1475e3448a1aa3a302fc52e50bd8b5642f28ccc6a522fb0b4436451698a5615728b3c0bf17d1455e9d484ae977702fc5dd51538dbe16ac87e510f817e2faa631cc5718c6189462e50ff98aa4ffa876c25308d1164e44a936525ad136e2c992ff09b657c2738c439083936ae16b95f6908f1a1c3668847220136968ae92cb0e92213c36690e49b4302440be4d9d8b461c1c43a4d978cf6362e88688749b0b087c0a3916299f310ec9a94cd18e1232b62d09246992f0b844414c938b421d2c90088a8992316ec25545a98d521b6436d861b0b5231b611181d3052e0802628c20d2331311e22d9490988b04cc09787150219310e21e803d009203848c94c278892133424246d7a3ae13ac36b4c1fa1360e2c0f08c09983e2272602c24722cd2fee8da9434971f1bccaef4b5f8e6e455a5adc5a126fd21ce39a887296a31c14afa43118d1656320e8c1d1062112ce1a584b294db0b248f349d98c4a186466149a582821de249cc625197d1fa61d18a3a8a371334255435182c6069a173c3bd064502fe28d82e709ca02fc1a88a428a370b9c368834f070e55421a8c7e90eb206bc3ab83510a3519163b7929686a30d442cb839b05ce139405f87030c8a462c343889d13b22a32322cc090c62301228dc7e90eae0d4417384e308cf16dc938435185ce139427380bf18da18c46354347882e1862173c70316b60d1c3228739113a20ec17289b910665524282850306a229b4428872506a610b408a88a10ede227c429864b0bfa17ec17387e90eb21d5c0d784670a360fcc52684b90b9e1aec06b92be8a37202c40288150f422d7a233c34b0bf60e6c190851b15590d4638186450e722274428872506a20d4c216811511421dbc44b914d113e208c2fe865105ce1fa405f871f0eb21d5c0d7855d1ce226945c7893916a212e42e78ac908cd2d461f98b77100a165c3d08b8902320594a8749a586960e6c19085fb134a31ec35387170c364ca4935859d16a10d1e38182e50fd21d5c1a3451b8d4e1c5cabc861b08064ca428d8ba58b3a49aa58dc62916352d6e3f4854903751fa619680bf0fd22d6a5afc11901ea101c28f4b5b865a1c0c1728b0d93722aca536c0470086147a3f4c4e5152902fe5368757017e2f5c53680bf0fd218c431485b50e3249ac33d8739112e42fc8be8b5e8fd31fa458681ae96a70e8c51b4b0d8a920b9c58693f8963718945d24b0d817e29b42da84f1270e0e6c55787030d024934312889d13b230a2536cb0d0ec206bc2a4832d14da0b9c5284a6d835e0cb4381839b14da462c343889d13b22aca536c32d14da29da587c07324cd2c363f48b5a94db57f405f47e994da02fa3c6c8570b8d15368bc83dc86930e8c59440bf817e1d5c05f854d0e32142c38182e50f1a06bc2a487e90cf618c439c889f113a225c3eb87eb10a242fc392862906a61efc64c86a70c3607dc51783a3046e1a6442f82950692021498847e9817e153464d8625114a32823dfc3af29111e363ac80be8a9b1d5c27387190e060b943ac81af0a920b9c1a385fb0c8a19442fe85ff0e72227444b8cb11066) (ReplayFast.packedGroup 6 0x312c65280bf17ba4a6c26d8b5484bf0d4c043862508ce1b6412f8c6118a61a8430c84030c3d097e04383530d021894233910f09ce1ce444f889d0fa220cc28183e30c161a2c36e86db0d461334a6083110d9208bc04e8269056e16a412f8b2089b7136c4528c708c3f493444e883b20b6229462045af8ec216bc233808706a618c4632861f16ce136c317c8a51915187e94d861e8b5f0d4c043862508ce18c43b08cc289d3021c1a986250c62119c2d78cc30ec21b7c9c383530d02021c31284670b5e3184659873911421dbc44e88511066443c317863119861a2c4fb89fb089a18e431b82f50b3a171c25b80d9192a15f424283e32232140c284814709d247d2317c08706a6119c31285af18c21a0436f91531966443c39c88a10ede18bc2e4461f817e2fb22d7c6d92ad2021c1a9863108ce2af49d484530d16133490144db85120e6c27280870e0215141a986d9249a26e444e883310762144a98951b022a0d2c190832f2652187a04bca67012e021c05f8a52812f025c2338a76812f0d4c26d8097075a1f842ce924d112e45343a392b6812f0eb404b451f8a3e100c914409789b61a9c04b808706a61b643f0859d249a2274919959b180216bc887859b20de149c91444db89b64a045f944db86a60eb43f0859d249a225c8a684da812f119c1a983a1012e2ffc3f0924d112e45342ce959b17e6136e26d874782c64ac226dc57509d652245f840978742021c1a986d909b6025c35387e10b3a493444e8897246645348768163256e5224600409787422bfc95889bd08ce25fc4c1809702de1d1c01649bd8742092c92047478d521b641a3446786a626f43a391f708ce463404386df17ae31aa3a3c747114a47da3a3c467137a167436f90fd0e8e4e1c5344747a1fa021c37e918b112e42443a3869f23a943f6233918d137a167404383530dbe168c0d790fd23a218c48fec76114e531ae2ce832d075231ac2a285a3238a06bc87e8a292536294a8fbc467137a167404391e7065a497c52f51e7810e18941a951d18a8a4712233c9bd06a6119c2d2924d112e4244043835323a20a2494d91d5114a0cb48ebc62514bd47561968c6aa3a347444529137145947460438353226e189451a456f98363282233c35308ce15bc5174467a536119c52c51c587de462c91591fc9657229459551c1912e424489b518d86a6119c9268a55112e4a6c8489137145515be2b7913697870cb45e1518594f6169453c516784c6034c12e50afa29a42ba88fc32d178d443e2a481aea17b052406c91c0937b0d4c4de8b498ade45b259acb4925362f424dec353137a227492649bd86a615bc4de80870dfa119c36c87450d261a7c59a9233114a31ae52b929b14592cd652f929b146926f61a980870dfa26f434083a5255126f652a80870dfa0d4c926889721221d1434f929b14551be65a38a5688cf0cb4043c087137a0d4c23391d9112e42446358b350df2298c94583a110b131ae37c90bc810f021c59a835318d626f423391d9112e42fc37c86dd0db6443c2d08a9f08a653d4a3a8a20a21f0d4c4de846723b2225c8489184a17b42f453150ed87424ac2233c467166b0d4c34089bd0e72225c84886f92099119e8768b350712119c1c186f91442021c1a986810e72227c41188610df21b7436d868d2b1253d411e844323ee29d2876c3530d0226f439c889721221be494d904ca17b26f463586f90b3a168492f8a9ea09b44dc51c4ca78a864b8a60ec18f090926f660e89bc992b1b7c92c491d87122472635c6f918d62aa2637c65521d931ae3b08086985f493444e8833113e208c27383ef24c652fc2df8502983b1d5c0434c1b899a112435191dd095654a49d48310982b139c1f7850697cf41347f44bbf87de4d8c96b4bbb8c462ada59ac6f914c52c5e3a1876295d31c2488f48e58e0e569a319c3a91799021e37c80870c6623941d48a63253628e2472c0870df22f3455d463396062aea25fc5f907124a9444f91d8897b1a5c3a5408786a61a0404389bd0df21b7c36c8abb089212fc51c875915521ce425e8897153e42fcade85b7075a164460d8a62897b1be454284e706a61a042fc8739113a12f41d68a6305ca188c4428ab70e1e229454944bd86a61a0437c8a850e7222843b78897229a227441984e705ea1b6493b94890b3a2a4c95b8543242242cc25e8504897f1be455d8a85010e26f417a86dd0db61b6495d929b075e49ac3ac8a2114c656f4a44859d155257bc54f8a932402227444b84e70a86484442b8833229a171c28292b7097b12fc4564087810e119e37c8a84810f26f437c8087097a119c3ac8c9488cf12f41a989bd249a227c430875908a60d4c37c8c1d25ae076c23344bd8c66021c1a98681137a1be436f86d90e72227c44e889710c2208c41990bf11ca12f4ade84530b6e0ebc1d68591166a306c5df44bd86a60fbc25c92d708c6076c22184678dbe1b64ade84670b6e0ef41db84bc91cb30541f78623194622948ff8c6e8c67021c1a986f9185e329c129889f10c24b5c0ed89bd0db218cc1db95bc8c671b7c36c95bd08a6119c2db83bd097b564c2c84253a49a0d4a043c6f91576139c1a986810df223944708a7507de20e4926889f113a218441186b510664b5ca5f92d5010e141c28186350c6612f41299421014126f637c8abe92b757a439c48ad81ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4f2a9f4c6131bc14f663098d82a7771a04a59924ca72310b42198e54a71b371ca308ddca717180430293a2a713096412d8dbca703182c6e685011a394dfe6728ced0a02332a945c6012516316a9b7c9fd03f224ba9b5d3d91a314a063058dcca437486c6fd4b738cda1bcc940434986922dca8cfc6630cd6467a9b3cb2515be02fc57d51fb8c0a47ea9b2cdcb19ae11846e353639b0e09546c951b9a6c646e2882c66d0cb644129b1c38b07122dca9b0c6630cb61b2286cc6630cd61bcc32d8b7312a64364568535399c238842308e28a6a3180c9ea83ff0b3247529a4c92b125e52f297fccd31b0e095c6c0491192222434a5e52fb83de0c5c14152f7851a360a971c22304054b7e10b821b1b794b6e6e28e05060634a2965c03b0cda196c14181eb01d201ea95fc6010c0614bc20e52af9b76182c6ee52ad8d0e1cfa94ac60115714a3684d935715bd4a2e630862518cd4a06a5e837ea4e34fa46c05267a84e364a92ec60124b9493e37986dd249d2d1e335865b168d45ae302860322d5497e1818dcca4bb2ea43118baea4b30e640f752339cba39442308ce6a43f0b8c1c38306a43734842808df2a407066c24251ff8c0247fa8b5d3b522d5327e2cf8c9ea3ff47fc3188623198947fe3009515198109b6302826d23f7089c0f751f7a896361a8fac28303dd479e6e7860b1cad4756335865b0c0610ec8e2c48b07fd2fee6cf8ce51ae203440a08bfaa32b4d6c055911ca31b37243058e50a3030424a2b517f86020c0c7f74c5398a62aa25dacbb5175218945d7517b810e57049575179957e2af48b2c6291571457e0689153828206d2629c1af18a52d4621f919490cb45b44328b50a2a306bc55450af8dfa168488790af270144668878724a1fb13ac97d4b598cb252123c6cb590f1943b603280610abd4386351804f009211248b250698c46297a7e1c6a70e2e188265bc06100ca158a65ac439087e12aa659c04b009e14fa652c6e921c132568fd80b8991b16fc7e14c8b85320252643c1012529320e02794a298e31c0c3878a9298d70ea451c4c5187264e42625c2e51109304e888873c8d9f0e2411986ce98030f1c8a84bff818a48749464bf3886e10725e8c2e31831116604387350cd61164ab34ba58e6a55ac2c84b638e0a1d325aac4e711092d1e056848c88d74b340d5446588d6191c2324b35a31646f496b4b2b874a45fa57fc67b0e752766384936a91471a0c39d47fda6be1ff4451909a937b19eca7645b5847a16d24c1c0872652080411283228c73116c2cd42e7810e0b9a317c1e11b89187e27585a50e0e48ea2dac6af230116a6045802c8adf1a04898451f8e6a54fa1f6c0ff0e810d4e8878cb70a863232129c087007600e419341bb817e295a07fd17906dd025e2e19068810f0d4c07f8087012e18bc38084e50a8a094c92689b9113a20ec428872507da167c0dd43ed865e457a129c0870c5e025c2a284e50e0203fc1a9825307da49344dc889d1076214426143ed8c5e021c05f80ff0b6e021c1a9925f23ad094e1f68353010e18bc04b854501fe139438085f904a6227441d8851110a130e3808725065e147a1f6d1e71535025e04383530c5e02fc31285a901fe1b6404b85b50c3d025e1f6808706a618bc31c81af0c4a16a407f856f012e130c1db9488812f025c609456f87da021c1a986310c4a16a44c1828901fe16e4452856e87db021c1a9862f0c7206bc926889d017e18942d480ff05ea1b641f6859d0c3f49c45a3451b8892146a2d4c5a90c5e021c4ec861f1379276607f83ad13060a2431780ff010e0d4c36c838f24e249049cd874f0eb206bc88786250c62320c95f861b036631b423d8200937b02fc5e8498381fe1d643178087017e260c30f80ff0eae2cd24c1c61f01fe1b644c185b524d603fc3178087017e499c3ab8b2e9307187c4c189bd06a6021c312862f010e02fc5958a5e937b0d4c3178087035e493444e80ff05ea1b644de8ba507d926f607f862f010e02fc3ab8bda936f02fc52c498381fe563c1a980870c4a16a44528b628e8f085415e87dd0f861ddc00481e28d43011462844c3a49a2274428883307de573c88c43ed8a92139c419850307da141490f924d22f6480444b814110ae45348c492b701b203dc08c879d103618c426146398eb203fa317c5a91506187e043863106a516be24b83e08b531d5c07f44e9913e493226dc1cf049d119e24281a50911097e44e918a81ff021c1a9863108ce03fc12f8c310c4a330c63291d10c5d03fe1a9825f010e119c26d84e9012e493444b914d05ea03fc22288a5188245dc3b08c5281ff18e431b84e72316474444e88332a9203fc45289b689d318e4312863705ea30b44fd89f718c203fe1f784e70d02462c41c889f113a208c419956f297e4b5460a850301fe03540a291f489b7097c1a98681010e189423386df09b630b46528c6107de13a4659910f0e72471444e8c871066214488c95cf08a616ccae444e986a6021c312846709b64b2c65244db89b613a4965825f012e119c0438353114a474463844e989b6119c9658c4a89b7136c2338a8689b7097c04b808706a61a040d78739113a21441f7883322320e6cae7425f89d20d4c04386250c62119c36c85af04be2ad46548cb5249a227441d86a913b22294201905b1915097e04385af09d20d4c312846704be) (ReplayFast.packedGroup 6 0x4e46b891811a9d2ca669487c1271637746e38b2919ca35be6b78e211bb7096ca214d6f833a395a594c199165235bc7104dd99ca6181406d80cf01aa03646f98d0919ca367c0cc919b165238846e38d6f84a2510a694d38b1a5134e61e58d9e9a5337746948d4f0272084c01880450f4a35a43b9833f1c7a0ee469c8df29ad3353c3008603083e109c728841d1a93142c3ec4d3981ae0eec6cf4d299bba0f346f9820f008a00c465f8d390ee6035c6944d39828234a61e78d9e9987142c30086030a26146472a8e711ca1330602282130ee532fe20f9391084e32f695f8e50975f1bcc36e826d064a50c25b0c1991c412ca6335865b24064c0a4fdc141023124e68fd82510141162e06b858b057924be06580d71a0124b634b869b16391fa631286231575189e6a181011a410c7e06b81b485370a6c4968ab3063e0e8449c860114a22ae453287e90c4e24bc51181e11b7e0d3c3118abf0eba2af2497c29b07420c7c4968a650fd2189c336865b0592440a496c29b074219b437990989253198c3368049009a0ad2313c6630cda1804866943105590c7e30086051652082414d83a10cda49045d78cbd066224bc6e98cbf16ca24a45b0892d063e2ca43008605041219b414d83a1248232f419883331a82012c65f89fb1bb10c7e10d831f0792347c6c181430c4e188c9044cbf85362fae1d18a64925f0a6c30091fb05ae24bc1d18a5f17d6188c5f64cbd96521804336829b07424904302820912723754a429456975f24e437986dd175d2ca614d83a11272198c33686f30c021b7459482ad219a2ebe1cd832296530a6c1d0893905920f1c5944ba9867e3512594c6630cda1bcc36e8b8f064647ec15643fb9c8e366214dc29b078e0fea590c6010c0a088c102462f8c5e36321fdc29b07f60e6c5284a07807218143018091020600b2316c67b0d0232fa1fdc2f5053618b449c8605073a07cc1db8df125b637147f0819f0312338c6b7825701024db219ec2e50466306214dc62d252a0cf470d89390de61b7414d8d4907f6321c1924953922202ea1fdc3fb14a10a6e1fd89391c061bcc30086050dba010c19b813d1bb2081410482a9053643341058d071bde0c8c066894d17524974313920687f724e470183fb0c0218141a689531bb20824154829b219a341c6f78dc328a2281c6b693b719c2095c03f936c940f021416189eb8c462aca4a9c9391c060d3c17a8605066e35244a9812f00ea05340f8942c92a70bd449c8e030dca181436e8101285a07c403c86131c4a4afc3988abe92231e2c3da81b487f7012c02689ea867b24e4488833d003a018400f8953024a514219ec9110c5a198c33686f30cb618043028603164250dc9a38a07247e0b2413f81db219a07c4157807900ea02240168a51013a196c33694370de21bcc30180b307f60cf41c38beb17821a045d78113026642845944baf97d6027433586f10342163c594cbc9177e2f7219ec6050c06058c0c79089276a0e1c5f58bc117ba0cf45e44a078cda1bcc5948387140e2cc2590c66d0de646e491f8a07a6920dfa488c62d12721bcc36e8323122227ee36e89390de60c8c4fd91fb140e180436e89390de60c8c86682530cc619b45b9935b1662447406182ae95a335043098d50940f27ec501c389144527ee49c866d0cb624bc4f3828293ef359469c83371ad1279e37982530dba4652497c2c905ae5082488c601219a198c336860500c6012449781ef05920aba317d3c91b0518b631686010c0a0a24104862f03f2376c1df83b71222330c5f549119bb2374c33686f306fe27dc4f38cd904b224424f3cdd91272375437986050dba279c0c3832503e62b4412a8dba93ef1bcc336837f1272375432d8251286e0a0c4f386f30cda0dfc49c86dd21b2061c93949e7830e50aa317c62d0c0227f44fc8a5f13ce18ba4f5cd49066e3762317c601197a19b4379860524824b045d78b2103e618ba4f3c3b716e518b6172828912721b94335866d0de6196c30086dd0c5a1c7c3ae873113ce4dbc0fc8cbd13f21a04a768baf07360c8c192935b03b60564a75911d2786585459a8b21185a02ac8858489087e0b524f3c6010c0a082449c8dd51bb6087c1df83c1076e374c6c18dd901ae051c1c3835722c206d2316c6010c0a0a24104893923fe34a46ea8ddb043e0efc1e083b71ba6360c6ec80d7028e27dc3168a031982281c313928a8c5b189431689e713d64a2a4fbd1ff0c0227dc4fd8cbd198a18dc945c3891f4934a6144860127fe02fc94549398c024e2c1de83c5259651d41d18e1b1bb624e41b0835b02ae4ef45da8d29060a3712a3ac663079a19b49c583bd055a1804a2bd42116ca2d843ae862516d14b2e37983c50cda0ef41bc860117d6297c661c6250c462fbc3ae8bec92731bcc1e2866d077a0de433183cd27160ab43009475290a386ca3a81f90c02198c1e6866d27160ef415686f3078a0de4a2b92cb1272330c1ae838724b94b2e1de86010cc60f34336938b055a1bcc1e2837928ea07e4a2b936f0cb61b241c4838716422ebc88284d3259552161d19456a8eb198c1e6866d27160ef4156860128422d945b0875d0c4a4ffaa2bca5f03f22cc2a25d06917d550863008b6516ce188c5b053ff998a07e45b453e9a7d239729ecd3d91b4524e68ff8601157624e466153fd886610c473253cb8c06)) (q (ReplayFast.packedGroup 6 0x50c018879d284643ba007c31f1ca6054470481430062012c1da820d0f3a1fbc3f98d0900821dcc3e0882b1b8e0c0ca3581191ae203cc00781e30b52339412d8e1b1c4116a63028603006e16a2415c31f1ca61fbc1da81511c12050c3f98d09041a1e7408a86f30dba20ac17a8325023203dc70d8d709057054408a8baf1be6010470481430062181419581f31bba09449e747f3863e394c3f7820d0f3a0ed402581511c12050c01886050fe637cc4158dc7007646046b880f702320bd4180832b03e638846ee825104f2330467291a30fbd20ae106879d0fe637cc18f8e530fde0ed402581511c12050c018830328d604646b88007001e46043b980370f82339412b81e28fe7012c0a88e09028604545d78dc7060651ac08c8d7101e64604034812e8fdf036c06c8df307a2367a106c31f1ca61f14106879181b6033c6ec8df31a1237743c2c2230c6f0a74101420d863e394c1da81511c12050c01886e50cc6196c36e90ef008e01140208e511bba342410680790872080c72a8731053a1c8c6f986c90d722aea106c031063e394c1da81511c12050c87780411a12011c72892bf094a395472c85bf008a37740a88e09028618dc1958dc70606083449e81bf0386367a31bc1150de6180436e90cd064d0ed620f842f084632f472a431f82a238243c281150de61b7419383250c0243346ee83311c7a0c7c1da8d9e863f18dc6b880f702a238243c282f5022a1bcc36e8327028604643cc87b7175e0c7a3c2c6371ae203dc0a88e0902861e4408c87990f6e1e146cf87ef063f0c7c6f947ef82a204545d786371ae203dc70481430f2204643cf87f30f3a1f1410f860106ae2c849c686c70c624fda3c2c3d10fde371c31b8d7101ee054470481430f2204643ce87851be620ac67282570fbd20ae6f987ef1b8e18dc6b880f702a238240a1879102321e7c3f9821f127220ac12a8b6090571804566882b159d24e63f7866d0cb6066413f482b82a238240a194a88fdf0544704832b1bba0cc41e08e3c8fbf020406980a08f2318dc6b881511c12087c0a1811500621b9437886f30dd6181436e83030602371c710803b175e007c0f9832b04f237cc1288ddd19ca034c02294330f061ddc99a8cbf1ca212648f846378c6e2ca46cf463782a238240a181150c6e035c06880cb1be633946848baf006e0634024849d2302514472c8d4f19862bd231bc1511c12050c0da81511c121ee43dd87df041a371c3c882f50c6d1e460a88e09022a2ebc6f9821b028600c430281f3065609446ee9335057a394414684991a1118de0a88e09022a08346e38baf1be6086c3dc87b70f32050c0188119000e03d43bb8cbf1a9d08363dc87ef0f6e1f043cc81430062085c181811906ae001c00787770c6e079a0a8c20d1be605446cf8141063e1ee41068df3043a05446cf80d7028220ac01887a70eee32fc6b4478f80fe02820a8cb2902a108360a88d290f3218141068ce5006e022c8cd818d1b8e388418281811b3e050408c80f301ea44740258d4e841b34a48d1878f041a342403f80a104a247ec3c88dc6841b1e3c1068d291be2371c1e58d9f02824c9c3c8c25b1c8d1e3e0688d38841b0bd49de8dc7060a391a0adc29f243905460ad8d9f1a52468c6b8815119ca08341e58df2841b034c49c943282b735c40a88ce51a52468c0a094351ade24e43c78e2082a335c407b882b1a521e640ad8d9f0282046417a93bd1b8e083410c8150841b083402c8cbf084e35a472887a90f2212649788d0890570114415415b97f637cc0ad8b611adf03dc694879902320bd418293bd1b8d056e0ad820d01d200dc69487c1028a04e472a8d4f087e43548ce8ddd0452371c0cc8e2104aa510a5fdc20d006e03dc694879904562fec08c8145027239546a7843f23392fee302919b1b8e0c145b041519ae203dc69487991b3e050408c82f5277a371c1828e2102a21e3e1e18df282a3367c0a08d710062035c3bb878f02a23424a2d828d10574e2c6ee41518062367c0a080d70eee1ee401b820d022a1bc437986050c060124044802d0226054424e8e59036e16f42e08e55087e4262106cd290f8200c49c58ddd008a37641068df3041e35bc6cf81411bb60a241468d09287620ac6b7938b1bba08346f9820f008a508c0188ce512722fea415c20d1be64e2c6ee8031008a34a43e08dd9041e35bc6cf81411ca6508c6ed828d1a120a2435c877710564874039806f260a131472a85bd21331cbc2b34ddb9ca61ae4a1192069adf08346f98d290f824e2c6ee8dd9234635bc672819b1cad35be49c94331ae22ca60c28e569273181412882572612371a106cd290f824e2c6ee8dd923462ca46848ddb19ca01fc1068d9f014209448fd8d6f1b8d08365948d091bb6339403f8d290f824e2c6ee8dd9008a508c8d18031028224e46e3820d0eee1e3c05c4ddb878618148cd8dc72716377469487c10f323884182944304a2376c0458d7101ee04640a08d389bb719ac32d9523090a063c0cd8d711b3e27ee07b89fa965334a43e0938b1bba37643cc80491be2371c5948d9f0282376c01b8089223a03cc1398e211fc30c1408c42738cd6196c13981a5090a4c0a6edd38b1bba34a43e08dd91be2371c6728ddb1c8f0f0c7104e1b8322395a6f8c049045634a48d1860500764ef40f7919b05ea094467293272866) (ReplayFast.packedGroup 6 0x20468883b51af130fe66b941519b930f610f82191c1a50546e54c3b8c0230ec61c93e1187e30dc311875b18791e46025879098bb06fca6582bc83cb003c69481e498b3035c0688cda98af052409d8d5883cb198c00781e51a9d2d261e281ac8917011c0228dde83cb122c05b93db16922aa40f2800f18fa31fc336865b078a0d741e6875d04fe39a46e7940525a52f666848e60969302dc0d986e50bea2d24650829a96932d2405b81b30bea122c3af800f007a01248b586011946317c47285ad19092d2605b81b30bea1674245800f009200f48b5916d11522d243af8c9d240231625a4c75f0ec21fa2585cce5001d122e05b800f009200f48b593db03661b94335860307fe48f424585f518ae3174650829b0d361bfc2ce916b19322d2458586890ac20e0c1c48b7317b132863a8952c99331bfc2ce9247194131760d985f50c02317464c84e70b3a49442d8829a98bb06cc2fa859d0c621d8462e4ca18eb20a6a62ec60119421d6491a829a98af122c3008c5718aa1d8462e4c578c0218943b08c5518ad325e9c5942489171c7c3009151188507960f2848a98ff19ac302860303de48f41ff4c4f82922b460a38e108407082c101942493ef0364a27448b8cd6003c331915683cb02dc00793d500ee079424581b30dba1b9439893db0c022b4454289f71887313c3128c4c95a31b9436e873127b606cc8a889f78bea16b409947c3955206bc5bf448b8092003c01e865b19ca2b0c88e86f30dba18149ea80790cd648f40f7832723aa1b9439886f102260634a949451062e198c32d917c83cb003c02493d500f201cc9d4803d0dca1b7439880b727b606cc331866b0cb6180c1da83ff091648f4561819f19862dcc87a8ba903ca031414f86c90f8617d43f747c3a7b643d437286dd0e62198c32d829f0d920c5c1d086f10a7617dc2ce875105361f0c9f88abb18fe12f42728707192e22a23e1c60121fe447c62141e58cb62b0c06293db1ae21b9436e873127b618046cf89f70f86079452f8bad070e38d20f2cad127d20794a9c4d9f8c0202fc3e18a5f0e464bb26b8c6630cda0ab437286dd0e62180487f8c430f860b441a78b8298872aa43b08aba9753180430282048f8737545d48e0483cb4bb45688515066638fa05bc00f03ca02dc3e18c4299871bcc30286dd064607bc63ec07927a9310e331866d0c02181467293d500f24754a9483d107824f025d8cc7f28062e9e314862518f91f0e0f2800f279653ac37286630cb6181436e8197033a4f5403c83d1079e493c364873103e218dea2883178c022e9c5d887e90c622eaa05bc1e5016e003c18b8d1329d64f2c6888cf50dca198c379865b0dba0f241e883cf1a0e0c943648d030e620c049fd43179a52330a0f2c0b7001e33ec69483171b0208640198049007a18043028da70862310ca758dad1ae2361c31b80db1b3e1f0c0f28d3b0202447404492ff2746360c97482f521e9367e1da8d610f0636cc301941d07fe334c22d808128d135c66d386031ae203546cf8cd29ae30c5c3c28d8318860ed4024803d0c0a180c6b88cd3011200b40808d3b067e0cdc6cc83bd1b1935c66c180451ac2369c2188d81043200cc30180811ae21dcc8d18dc7a9320ffa6b8d4eb1b5a052c1e68d8c9887369c2188d191b8e334c06a8d711bb6050c0a28d8d188636b26edc3171b021e146c18045043200cc01e86030ee6468c6ed8d611ad2522a6edc7851b06038402491811a760cfc0ad8d989ae3369c6e38cd301aa346421883171b0208640198049007a198c336865b23ee1b2497f8281120a35c48c08d3b0272180c6b488929ae324146698d191ac250cc3c18777028a35c26eccd990f0a360c19f8d3a9b8f180c6cfc3ff08fe36ca6b8d4eb1b5918de6c686e50dba150439187310c6d0c5e18b8d8d043e34a46d384310dca181430186dd29d636b4398814b0e4618dc8cd91fb19a609441ff93a901aa116c6d18047112518de331865b23ee1b2455d43179a52369c302860304524ef4a0a81ef05ea0c5c68c94eb1b5a05146b8941d00620944218866d0cb6334c14180d5264e330431b8d829ae319ac91e8ce49adf14ac2554bb18c022ec45d34d6988b60ffa6a8c13915e91b3e34286ce816f003c694800f016e198c6a7c66b22ad330e0c98197198534e630183ff1cd2116c23f94a719d134b6331866b095d34a621d93d49a1339cc28a8d5a99cb180c1ff4cc38cd6196c30191c4997f09549744cbd9cf6398428c8d5a97f74ee45fd850f0a2635425fdce5f0a3235625f9c04b021216a25b0d31501412ca633586630961083621c92be801f003c6968c8704192b3637286f10096013c29d47ef8fde2aa2106cd4f1cae003c696818b032e35c41068d9e940f0124950420d8276003c69681a30342388467280d1041a46b4a1a493d887e157a49cc6c726810b0e14782c2905710fc99b47f3887e15923f7c60127dd1e46080911c876b0124503431f8c02180c5f94279a34650ca106c25104b609646e391fb1be505462a7910f0aa5003e00781511c12045410d82171be62ebc6e3400f863e394c0a88e090286003c6a780f5076a339413c81190f3a08343e2879084f30544704860505ea0c0c1808dc71c4209e40f943b5801e353c07a831f1ca60544704814301aa083408c82f50606371c19583371bb9083602181511c12))) (q (q (ReplayFast.packedGroup 6 0x9ce068800d0982032c664878519b2507c24c8ce70c260004300957704da049e66b860b1559003626080d9018e00041f1866d0de6181436e80372336049c4fb82731b96012404487851c5237841c083c31aea0dfc1dc8791001a0ca46978e41060a0d9c51e43c38c0a466c6e5800107c619ac32d93b71a5e510c1288c1d01690ee606c81271aa6036409384c113ee02243c28de1018e0cfc0068e408703036409380010c0a13048cd8dcb13ee1e146f08049006e022488e80f307c609cc02a87c50f3a0e046a9833f066e39041dc8e0c870338a401b87911fc234ba0e3c05900ae1f1c4049461069e18fa093c0cb024e0e042608605233633f401b86630cd612d4313944d006e049c30284c12336032c67e83810c4e2fcc68580010c1619b4379860109664e2c1e18cff1a0e0dfca398613102e297c3e09461070a071a259c0cb024e344400084c10c0a466c67e860b0de61b7468184b319ea068468946278196342c000860b0dca1bc467b8627087e344429d85151519189e0658cf70002130430586010c4e34449ef851518f6184c5908cfe8c4f032c67b80010c1613040638601164233fc30989dd23260cdc68144c780aa016431343818982032c09386e50de20c7c21b84971a260e0429c85e10d8e4cfa1c0c0cb0982049c0008605233633f43058437092e344c68a92bf1a2217046888001070214040d08cf48703179c6264127824e063c0248bf3006e022488e80f3098e356a163c30515e904b600083e3231a184c95741278c0a13048cd8089009200dc88e8127093a126440f86f30dba1b943788ba50f0a031c00083e30cc619b4300892f001a1d4c1c0829b018a04b4957860b231a371430983a514bd04b624c849d009200dc044911d0dca1bc454c85a50b422a345518535025a132c5a882c7260524be37886f3022606846ad481f89821e1400086011bd23744731860b0c262ab2093c089009200dc88e86f10de6049c08980f30342131a313d3190255131e093805500b2000424e8499197a398409583d52631130606b80d90de21bcc4978c591bee01240448037223a13040938dfd031e068408944c1809200dc044911d0c4e350c5f98d670982131c04787990f6e06e2263cd4317e61bcc36e86e50de212745d28049006e022488e8627022a00041f1921b1bfa11e42f0859a8983350c24e8bf30de61b7437286f1174a16f46fe83ff88f2166a0adc20b043a087c10c815b1bd5079606b81be816f126467b400f81ee5172006c29f0189000600794eb1752000400682132716378a006c00f03ca180ca0e800c80b71814a08919b284900360008213001a2ea400781e5279602dc1ff8de10b8a016a1ffd38b1751056e336865b0c0a36f497d93bc80b7016c02b820b0c0a347c66c9425277a07bc17a8251264e51fa054c0e102b500360008ba9282a325a000cba9001e07949e593fd016e180c0008e6501b20034054941d07fe33b40c5845b1af2522c3c4881f098e1ae41e68dfa8153000464c8e5f001a02dc00781e52796399406c94411a6600c499a84c0801b003c9d48ba90696313c61f800119da02dc00781e52796399406c93fd18fa2c2c22d93d5001a35e4a50948b1ab21e0c3bb8c872881003600781e527964ff40008c4f19da2ea41a58c3f18fa2c2c22d80b71cca03643028079031651043b991a3015209440f78dcd04b60644a1340019752003c0f293cb016e00042e2800d01ae0f346fb400d816e00045d4800f03ca4f2c9fe8c9918fa05243018c8500621dcc02e91a30f3220341ff800f03ca4f2c64c80b70b8a397422d847f19d2028c005800d28da150c2024c85816e00042e28ba9001e07949e593fd193231f40a4834b0c0650741ff8c85187e33a422d8c7fa9561dca000c00f0c0635a40f2800f27964ff45d48c99000113063dc81bf016d000663e80b702920d2c00793cb007a180c9ea83ff00ca11fca0f8c3f0ee601748d1881f09823974674948b1aea028ca5380011a1a14548c08d52987f00c4019802f187e332a63ed38b0915313e00781e50c06507261ec0f70ef12ea600781e5187a2ea437286dd0e6202dc9e5860307fe11fc6768ce919ba1c8c2e28599155130f6336865b0c021814105821d043e08641098deb1b7e37540f7826d21b52ea600781e5279630f45d480b701a200bc62793fd275252747054c3d975202dc068802f0dca1b743988c4f001e07943018c3d18fe34cc1ff93a908b6397c99a878318f93216697818b1ae931fe3918aa9001e180c2cc83fe987b2ea405b809d0dca1b743988c4f001e07949e593fd275230f43919351155130f663f8e5e975302dc627800f03ca4f2c9fe8c3d281a2ea47088c7f2752397a63fc21f016e0344017800f008e4cd43c1802f0ee61e64302860327aa0ffc03c845b0146224c0058251023207bc92f4ba9816e003c0f293cb187a5034068802f0dca1b743988c4f27fa00f437886010b8a3834391821f18fe326472e8047266a1dcc3c187991942150c69c93d51a1a019403c9181175214ec9f48c849943198c335932d1aa6012c8c084ae99334ea40074c7f816e003c0f293cb01a2515463f93a91cb931fe040802f0c064cd43c18dc6987b02dc068802f189e003c0f293cb0c060ffc9d4845b0316515404080a30f0630f499a8e5f0b8a397261ecc3d043e514a63ec0a3294e) (ReplayFast.packedGroup 6 0x3e1a138c437086a3e042308f7a84db18a448440dd808a3d740208ecf053a3d94028865f1efe357c6ae80dd29ea1a2c86e93031eaa3a3c12b88ff04cf182c132d4911ef503767bf80451eba0104767829d1eca237435c805389323e02028c0411d9e014406080411d9e01440718f8101ba3a3c0708f6500e201147ae8f7f0402081c99481d30c2e3d5414086c904ae2414004c0090d723d92028cf7f1abe010476780511aba129c04a405180823b3c0228f5d1efe357c6ae82a5054100260228f5d00823b3c6ae8d5f1efe002463682a080131acc0228f5d00823b3c14e822301c20b7400483cd1ed9002613b8e8f00823b3c128800500a2014c9908f7f0012357c6ae825104e20a84133826504d909c6128827504e209b67b98f5505fe078a0c6d31728d5055635c8431240d016687b92bd04010156006805900aa34ec0cd8d5a813f37f40668d1280ab01640068055032606846d9405580b2003402a8181031e36ca02ac059001a015400083e30de21bcc3028113024e027c68c8cfb01ea03346c3919b164236049388d8302aa06946c9830502324c5ca304155801a36ca04fc6f10de6044c04f805900aa18140ae819b0332055406780cd1cd217bc21f855f0a1637f48cd8d351c6a0b1c6e741558336049c689409f80b20554136829f0336344c379805902aa09b40c6829f03321bc4335819b0b1e1b74302919b219e033c7348e730c0a01648cd809d27be0c7c69a800107c6140404f8e251b924634a17409f81ea027a14fc00d00aa00046d68d1919f6140407a80cf0236369c3cb93df063e1e8c3c38da2831b18148cd800107c61b7400686f3030206346d68d191b02364c1948501060a49c45c0426d80b2003406386f10de6049c0898181243a0a7c6ec41558de2016404e800d0de605546c38dad1a32033406d80f519f6369c24c812727be368c0898171013f145404f415580b219ac37886f3033606042c78113024e05541dc8d110a2a09b21dcc50b019e03346fb8dfb063e14546fa415582aa09b40668dfc84db340468583b9191105563788059013a1b94201853b1bfa033467a80f51a22036c04f4127806e18143018a06813f0154000850107e230e461a86830e72446caa74059801a015400083e30cda196c09380d300b205549ef831f04da37d46c38d431bf614546fe8197033a348490d828301ea0fc404f8aee84db055402c93df063e049c064800d018e00041f1860107862c841e58d3b19f636b46c193d91b460cfc28a8d9918f60a7c938921d04da50540d343c3801a2c841e8862e82ab05540934059824e01640aac0d5001a369c06983d11bed0166260812701a60324680849902aa057421f8059078513061e88154896700041f1860b255e274c19b8d3e87871b94378849d0a7e157a0aac12701a603240068cfb1b0e127424c800d0f0a4f646d180491a7610fc063800107c61b9437886011b6e14fc28c8c7b135249c48c98227175e05645a84059824e003402c81550bde17846d9415581aa00342f88da680b31b9437880590b5a14e202cc127001a05541e184b30982016469d85e91ab513066d685e91ce512ce00083e30cd6196c2f3848c80b316f406980c9001a015402c80010c0217cc67d8d871b461e141ea851527b210246038c7b102a0fbc41e854e8787055409380d5001a198c3358da71cd2175425541558b7a049c06480d500b200041f1866b0cb60c7c2448d531a1a39942528e6d0a2612cc6ba83b51a5e140461d4127801a334c0938ce702aa130467480cf07863322260c5ef07710f0e0938ce702aa0f0c2de800d19a601642f8800107c619ac32d8499091233c466686e50de233b429c85130966333c1da937f187512ce289800101fa2a9454683ef14d10f0e0068cd30bbe0f0a1dcd3df063d05560068cd302aa065c6774155824e339c0aa8cf107720c7c1e143b980020f8c0938ce702aa33c49e8937f19960ee466643c3894a33a40678cc88773142c07a805526350556665812719ce33340068cd300aa016437286f10de618142ce81550a1614e40ae84390ace33bc0ce8ce121564d1c57a81f3060a335a1c0c7a30255055666580f500020f8c37286f30dd6180436e91f308724dfc67685130701049e6668127199603d40aa851900020f542634155999a055466483b919d2036c66d878519b2003466983cb066e33721dcccf102aa12746644381a7c215420aac127199a0554677800d19a6033466d8ccb00aa06746708af505ea0c14a188cd682ab033c6748cf1001a334c2ef850b0a2a33b40ae893c824f33340068cd302aa049c28585190a2a33c467685db07023324067893d19d10e060068cd3077233a406d83d119b5049e0068cd300020f54666805500b2049c66480cd19b605fc66780fd02561ea440c84090c262c8466c412780020f5466683b5199e03f4263400d80b2000406880cb09820034a0f8cc90f0a336424c8ce707aa184c0938ccd0702333c07e83b908124d149f343b98932339c28c849d19e10e06000849919ce0f541da849d199633c428c8273a92a1f62093c0d1001a1304a0f80cb19921e1466c849919ce184c13980492302049a139c0010c0200ec1c089da824f003406884c1019633243c28cd9283e126467386130092000437286f10c0209cc01c814d2742127429a8b51044e049a1c0c60b19ad)) (q (ReplayFast.packedGroup 6 0x23144658c7105c213ac64745f38e1a1fb213ac75d0be60e4c01e875704e9185e01e801712561894a9989208be71d7401e85f30eae28122f9c03d0be61d5c4a745f38eae00dc01d887d007a243401e838b00d2019c01d806b00da0d8c1a78fdf03c227b21f8c3f10bd318c431289ee8bbf021c85a45d5873a54aa19ec037007609041c89398807b00f44448017226e22d2184c707061100f619e803d002e245c2ea803d11ee177c01e898d007a17a41c589348bd347048ec45df807a175427f8017122e23dc4c686cf12ad175601b803b073a21f22b1c7070b46158219ec03d13250c262d1874484a700e401b81c30b2a06c201ec017007a248c89b88a90eda49344ef403d802e1c24129875d124a0cb448a8017124a01a401b803b007a01ac43b88f109fe0d8c489909b07160d3c44e83092511094e3ae833d0ac644dc454876d231600dc01e8253062224ca129d08f04a5158e89b88a90eda462c3848069007a01ac17a909b0eba0d8c2b1897b2be2241a2b1c8ab10a200e401e834f0e4a150488785952a210cf600b803700760cf42b1875d0baa246c49d89c7226e0cb445489590eda21dc84d88f88bab1c24656876122a1158e19e8709002e248c4e1894b0752158a2bbc3972a55158e1708c7889ff021c8e7433da396094c344833d0e12005c27f8383071e24541d495b689ff021c3848017007200ecae090b505be24544ac83a918f1094e0438039006e00ec129832d09fe42d4479887d12c113fe1cc838f11e5094e01b803b1576241c1cc887c802f005c12988ce87730b8496140dd8d0e481444a4017802e03742d0857681bb13fc00b83b9118200dc01e80dd062233444e140dd89fe005c46080dd0aee239465692630ac61c144ba91e312e115de27f83b901ba1d744e14563877223044d0926312d114fe63b88972122451227fc01718ee225c8488d9d0772230400b88cb118a32b4452870511a913f61f7829e877345cc1dc88b31176130400b44c78a5e157a260c70912390cf61d2838906790a7e84d91bd2139094e3af80dd802e238c06e829f04a60cb44ab929b126a426c1c581e1069e0b846044253853e17e406e801711c61bf426088b904a6238c00b832d053e4a6c263863112c1131e06e88e3002e0cb414f8037007a0b44188895507de2cd412d82551d49094e01c803b098e0d2c8e488e3002e1bf414f85f923b222742638253110a139431880dd09820cb400c806b1262252c49b82470d4a0eac16882ad114a0812129c8e306960a7c00b86fd01ba17e4260832d05be094cb018930898f238c14f801723b2227442886fd01ba17e426086250e4a546c263888505be13f41298945114a24da27ec06900d60d8c0438404898f00e401e84ff09fa3c941e28f2c8983426c1c5834f05c2566214fc0dd002e238c37e8069007a01ac260889d10a20a7c1b1898d127e0d3c1c5872506131f941a782e126d20c242808e06853f238c94d829f1319130684780dd8982037445944c191c6130447991cd12c218c44ae44c1802e0cb447144a78d2e19ec2b04483888a489a202c39b2b810fc631489da879709647ee43c38a8e1c0439242a58d0219ec4ef40dd872203720d4c6870aed005e00b87550351099e0c890a083532674152894f078627a413389cb079616541f881c303510fc61c5816302ee259c1718233168a456a1e5c1e10d120e2c4ce8069007200ec0368741113e218484e92b312fe165c79185012bfa157c7fc426787860784344838b006e00f42738741113e2184959897f0622099c45289b505c21c3c4dc43c3921a0ee61ce80dc854b472c00bc017054a09d2163c5011fd90a964718757002e230415280bf12c10a9600b88c10c620a7e05f895c802f0a7c00b42a18d021a2447e429f80d201b494d829f0b3a45bc1c9817702c61d5c3ac8567054a166c43f88c100d601a41b18b1912b624ec4e388f90542443c1c59034854b0e4c91f86e9053e1abc1d88247007200dc00c806b03620f44a5c82ad094a186410242a192760d3c4e3429f8d5e0ec4123806900ce01ac03687e11802432c1564017940a26740348039007601ac036929b06c6253c1a78017136a158c2a28fe51e520c141c99034802f28144ce929b129e0d3c035806906c600e401b803d00da0e4c00b9511298e06c200bc99d22de05dc4e58163140a4a6c4a7834f002e0b84381829f195622342e99118802f01a400b812e853f01a40368393247e1ba437a85390bc6159a13ac99d140a02fc4b3427180fe03245b0931284cf27fc31189f884cb0b8c343838706d50376164952a80a719ec898405187aa017440693230809002602280411eba3b3c02880dd04ce3a3c13a80530d1643747aa82651eca095c48288ff0012182c7c084751ef5099607095e280a73dfc13280531f0201147ae827521ba3d541338e8f08c2182c4b74053808a3d7413a805100a643747aa82671d1e3dfc21b86c5263a3d947bd82570c1623fa029c0411d9e3dfc029827504ce3a3c0228f5d1efe43747aa800913c225dc3058271263a3dea13ac2671d1e01447bf868f0d1a09d421b82711f0200244bb427580a21a3c0208ecf1efe4c747bd805300a21a3434782671d1e0024230897684cf01440208ecf1efe12647c082750d1e09ec3468f550012099c4f0427580823b3c02886610cb2357c6ae93030906) (q (ReplayFast.packedGroup 6 0x1c241a24bc397ae297a5dfc0f701ea3d0a5d4c07900ea157a320c60b085a19025c0c2a7092a19d2562c3a315892de635193a696e70e1c2e74b6385d607ba5b0c59f0d72474a22cc21b21ad115e22b84588d3b1a74ad64b5194ee12e455e4b459e660c0c7f84b33869e1c0c3924b2789ce11141f792d70b262c9c43185bf104a118a593c3ef238e4b5a58cc5270ab92c2e03b9274960b0e6c8554af585c64b0a577c69b0d2e4a72083c58f020e04921a4c349074a0ea4593467d845608a413e465786460bac100445d8cfa214c22e8656913704fc2a9889b00d12b9606a948a95470dfc9a786f305e22632459c38711651fb606c87250fda4952326c64d0c96581a503d48902612816a468461268505a607e816893e705dc4c94917871e245a3a5c5a113e61d243a5884f2159055610e815493ff03f4289812a93f3063c85349f7848e0eac15849f3915e22842d092c893df1a6c5b142fb8bf20c1417d8f790c1927b68ee943b266127a68a88a7c93cf04541a5832493bf023405a444b88960f824eec02f006a3abc3918ebe938f1c9c4e349db8cf644a46ce49d79d82184c75147c58d021f148ec49d385e224da4e5c0e705b9271e0829518938720cc12f47c5a37a00cc01a860c8f23510c18287c50f3a046200bc0170f2126d600b94bc9363005c5b949a9802e45aa22cc01708b1268600b8c82933b005c6284993802e542a4c4c0171311263600b8bf48903005c240497f802e56c23fcc0170ff125ee00b95428833005c20c4977802e54724bac0172a0925c600b926092d3005ca7d4967802e44824b1c0172989258600b919292bb005c9164959802e4ed24abc01726e1255600b92a6929f005c8f7494b802e47b2167c017059d0dd600b8374928b005c8f4493f802e47c249ec01723d50b5600b82d49277005c8d04891802e224249cc017232124de00b9132926b005c88e488f802e223a499c01721a900b600b802c80f7005c03d493184b20954740492f84b2095474d492b802e1bbc17882ef04822fd2492c6f10dce1bb436f8c029247005c21f9182924316f4857491d885e42f248dd3810001245e174917a922b0e7c4f34913870e2f42486c6f519491a8601986a0921319246374907835e2f0a47fc5a11b49233e33888ce91fb1cdc60248f98d062efa47bc38527d9199e341866691e7168c9214183810e060a08cc139023123c607b944491df1084a4944f389e62de22dac3af0b69238e043927291b7021c92b48d5810e4d6a191c08706450ca60438328864b021c192400980860022467c6612441232e1cf8bde918b021c86748c1a21e2b9218ec035063922eea0080008f97084c3e548b98b4248ea08cc0f5023122d623083dc91671db485182e326ae19241b44841a382462a310c049009e12b447786210b762344464804f0092114c25786a30ee2237a310c8ef0092013c256859d214e210445f88cd108e45748b6874511ae1a4c38d86209083013c0248449095e1aa4853884111dd21de8b688d69083234446688d71186207e3828cac8fef0e1c3fb47ed8292051c39247e1809e012c27894c88fbf132c8ed84ad28de2c123b8cc7722223672380c4a91c890c9e04383268d9f14ac93d46279082054230bc617221e2aa42a18a928c2f29f453c8547150917ce12c87de8bd3005c86345d5805e31fa007c0cb001d15de3058501170113fe01780d50ee9113e114831b27064bca202c43f1271029e12d80a687bb0344a454399851e0a34807433d9de63bb41458f0085670b2495e82ab21e65332152cc5b0d0a09441b2899f251a0e1411982e303c21a1444f889d112e21843e887e5217e427412e9167243e0c341b7842d0436050c61e42a1827e04f4823427595560e9452d425380664b62036d10f22a2150c5e9406b829e4222034c13f0255019e12382ac807b0ef4960403b802e012c8dd4039a40a543a01bc025089e2b0c9e3848c803300bc0689224802f094c043801705be101200bc03b002e0e2400c4017802e00ec05f8039007a23da00bc03b007209d401b8681002e249411b83a318320e24483803d879a175200cc03b006e476444b90bf007a01ac00b801904020f7430b403d84ea005c1ee892480770a9413a8963002e00f44b3806b0032080401b86250bd100e612980390076472201bc2a512ba094c01e801700d2019c01c8037003200ec035806d05660a844f683990baa0804190887d056e0e8c1a589df2a661a642f989da854323f4150838905661dc41ee42b3802e22d2152c4ff04a509d68e58253917209d401e82a513fe094c4b394af007a005c152892b04a6259c45c8897217e0e8c84f4253807a09d415289ff0cf622e400b892b0d3215dc12989d70c4e243419e897f231612e41594627807a005c49594f313d115de01e801712560adc15c85771219094e01e82a5002e24ac45c806900ce01ac036825312fe0cf4486838b0462426ca7889ec84a70a9401e8039006e0e4c0e18253034e267459989ca87e30e8ca7642a584ea236c3aa867b054a22e400b83f10c4e0eb448a80bf122d189e33d83a129da005c00c806b075a080431485e9aa66297a1f8c3a1002e2494a7683ad12c50a96313871104ea1c5ca4482a504ea1ce444e83f1157617a44ef43f1917209d41f890ff136227cc17095648c4f49dc2ce95bd29121d5445c827511b6) (ReplayFast.packedGroup 6 0xfda652c047008a3d5a651c04500823b2a650c2191fcd3246026822300f5322602091b48c6b087c31c41398286050409c8f468c5718ec31a862b197530ee0248c3a802b005405a4c7998f2034406c8ea698f33a4406a8fa697272e4c76c80c91d2131466288c7901aa033c73f4c799d26032476e4c5181a203640658e86984f051c09d8f1098134bbc9438ef0972703440658e828e9b1c243a6437186e21382078c0c101e119c610d811c86af0504338411d828604741ab4b89a5560af2582c0cd1db92b96027843500f526b612b8a1a9223010476647f184ae30223d3c62314391e6e06680d31cfd1cce2dc85648ddf0d743b14671828a04e47a640b9922202e2332c13b02923c4a31cc4330fe115ae8d180050141131e07484e087bb14cc09a43818d16309a095c7350b7a32241c0812b098e17042e1879b1cce34c40d0818b087205642cd855f19d635dc22d850b0a5e0f746aa878301fa1e9c9f344c782560e0464487350b7a39bc69b80d90b8a39e473e843902b2062c2b581a1266e35fc2cd855f19e61cbc22d852f1c320f74004814718f21e0a095c381191216f409586391cde17142638e788c7316f42e085c31cce131e21c84bf8e5e4852095c381025638642e18e0e82570e042de812b097e170c3cd8639034a06442634639822a1cd439986ef1c560c94180865c898f170c67580d10e6a16f43cd8d77098e18e4a4544c7828246b225fc12b070205040188c890b7a39bc06c85c51cf239f421c84bf034a06446798d7f098e1e0c2af8153001231e2263c8b515ca311c72d44bf81b205040188e3b060206d4a4087b9000e31e2095c3810282322428584bf1cde03642e28e791cfa14bc6af80f5025638ec1809480825703d40a081a5032233cc6bf808102564c443d291a30f3222d4572908d023512fe28587350b7a17042e1879b1cce14bc6aa8c511aa21e9418091a31c5606940c88ceb1aee166c068949e8703322425f87350e661bbc2de8da91b7232446da84c70702035406d8cd51b12063c0d081a5079a358c68d8d95064a363c47883010f2e1e8c32e850b0a5e1f6469e465d97122e4a263c439026e19742638d3c8cbb04f409c8d8f0ce2346a1c0c439070234f429781530abd0e0632e84391b5219942188043135a346c0d0818b0abe33546b1850b269603f41c049ad808600c43b587a31a92157a332c0430cba36a439a815f02b2363c68d80310b36116c21891970d7236241df83331b35197621c86650ace057c32e48b382a615923cdc5c31cd519c639793368ccb1cbc32ec21f1b1d15ae018802f1a6e068467944bf897e1cd439985bd180a12fc4d685bd0cba19942b58e7908b639f40c28197033606746bf8d3719e64bd407b80d50102028c3c1879b288a0f3c70c465d9cfa1cd4337865d0b36066c244466582ba523a2b5c7350b7a166c73e85bf1ce912fe1e0866f0cca12c406f84ab0822491437686e3196626b42de88b3194616fc6528ca10a72057403d8cab0ce2329439a87330b7a0b941d18bd315422ae45a88abd0e1a21fc34a8a23156612fc2b589b88ce31ccc37786710cba1cdc72683c907a21d8c0cb819b1c3a2c1414191b89957199432e82d90d913296399873714c9328e4598665135a1ccc32e85bd19460f4465286c90ec532961e88dff0e661cdc3ae86b917d9328e7278e7d079238ec1b381851afd22ce33786650956100c92289ad1166393c1d28e4f0e6e297c43283cf06623862459c50b0e6a1cdc2df85a1153629646508ca31a9a44bc72688a9032e22cc6a88d2a99471cd439b83a514b132862978e491cea01ac0ce8d7b06ce38c24d6c9ad1aaa0f041e78e430666383a4d6c6ed0dc639bc39a8733180632cc3378665029e04bc01081091aee326406f80c5051212ac29784111cce51ec167820b1bf239ac1e4819b25ea26b46754c998cde19942584c978cb619ac2444c919b7216fc6d74c8f851a09641384c898cca19bc2554c858d620eca641c26f2a4531fe02280411dad31ee10e821f04263ff263cc21f2aad31c628a8787268a102a502c29d1007088c100479faa960d9c3cf8803071924862738920921b0bc448649d3875228a2008c3ab247e23f49cd89d280174344280800b00222812326c64d2b5531be21d84e093b342fc84882e5074a2762636c43b2681316e211947c98b3199433784ae8f1310841ea80a5080e20343c44c5181ea4f9a2a8c51501ea1542627c15d0abd31361a78aba987f01d487d4c3d9fea40f41818f36958b1ac46484ac1958a2b02588c1d504092bf658885a10b462bf2588cb110b3e2c1a560cac115bd2f765ea859f17b930ee070807a98731d542dd4c05980630e45554b99a17612f25cac92f1809134626b84d100f52e2e32f86590092013c25a4b89971616842d18b8897172e542d28b8a97272e845cc859f172530e6aee8a9687970f2c12a825b1d590f2e1e58e9e986b087c0a393a506ad30761d28b7095ab0e9456a4c1984b630263058a1a980f01cc03c82dc980b3fac12b8eb6926324c477182571d090a965c38afb054a2f22601cc031542167c54a4c038b4616845444c01860a15da5a8cb5115552fd61d48a2495830ea45604ac5874a2b125aec035006600bc74c4b2d965a2f941d18b5c965b0e941d48b2c97a32f7c1d18bd097bf289c5e9c3a514752f461d48a64868b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19841574e1d87a60a8c1164cf9a92233e270dcf4f1f9e14547e947f58d2e1fd270cca651566294447b8a22988301cc03b812512890d4e1a98c410a8e150c6334da395f20e24036446ba74211aa150cda305423d3a708d5530645383e8308fbd0b824192705d0611f7a171482e44df89be382c2e085c32105137e7e98fd70b7e3f4226ec4df09ba01ea702c6bd1c09190610c86409c1742142e290869c131cd48914ceb819633aa703c6c313bd381636080e913bd026635e80989bff0cb45304dfb957e299405f8a869bf31a3489a4df5945602fc51347cb9f423b847e78fa9051a1f2a6e4c5c320e50fde00083f7063a372259bcb3705160a3c7684b379daa0a347c543a3966e0e8c5e04ac78606095c5634cf580020f8c0598b628c9b1684273864c81331b0433a402599ea0094084809887db1a241f64a19887e1b221f6c23307d91ff65238a5b0ffa2862279c4f3260637ce35184b49be3035c0688eac9bd337a47d480d31d2937a606b80d11d55378e0ac95a083fb07f415749cf885a00024c5c98b139e0fbc4b64ca9ab5e29f25edc001006a01546ad804317b52f8e0f5807a97b704f407e91f8978f0abc1d94bbd8afa1f825dbc59713512c4e024804f09590bb617582ed049e263239fca61074e28da260d15d22d903fe34595a881bb1d5439f839b073a0e4c3ae8b13098203fc39f8bbd01ba2f1a589c73f157903fe39f838301fe2edc260cbe309822c4a5dbc3830e7e03fc5db8bbd8706173a5dbcbc72bfa22945ed881f156903fe5d98bed18ca2c8c07f82e32136058c44e93551952139c45292911569099e5db853d14bd03761c18bbd04ce2f6c2d080dc84cf099c8534de194ee13f455940ff97662fb4591823305c603fc89d4ddf97da57345914ddd882a00b26edc4f12b91376633d91549b8f119c2cd49f993f20ea45134dc5884609ca6dec3d5084210226dcc5c3036d36de850859a93ff2054204473f8e7e27fa133c2670b3536be3db915e93b303f49f3473f8eaa0e0c1ce8393114a360c39f889713d6276452f8d2d8c4629724f5c9eb15712f4e15c8ade93ff1acc6d7492b8de624aa01bc0ad006d24762e2891c93f30e8c5e9496993f2428236ac14913fd19966968b288a37050433244f38d46146a202c5ed0809114622884f28c9f1a0c32744c38daa130a3a3c0330e8d0e7e1cf89688bab03442ea415581b605523fcc7350ff125ee043897a92cf19cc4b34db5919a230c46b8705248d357e02380411e0d34de0238d5e920f0edc3a947939552241c62940bd819a02f43c982bc997732ec69b4daf876e52243b1400380064f9a0b4c08502d132be19983311eb5327e06580d71de530867f3903f2096182c6104c819fae3f34610cc8125f2327c6574b9398422e4a6d4c6590cc20ab26d2c0d701963bd26d1c14702763daa6cfd33905e6075c13f42ff9e623cac17f8f229b3705047954d959e024c3c75e4cd5809e51dc20b8cd49b1f03b499748798d2e1c2443c86ba9b0719e433f8a1a985729445068a3d2bce289208ec11d1e753096071921c972730ac6124add87162b725c0cb8101291e6e3cd8b928073111401c4d7f8b3215726bdcca122c535e60af855e8f4f1e9c50d44fb8b0a13ea08ed043023a3fda34ac6950d3228d26aad2f719f51e6e06b879a98131a3c1414b0598122c122b2c06500c21592645c4a319150e6610d9162867b0e6419e8d55204d35de22984490b3535c604580b49ad315f42cd4d639aba068464b4d5f80863df26aec65b0cd612125b1c65b0cd61232190c32516c60c826aac291200533a637986f119d1354611f888e9a9f258c1924d4d8eaa1d642ae4d49864a0c84379826a9223010c4884d4385d60c9a69fcc7b194a1dda69ec153259934e610081109a6f087c10e82191fb109c676182711e11337666e8fd087330e6419e4d2da7a234b2699c14721e134c61118b10850b196c33682849a5f09a413b86749a57196c33682828cbf197c93e4c278cb257ea610c6310c52308209ccc2702711e2600093d919f6369c6d1878919a534a649b84ae8127008c04993c0959f0e245674ba3a0323d82135c27b04d52c6e3598b1b0c622e8a68fc387141d2b761c38adc9a3705048b14d15a2a643ac0474d119a2a344479783031fd53456688830105fe3c82688cfe31e4e0c148194cf5804633d2686c39d07a532f60f8932b19791cce21f87329a1308945884c7998f23422488c047122104e609c8f0f027a3c5258fc631163d33ce679813b028e1ae47af4c7981ae31e2684cc7901b6034c7494025804a549a681d21d0969340693892ff14352eee000827d19b637bc60c8dbc955b2eec55886291559328610f8ca099ff33fc81d8f75066e403267fccff1ece0cc47ac4cff86660cfc8024cfd86660cfc8034cf786660cfc7cc4bbb8c622eea67ac02702f9332e6658fa71f2a09547dc4cf38276051c7b34ceb810a02e2674c113126900a6301802899cb0364021813b294a470a66ec6b91f51328e0218ca299ab07540164cd181b25562652c0431949302606b8c08999b0cc47a24b05960a302262ec0d718b9309e0a08c26960b036c5824ccb9e963c647dc8f950f223e72664d0e72352520a661c07f21ce254c3db82b92799026604c802c997b181437b4cbb865631ea655c2551435047610b830302390fde019860b085a) (ReplayFast.packedGroup 6 0xa8c3b1858f253e1a5e1d087cb160e1a5c3c88881179e150c5e247918d2e220483446579b06443425e458fa742195c0ed858f0f22224412c902c91233ac474683371d411f2e55a8ddf22da1a6c45488810eda49345f44791a776286a32bce110cad196655a8b2315ee2c048b64657a7424e5c2c791b90b1a24b450d888114be188c56d458d8b1a3aa412d8fda8b1f40d480583371ee1163612c82551d390d4e054806d01620d4c2a8c4c907974e1c3b185e926b10d4e054806d278a1cd424d84c90b5e11b412280b112ba2ddc14ec5e90ec502f60b8910b2be202cc11f843b036209f42678e1302462f8a054c06d08a62c2c25b80a9035606b42c6858f020e131c074849b093a125c37380790c3202f41e68964817b163c2c6859d035a25740368735017a277c4b2835d077a4ebc30b8dfb15de1c240ecd0bb0e8902f62c784f709f21bd42c6859d035a257439a80ab112209ac01686610cee0d4c0ec835d22ea483c1d092e71bf502a6054806d161605c4098845312ba02f424e849f01c612644ba858918de138490e841f07960f3414e82c926b232945a08c410c2e41247ea90791d8e087c0a3803515910f2e1228e0f161604c41e982ad039a154456a8b4106ba31041e58af9175915461448e0f04a21fe40c387630dde1c7c2a886570b823c7470d8fcd1f2e0c145c646579fa640b47fc8f3d0a36195a2a8c6591f0e42047a0907b0a02154232ccf3f205e3f547fd81410caf035c1828746817b02a40368b0b02e202f49a08c6d079a01e42d7865715aa1fdc17586b1048a0c8c0e682b48caf114c39a82c9047e19640e68657024a06c413b86750d52081a32cc23f08a61cd4a7f8125036209bc13b81d90cea1bd424d8588817b02a4036817107a602f43778ad48b5f114c4ba89590b0a16ba05ec0a907a601b458581710262114c12887f9098e1e4421b8975096a071432c94cd24920cac4eb80bd0b82386c3e540bd867a3c2c809902d042602f25efd06f0b823f1a4ebd0731f0e0cfc80b479180da05c405483d30ff2126c24b92bd0f221d8c9cb91748ff306c4979827c8f2302a4036849b257a094458581710262114c4ae8735030e09ac3c8833d17bd1e467fa90531eee403c3c88f36815301b458581710262114c4ae87f915aa0bd41d98b4113ae127424c80a9055216241de935929ba301c620cdfb0b4606ee53c81bb1525301e6528c071fae37c482588d30c69301e8248f85066e40524ebc95d07661ac422989d72a0625d425a83bf048a10dc710841c93af0efc1de806d0b3a1fe45a0895d02e20e84585813102c6275c5a5cddf05422d2c583ca870a862f54ae68b0696971e6c7628f0b1fa6330c81649d78e121d24454876d15d61ce2469c02f13ae234a31ac14b0c692d060748d70967304f47a64add95ba15242a18b4a95bb2d042a38b3895ab2c2c6208125098e06c23fcc06d08a61fe424e8589077a25969ac87628ff301b4229873511160b24358823d0cea0abc33b87f912ca161424b88cb877a1d8c4659397219925961de839e8ff31ac4164823d055e114c5858171026212dc09284fb06564f142638f1f083e10dc86089110b3a0ef409c87f8911725741d947f98e723284450876f0b96327c8b147f7980e4d022e6c1491af5142648885cd1dfe415c81a90211d72109c10f81471986481a27dc2c9047a575413e406d92ba01b2242c4db049e075c19144578c2e421a133c6fd0a92222a0aac43b086e0f82036c06d02aa1a2cab980b1089a1cd413382d101fd099ea60868b090a4ea44674155899a01b63ae806d035a06ac133815486a70c8c9ae86f508ae163a046c675011a136a0aac73508a61a8c0aa930309f60d4c1de8e2505da4ebc3fc43538e6a1a8c0aa84fb08a64c0c2c784f90dea137c2ce8e0b07a60d4c1d08323024a46e40378add13bd13ee16d8e0686a70f4c36490dd0cc22f1a133c06d035a1cd470281558d46114c346889080db1d74133806d09be382c0aa83cd077a389417687f70cee4ebc6349303094a06c4220811507c637ec1a98739113a20cc6d1850886a72b541c48a5485db27e46fd415584ce01b426f8e1d010e161c0b884fb0b3a382c0ba873505da0a2416883d30742451c63989890cee4b9c1a9936721063e0c81682a10712010c4b281549c4307fc1574c738742137c351858702e213ec2ce81630e6a08bc1538245095e256420b871d0dee0b7c6fd8e210e1231cc52f42ed8d462ddc361867505da136c1914e1d80da382c1338a0e9a3f0e2c68f4c69a75e36a498180c1044a31a25bbc3b307a501b6133817116ee01b25d6cec720f230647fd4b7789a613644a28b7582ae437c1ac8124960322bc3b788a90eda1ce48598b0080db099c03684d9128a134c351845302e21cd4091893900f61b0404c8e1d039e25d44ac95d11c6101b62299393074212dc13381630e6a2dd41d98099054609144ba859d092e53740364b7586a646e483042678d1a0b5c13387f78d461b22133c4d3080238ea036cb750fee099c52f806d0e0a222a5bacb7525a245b45d64b75915222bc3b6876f23162ddc8598b749c7705c42298e09047e25d44ac8e3189f616ba507ce2b147a0e2c5074e2b870e0e245064e25a0de41ac2e28fc695bb19dc9638add149d07f622984af0826105c03d8959048a07f2710c6a3095e100c43286c903ee)) (q (ReplayFast.packedGroup 6 0x8fc246802d0b7636841ed94ce801312dc14c806d1616002415b82c918da4d0420f8437053a1d8c1e683bf2aa602ec96081fd0362040c09280870e621c4c60182bd13d604720fec3bf079a554c96082711c1e061c137826904ee42ac6408f1f28e207f46af8f0d210e032c2e642718db61b8c398400985322c2c03685bb00120a8c0c393c5098e4b3420f84371a6e300c8188fd7210e3d0483d8f8701ae140410e80f5134900263b18e0f16160abc0d8865f184e37a4081812505ea33e49d08c03001209c2157c71f030e4f146019031210e412c7a0907b0602140433842a78b76137a151c1b102061fe214ec06d0b750a6603685bb0eba300c22b41fd83fa19741c38bdc84e3412c843907b006a18d2132c14922c507f65e583870cb9041e26784c90bd102ee5ef9072815307fc55e406d80da1d8c05481ab28c6114c9ac81570dde041a054c0a901760ef471284df0b0a05d40b88e0b00da0ef41e6895d0e6a1d8c37787290e5a1bdc17981d703aa073c6d48988839f0d244fc80f1870e299205dc0f100da257405480bb039e0b3435883bf1c4a4cec705876303fa46e41908187091e4ea49cb8abd1406512a0fec4df0b3a382c0ff8d8303fa021c39886fb1b1507fe1d28a6083fb38ac0fe838b0ee22daa0fec77115ad073e1df8e25267607f470540f187a60e8405480bb2676137c2ce8e0b12ba01b40788657017b02f451140f182c6377c5fb8858817702a407883bf09be16142c381750b3a382c4ae806d0e6a02ec164869113120a6412294d7039e256420782cf214a46e43848d97156a2bac886916c817702a407883bf1c4a382c4ae80bb03fb27e456080bd8712299205dc06d12ba02a407883bf1c4a0474a6880bb09be161c39a825103fa02f435484af082e256411f8675074609dc25c8beb04e102f6169895d077e389408e8175017a4e8410381fe817b389408e871f0362320c132846b00ee10045a880bc84cb432471281ff874612e467f41fd9c4a047433d82b709be167443c84b913a5073e35894d7082e256412281ff056904e614e8abc823b1cfc55e40f187a60e8405484df0b0a05d40b1859d12ba01b409c8187274202ec08e81cf03fa03c43488989054e2d2c44484bc81e301b405484df02724e8405d811d039e048c04383d3030e03c435882890b0a1cd4128827d03d607a418a807b12b21bdc20f840f0e26232c6528c7b18f20a8415192ea83fb048c1e9818701e21ac463c83a109be16140ba81630b3a257415092eb04ca1a444c4822f054e07f43e542658246021c1e986b10512061c39a825104fa07ac16081e9062a01ec3ee89590dee107c20787131196234c69f41cf823a02ec09c93a1030e02a426f859d1c1625740e782650a7e46e2132c6b10512137c128827d09f60cac252939718f6329463c82af18f6329463c8ec5005e09947cf8fb1066e3d32157c43319ba40ac0a482a391a64832132d02b19e61ae4906822d884e41f20e7c3d3023a0e8405484df0b0a161c0ba81630b3a25740368735039e1a444c4822f054e09143e594d7082e25620e7c6b10b3a08f433a867704c904e61e983a10152137c2c2858702ea058c2ce8e0b12ba01b40d88139260625143488071064246e45bb898929ae08bc1228959082e216444487ca827306c41e980a909be161c4ae8735027232146a441398152137c0d883d30b0e257439a8139190a09aa09cc1b1015e094405484df01761c7c1e9858712ba01b439a94cd023a08f433a91470cee058409c81fd0e26129491c413987a6451c14483a102c6137c2ce81cf0552099439c889f10a605841168c7b19ba01ec815841f0d6e1ae409c8d1119961aec06b8b890e8e3f8a132d10d10b230c45d9826517d9073e09c828909be167470584af055e100c0fb81cf19ba40ac11ac21d0b15073e55a886517660e1c5f6411d91160f4a05ed08320ee04742808f3a817701b43b140a980da02a405d90b1035606b427c80b1017a055c0928359099201ea05ec965216102ee054806d017612740718550817702ec1e680a900da08d40e781b1017603bc054806d09920a8c05e82eb02460c8c113807a817b0efc22684c90056126c2ce81b1022a0adc0b88163096e25741fe81252be2123461f8661056a07fc70c80bd156a19648b688a921461db41b6909b18390a8e05d806d12ba02a40e78175092e16bc23a8763089a126c39a8675045e13242ce81b1022a0adc0b184b7272e0d4c12782cf0246386405e8ab50d360a8a1a9c3bf0b3a0adc22d887f1b2a0af45f58a3a857b1cfc33d887885472204530429d9bfe2aea0e7c0bb02ea02a44ae806d0e6a4f140c385af0056353c0e7823592ca4e1a0e7c18701664f1415b8163096e167424d846d048a073c1df823506920a741528e1922fe544214ec0bd0e7d08d661e8c2a817b360c43c40bb815201b426484cf079602a426784c906a606c405e817102c6113425b895d00da167424d8497054612342d786610cee0a749d08911022a1e6c1e983a10ec62f1c0e681d516ba4e5c1918125026e0ecc70c828910b222a4851876d06da21e410e85090d2e10cc3b587770f161f7415e8931046a02ea284c859115e1dbc284858d0f4d0db632c836d21362dc2151c4970936167405484cf09920d4c05e844d00da1cd423a8675036205c45ba822f07c606c40b1895d07a6) (ReplayFast.packedGroup 6 0x524717400ba7fa1c7c0008e2f1c5233840058d269183434469a455591161c7c000803521de435c4218dad10f215523fbc7f725be08546df413f98ae04fa3fcc7f915a236b2459c0470082342a445d4412891220638f80011ce639a469a800b19dd21e600083e326d5216673d8e690b8636ca3fecd811b26306466942cb8cc6196c16547f9829605246c647f7a5be37aa09fcdad027e34ea3eec045008635023e5d38b2821083e10a820f1b7509ae032805f09c10236135808c8f4f2aa40d78c428f37157400447938c2626aa3c8caa9035e314ca7092c68db7198c32d86da8f1f1e3c6c6813d1a751e3e09d81471a891d1e300860504121d1c6a5478b808a010463f8ee90b8a3baa3c0cabb0a8e2a423a3cb5314c1093e26d8d43049d1b6e29586da8e7f1cd48694731894a14ea377c1f104f91b7e3818709157d1b6e50c88b28db32aecabe8aae84873eb419b8f9a8047008c00d802104862632365cc4d1499198633090228d2f1d441e9458b884210ac72f4089aa42162a036c08900da2ce47d8468f892e194a33fc9dd11c119c6300873508a64b72330c6b920b91966164943a8a1329dc53a832d14a50a2e145850888ef11dc1d48477074a2cba32bcbd3166118d66aa8d868c5b087c10c8fde817302e47c345cd99fa32bc7b545af8b5e051c6cd45af9f66050c78e45518a7216bc37a8954851f17147db428b85160a3a146d009203e0a3477e44c99f761544264451b8d663f2c7d28d891b0e02621abc51b06ad044e17881128b5f1b6436f85388b3f000469a8d7d281639ca001c0430f6a1ee43d180030eed0db67a88fb5066e3e8a1abc35706da04fc787458f886210cc21690748b0f011c02085871e0a3b944f28f028113052404445598ab6156403d458d999a3d1a14bc297172a2b02147c28f1dcd162e9d4853a8b0f011c0208ef68b0b10bc2a945518b8216fc7dc450da0c614547b945099ffe3bba27dd3f91575134e286955a899f07843428262857f26544c882be8993417c2e28fbe897b13ac2cf8cb08953151c59944a18dfa365a24fc50f0a323dc2247c049009e37ca23bc62d17da2ecc1f88b6687731c3c1dc44758d564e5a130c67f057208c4130446d8d52104c9cb446ba0b2415c2898f6e88af48aca9844178d52547a207c2e50d960d121e5c70f18950e8e5a2903885830b0480f436d8a360d5c78d4353806249a447842a7805e086c12c82a6860329641c38a44822300041f18c9680eb01e403a8110853b0a7418043158d8e31ba180cbf10a92302a175c2eb0a92150c5c842eb96fa151c5c242d39bea28e2166c23d277d0a9e06d82a709723e92161c6dd0dca1cc2160cbe71fd226b475a42bd81a6086c15442af810a0b0a154c2590f0217ca088c93302210a9e06d821b11250a5e7f9904f1d76306483341d383a60a5c12742a385a25342150c259288d09be33086690d9107b6641826f004607b214ec5470a862ff214cc4a901c21b0c64542778e6a114c6a88df883fb039c69789de820f055499f408b801a0ed49db8d130f1e33ba004c009011630142dd8e7a811726a4004c08b12ba00240834171848236aa08ec3ab059248fc1e981d104f9022e004811d01165584083ca7d15562a2c4728a96811705c408e8009020e0bd46028fd7210e0a6438f835d11aa412c0be8da1011607f461a410782e2301408e8009020e41920b8c11d001205c44f4835d08a64d642c44171801209dc08e800913d20a741ae817112f60e7a14ec009023a114c2c48975020e0a742508ca920a90a7605995f128ce06c208ec11d0b750a66554915118a6230430f8c36823b04744ae800904ea2aac5e68aa684ef09d43fe411d92ba0472138c6c307a509a67db9051123a413a11fc23f07162b6211fcb6d07122b2a08ec0090eba1e4a083ca5b070e291a05dc75d13d1022609f808881632304624408982963d1a036c14702763da2004c06d00124e840d5406d80da0a7404483bf079a09a405d4089801206b414e84df01d206ac05880890932127c08e83d3020e03140ab9303047a0ab4112893309a61d8c3778729246208140138124823b0a741de8009035a02c403684df011203a460180c505523e1c82580b9866e405a058c009053a01b46018f8f1fae421c78680851b4a02e2008c03522c50026036800900220a748a38e0f08b602c40c3811d017608fc1e6826998063e1c199904a847f041c26f411d84d20ef41df82a104ee096457e823f1fad02c626f81b1016211dc08e80bb09be132408383cd02c201ec6488227195e308208ec4df0362383c1df83bd099a0abc3b14107899a0f4c083876280230024036829d1c1e137c5a081b1020609a408e8173180609c40718495018a0eac905801127361bd4360802d02aa1382138cfd7210e052406884df1e1a09c403f825912a609dc14486c70fed047614e800909be2d040d8810300da368408e4277a06240b42e08fa8823b0a7400484df168206c4081806d023909c657e8fd7210e3c34068814900fe50240da42699d923b142e08e94823b300c0be8fd7210e3b24786807d01a202e60a480b8806f04ec0da400980da0a9c0368009016606c408e829d077e040c059845b04a2300c01b8125026e3f5c11f8ec8806f1a3c925803702f908fe87492b883fb03440658e8a823b02cc0d881030d1e453c885865f0486))) (q (q (ReplayFast.packedGroup 6 0x96487a89cf0632010c02080b727c909663ae81f104ca11e406e8555042e002c65d86050cda196c14181f328a2165c3fe82530bc212dc2a083d30eaa0e8414d82590a561fc42e38b9910ae2e5c9008b828fe30a6c2d08a448a57000401a8b7f15ce2e6a132c1f101ba00041f186f304ca14ac6b183248a5709940f881110a5602cc498452b81ba00041f186f31ac60ca2132c1f10222181413280b303e5099610b80dd03e214aca2882648a5700041f18d6284cb085c0058cbb0cb6198c36485e301ba07c438f86010b2e0f4c3aa83a1053609641328b9717562e0c40f8b9e84cb00041f19423125a00d48fb8d3304c9096630089410ade251a110c66d0cb609fc00083e31c6a37f46e791e7195507d60008035118107c606e852b00161cbc3af86f303e207d411083230eba10fc336865b0c0a4cbc263807123e908860008035197643d402a8db31ab610b491241f581ba002c39786f3064a1d7421f932f098e01c48ef81f504b238d20f8c0dd0a56002c397871f000200d41f1892d284607c411082f50fe22e3ca08892f035a0ed448e492f800200d4981891da82623066d98d331c291fc649682511b6637f470a9407043a0b140a392aa844307c4005800107c6508c496852b0e5e00d465d90f51b6648946ad41f180160374295872f0de6181419287f103e607c411082511a5600041f186f3064a32eca11892d006a06ac5f9878f0fba37f4a038fa48fe30374005865b0a561fc2440c001006a003412989a51f4a3482295c75f0a56002c3ae859b265e220485090c291672eec3e586b9125d14ae00580dd0e5e1d7c336865b0c0a14ac0c581a10b360a0c45981ef21422ea2459c6f30dba1bc43728ba527a200041f19423125a00d419187f70ffa43d43c793e522c5119e000803508cd14ae06e86f300161cbc192875f0dca1bc430286030dba166c45981f303e2007c69580ab17522564674852b174922ce00580dd0ebe166c32d866d04fe22cc4b4859b01ba22b45de81a6916743b43d488ac84b300046e78c1919dd095612a825919ad22b630286030b3625640d347f1836219b413f87a9a60619923c3c1410276345a18cc00d0f1e03a206ec3190c02180c00580dd1ce2000401a8db31cc2003402384210e5e361470a447788ee392a18cc1a3063103762ab80dc86330f1c0d285550c02180c00583190bc2037473889cf087e085c00083e30c0a493c1ce8cbb03e63404129855f02a64f9407445a98dca1bc437586050dba496465e446784a6458a18cc3c700020f8c335865b08ce069449686010c06002c10b85e301ba39c4302924f073a32ec0f98d010632011c919918d12dd0c66129801180020f8ca11801084cb383435c8dea84a705040a38d22842f1cbc005c00b058503a60088000803300041f1866b0cb61224a2a80e900320d9c12d821727d62b4a107c8b30f0a122a00cd3fd003243d46a985c51ab1029e006940d115a5152005c00b02ae247410780a71691067e2c5813f00aa39cc6e78d5b1cc2094c3d48786814f002ca0a800107c6067c18c83cd014e049e6c0927126c6286a053c6010c0a083c005819f014e4e8c090812728265054a128001006a0f8c006939104ca39ca053c75f0016029c5ce90f50eaa4f7c00443198cda067ca0a865b181d083e00580a7034250540d183cd177608743fe938b190e04fc2aa8001006a16a20c4ccd7197e3362053c00b282a055c3af800107c618043028603041e0624081952f05ea4e8c18c8d5d27ba061c4c5802d00fa39a46e78cef1c6a379c23080a68633002c0c5820f80161fc410793dd035a0c6487a813f000236cc7348d7d19de11849f9420f8fe2002ca0a8001041e24cc0d19267050a1ff460c80e8841f002ca0a87f10ebe068c3fe800d050a19b4379837f27fa0d749c5875d079a08fc4e888cb041d1ff614287fd00011fc646087f11b6523069fe800b282a1d7c0008035001a1fc49ee8e731b9e052410c860b139a435a3f8c1a1001503a66e685c51b95002e074800b1b6503a61e6800b01d2063c00083e30cda196c0c88283126234023e5c00119c21fc46e1400b879a222c00580e9001a000401a87cb06c24e2c84485a9a7be1f742d4448f8cd61814301859b1ad2123c4ac48818c0a180c2cd826b12b116a618f858b22c503a607483c5035503a6005888b078a069c1e6847901d219b4379837f06ba4ef41af938b06c2000401a865b04fe005498180b5083e504c0109425242e015450791631b25167e37286f10de61b742cd85b7174915560068d8701a6334a005c75f00020f8c9fe800b1aba4f742aa88810002262c38f85a901e62304739455580161c7c2cf400b8ebe1554005940f12cb35a40c7811080170d7400083e30cd6196c0c8818f0912002c9a3898b136a08fa4afc00107c619ac32d8dc68aab0f342aa49538a6604ca4a2c0012866511c6ba4933a8b2334a2aad3fd1116000401a86630cda1bcc9b0892d06ba4e2c1e283bd0eaa4ef4a08837f055a155493383fb08ee47dca06945522c634541b3891b12bd15563af89d10aa924c63029308925b00346d380db1b0d24761ae952e91e300044b5898507de269a2c5c58b0001179600080350ee6435c8d18da71ac2179466948d380020f8c6c9935319c24fcc6b6420f800200d40df90d70f6e083c8d18cdb1bee22d46b348cb9b26) (ReplayFast.packedGroup 6 0x1eb46b942578016167c3b141b98b16119a0c4c00b0dca198c32d86c912be1d8c3a895bc81c3503468c401f8bce178c0e1859927fa16f400580010c02007c07081a3031626c40c483cd0372369c66987fd1ac211848fd8081172609448d241b98ff216f4379800d037e1edc1df91a30f92234c0dc91fb0646283a0dcc251268e251417a8ccf19c60d9c1c640c38ffa00041f193531196030c4b785d4831303840d189b10316007c2cc85bd031206e46698d931ac247dc6c382bd1b1906e63fc866d0cb60a0c49693fd037e1edc8d185af03722e3c63d85e5008a33646e985f31ac906e63fc865b0cc61b243368283125a4ff4005860521ea07cc65d82570bca0c5c459838711e9062632d86630d9219b414185bd00020f8ca0a8bbb1a02085c10e8759077a12cc9c590f5055a0bd414b81b90f6e468c3e082a1031112ce32d86630d9224b40058601155a095e9fe800b027e179445d89e081c3007c3798257136203841e68325175e4d1c3b08a0f042d038633686f30cb6181414180e10cb6198c364866d05061bcc49882170652283a12bc3c71116007c9fe85bd00020f8c302892d07360e740f983c50ec21fdc6808371025a06fc002921b26fe1edc8d180a30142095c9b2412d8016180487f812c803f002c3798605034a068400f919b06521d8406ec3cd0c6d007e2cc85d30b7a1d8400f93031651007e49681a1111606949fe8001006a0944a1f805b01ba50ec144801f21ae31740228dd288ef1e7c6cc40dd925a222c9fe8001006a0374a0990d6876b24c4192400f8002364c7178d271ada341c280800e86e3000401a800d21ad0afe00083e31b2638a467093531a0e209c71c42178222002c00083e30c024d4c0618b93184504b6005860118c5037631a801f91164ff48fb8879057e361a008c00b000229d454283ef1561002e00083e30cb6002c008806500be085c00f85f1025a037400f8011009a085c397865d139e002c2f8804b00ca0604627850b1afa2f6c70a412d842e14ac008401f842e0044027804d00161bcc30081970e5e0674192801f28a2250c096894885872fec478401180160f4410b83b500160b0c076843f0bde196c00083e30022064c06ec75d06e1004610b83b500220374161800b0cda1bcc30283250eba363c88581f304410ed600583d101ba002c0cb80110c0a1bcc192819b268e07cc4d88bbb141e1f2a161c00b07a20b0c008865b1362002c331866d01ba1b241e0875504420ed40c9828321ba0ab464394070e8d0ed632d86630d921bcc302832503e60b34a038476864f014471c42c3802226c4005821707a2002c0cd81970cda1bcc32d860505061cbc070c32503e6283c070421781ba0b0a070c6f3064a4d1c088800107c637bc6938dc319c24d4c5638e0281bb0f3c00540b780021bcc302919b032623146e78c011a6901460008cf118323742008c3c90017000401a86f30c0a002c06e80b7042e0044032804b007e0134027806100aa1e3c32e89cf01c20c8c8cd91fb04a20c9c20285ed08b6224c0288ce6864f02dc10b86f301ba038419191fb04a218148cd8011009a197402789cf007e012c024831986321e22070c0dd016e085c0088b9d0115030e000860b1b85022e026804b0de62ebc19394510966250a008c00b042e02dc06e8001006a0f8c37986050186056400880e10646466c11391fb12460944a1181ad076a36cc70a8d13011631440a3821f1911038606e865b0022002c061875f016e00041f1866d0de650c4070843f01de10143638371030e0dfc435865881c302dc00880c32862085c00083e3284600d487a80551b66356c65092248023002c06181590ebe085c05b80dd0a82000401a83e30dca1bc433686f30c021b740c5837f0342004419188d5044e47ec49e89230f0a0384a1181110ab226842cd93a1041e2e9402a878f0b3a1d743aa83bf05920a6c6a58aef165a450c457876f0b9219968b1865d843e084c6ea40118186002c87a80b7042e2c843ee9431284a1e3c06e81a10ffa4d1c33686f303160dfc008840508b6283c2eac00119c235b421685d4802302dc10b8b210fba50c4a12878f00aa037400887fc8b5f00047148ce1116a35b2061c217016e2ebc379832701ba16bc061866d0016101443589b10cb3283c71a40c3842e02dc5d7800b01ba16bc202847901de10fca2886f3064e26c40d38755077e030c2ad8c91059e0d248448d4a8187037405b821700161d7c2d7840508f22ebc3fe86f3064e51443aa859701de18043018e71175219742dd820f1ba2086406145af842e02dc5d780dd28a200041f1866d0cb6180430294230cb235740d5897703622fcc12890db1b9e16bc6f380550d41196600083e30cd6196c32c8489042e02dc5d780dd0ebe002c331866d0eba1d542cb886b04ca08346b7866b17522b144e54659801602dc06e875f115a199432c93028a5701243324265815a09660c78ce883e317846db40b781ba1bcc0f880b7042e0964192832300020f8c3028cf5168e04840f780631269096605b81f10c0a096467a81f284b3037405b82208187003438f8001006a2edc2ac85bb1c2e273c69940b783e2037433686f30cb6181413284790506085c05b83250646062c0f7837f00c6048449e893507a61d5406183b2816f037410b866d0cb607c41328479050618140f98cbb0ffa)) (q (ReplayFast.packedGroup 6 0x2e9400f81110b35037600080351c2e18e473b40c380021704940409b8342014604d83d100a1026e04d866d0de6196c061828303662eec19487cb1362283a061c19b00a1026e0ce80518186037400f800501361b9433186f30c0a180c0d3895901c22ebc19294510ffa094c93787fd050a002c00083e30ec60a8c16886c725c6080ca11941306e20afc3f8805081bb0f1c04d40c38136069406e86c7003e001404d8605233606940c780c301ba0384a2886f30dba1bc43728ba50652002c335859b0f860994a07820d09e503861e6809a81bb18148cd86f30652002c06e40c3803e1bcc36e86f1000a1b940c78ba5034a19b404d8605233621ac2cd40ada4de1d8a04dc001006a19b432d809b01860a0c2aa81b3001e2eec3e58255143610b40ad80ad0c161acc66b8d1d058a05043ed856b27c5030e04d8005003e1b94378866d0de61b7406181b3031e442c5d2859a81871b7406186f30136001400f86e50cc61bc432d818f174a0384a2886f3064a002c18b40c38de61b7437880050dca063c5d2801f0cc6196c06180e187fe1b22061c0050dca007c0058663077a1d4c3b1409b8cd6001437895c9003e026c07f859a8137002c3728663120e1d8a002c00507a200140618497139e083c00f800b0372038441581a103161fe4363812723f60944164825725c6026c22d865d00aa224c0748cd2824f001400f80c3037203840d081a30ffa0034005882b0ff2125c4e7820f000200d4590866481c306e400280c30016493c5d783c70d8e18da04dc66b0cda026a061c00507a2049c4d88005003e00041f181b9014e06840c58d63018650c48fd812311aa0b542cd893d001600041f185b3094a157422040c380020f8c00f8005024e26c40dc80a71ac6062c0d0800b077e00646db855c80330a143fe86f30646006431680c2803308fc499801907f5029e0c88baf249e51441df800b00020f8ca11818f014e4f44107831705a24b8c101916900aa119c31740a7975e514400083e3042e038493383fb06ce029c9388b6e842f002c3798baf064a51443e141b9879a0012093c3c700090386a2a8d60800f03bc21f8960800b00140cb8006815b002c3008a1b0fd22c7c58e4007800a007c005800107c6198c335865b0316001c415855d266e358c50c859b2b8a1d8a003c00503421554003866d0cb60a0c0c5801f0016181407084970b16049c3fc80ad0d6606e40f98121093a24f20dcc66d0cb60a0c000803507c62eec3fb87cb04aa286c7d280472319049e00f8005000e06840c580e10aaa50540078bbb043a125c63e858b024e03a2070c00b0cc6196c36480ad0cb6198c364866d0506002ca0a81571776085c10e82550ec61d440dc80e1027e040450341b980161804482826d1201049e643813e81c34ff42aa8001006a1dcc2f291a324ce24cc9c489448137005c24e809a801f19b432d827f00020f8c093400783460016002800b0cc6196c007800701c2286414340e18cda196c0cd828300161bcc0d98329079e18da007c005003e002c003800f0db603840d98d2b015609620d9c6f30c0a0ed40f940e1800a007c005800f0db6001c4d8800107c6038418888ac81c34f449f28055139e063c070878f0fee119c6c98d191ac20d4c6c640e18cda196c13f86f306524f449f28055139e4e2ca088a0f1b261e1c074400f800a001c00f800b015a0384005801f000a1d8c00380ad02be1ccc007819192ca069a007c005003e003c336865b000e09fc002800b003e45a413287a881c324c469580ab031e45a4674400f887e4cfa003c01f000a06940c8800b0dca198c37886f30dd6196c36e80070d921b6c24e893e800f0edc0058763000e52246bf40078016198c2ae93790b3500162ce801f000a26c4003819b0cda196c14181b300161bcc3008605079e0c940f994510f862eec3e5800f096e172c42b88550eda4244af08757053645b45678a5e801f002c331865b0d920c5a003c005003e002c00083e3000e02b4007818f0622123a007c65b0cc6002c00f8005000e02b436484970b1600041f186f3064a32ec30281a708f2003c98181f30b0e51440708dad1a3215dc6c040e1801a119a007c59d003e002c0028007015a069c32d86630d9211e42cd875707a60e843c884970b161acc37983251976222c128910501560cac49a848b01e6127484585b3001e000401a83e327c6486c44040ad8d2e1d8a003c88b000a007c005800107c6198c33686f30cb6001c0c78d6912ca0a0c2aa845b092e12744988c7d06522eec3e583bd06220ac410183f7062e246c1c58a1a800f222c002801f034e0ef4003849708f2162c63e825701c224c49de825105ea50fca0880ad1b26346423b8d6081c31acc336865b04fe4c0c8c78203015a361c6b08d99055e33ea056c88b000200d40069162800f007c00281a7077a002c331866d0de6196c3648763000e0ca4498910b0156166c674937926ed001e00f800b0cb6198c3648763125a4ff400289b1034e0ef44458001006a19b49de827f03720994056934d126a504415680f32876001ca09823f01c21de48b1887883731b94ade859a801f36b431a8adc800f364ca13800e800b007c00083e30c0a06940c8819d0aaa062424b839d073607cc6808005218a002c3008aad0db100161e28cbb1116166c2b481b9036a011c00280070f6a) (q (ReplayFast.packedGroup 6 0x22e38d951308321b4a03ec38f05d2177c1928229077a00f49cd81ee80b712041db899280ab0bb436f911480a329441a78abe807f0e94531401f81de0c5200cc3910239005e346892a80230e440b8400fa2ba211c43a400d8126483a005c737154500163748cd4800710946384001801600040328061001a159c0288001801a003c00289a90002000c0ae800b0cc6196c2b383d114310006002800300020f8c335865b0022064c2468cef1b1e007c2308e688023002c00287ef0006057400083e30cc619ac69a8b0f24fe159c2ae812d134210fc2858e611aba39a400f88bb097212ec02d8c9b1576050c4908cb50b720a6a007c003000a00041f1800f16c6064c01f400f800a39cc0068003001e06540bf81931afa004435983d1000a33bc71a8dfd02b60152008c12d221e0042007c00d0016180400289a90f4e0004739842b006a17dc69a800f0a02051400c801719de118473486c71bfa056c069807d27e2265c62f8c49259e1de438580f90dad01f61e78002802f00147398d35028a0004280800f0856000c01a81810332039400b8d7d044203dc0d9811b01561e64a1f8de71982027c1e780c5122a0f04a7b405581a60aa201fc00500020f8c1c0800e802f000c0028199016e38d2006c1c3000700146d9800d0006002c02880170a16159200bc04f139e012c02a804d007e001400080351ab6379c730813b04260f54309801593fe1daa006c0051b66003400a8003001600041f186010aba2c3c93f850b0f4e005c03d89a1087e39847348859008e0f548b48d5b0276016c6ae807c80b7011c0008005085a00d4300860508c223bc67788150ed6081402d407d800200142168db3001a198c32d8605003e1b2404581ef29b201f412882cb19de5054971865d1125022e000842d000a00d41f191e71b9e0fcc10c922280fb00142d494d90361005e00286010c0a057c0a98e151ab60cdc1028de6802b00041f18005002a116c001800b0c021e9c9ee86051b6639cc00681490b8239ec24b8e61008e01f42808d3519ea2d1c49a801701e604840f9819e80fb0014000812d063a1b1c10e8dfc802b00540028003001618043d38db31ce61704000807d221e0fbc93189a9193901f600080050006002c30087a727ba36cc73985c11cf6125c73083d5008e0524006842d006a04b43638dfd043a0174406880507ea01f428592cf0c4a102203ec0050006002c30087a71b6639cc2e09419220e26a40584015800a000c00586010f4e4f746d98e730b8239ec24b8e61008e05240068001085a00d437286f1003e00645c9829d0d8e1404887853b1bfa34d4320821d21ea373c17a941503e9000e00a800300a2198c027866b0092175c25a4051959a013c026804b000a18046f38e6117b21e4a00ad19f000700542f68002803f002c3008b9318461fa46144003800a00542de86010c0636cc734800d0bb2505c738820d0a16356c09d81b702760004214800d001618043dd8003103618ac26240158ec2005200cc00b0c022fe200ac00f000a16f400080350dca1bc46d98e73001a10ac0a480150bba006418f8499086e14e426b8d13029a01ec020820b21ad00660028e7b001639cc37286f10a6a39842878bb0802b001400586010eb20a6c6d98e7302920004215800f0b7a0f8c6ae85f5117616746438d5b002a010c20183710c56084c4328cb8802b001400586e50de214ec5ec941a801f00140008e731a6a1404096400580160014032800f050e0014566800f0016013c02680630cda1bcc32d86010c0a007c0cb819b033a06141bf83d1050607bc1948bbb0f96095411f890315f24bb2007c005003e002c03080650ace001400f800b139e012c02a804d007e000401a8acd027e003c1e6865d0c2e458c6d6400f80320014025813f139e0154026803f00c6000401a866d0cb61814a08800f03420a0c0f791630ff9003e002801f00320144007866d0de600543a8875706f2007400d806504d650a42cb95e4802b007c00c800500a2003c025813f00161d8c00a90e11ad10056002804d2822013c4e7804b00aa018402f803f00c60194000803507c619ac33681a708f2458c00a82510a3500660028063034a16a41e3804d284a012c09f89cf00aa00fc000803507c619b432d828122c63402007c005003e018c00083e30cc619b4379865b0c0a01f400786c9011606840c58d6306fe0b5c1e683bf03de0062045c65b0cc6001400786c900fa0f34045400f80fa001400f80510016013c4e7805f009a00fc024804b00c619b43798763001e1d44494837901360f3416e865d014e09440d083188137012c09f89cf00aa013401f8001006a50448b191f680fb001400f8051078e0622028c00b009e012c37286f10c0232cc2b28bfb1366269c31289aa803f0014027804b00161b9437885990ba632cc65b82c2801f002c30089e30fd227c2002c0050dca003c00f800b0cc601f402881a101c101f636380ac801f01440cb809b00a2001400f800b000200d437286f10cda1bcc32d86050c061b742aa81a303160a0c5d280e11056003ca0a81ef03e643743fc820b05ea04842cd802d127a116c03e8499139e14d42458773274203743bb91a30f72028c31781bf0b8233b2007c66d0cb60a0c005800f17760c9c3e582551436030c55481af15e5038637986dd0de2001437280510316) (ReplayFast.packedGroup 6 0x18e00d893680c3006c447402d803600b202fc01b00f5014e00d85e8809f006c48b404d809a33dc121404d8b1a3d22025c2a105524112024c04920e2171483640498b82025a00ed06b1b923f1a00dc01d0636135446f8063003a0c6c265804b0e0e006c43a88a90eda462c45f401b8036018c02485a511910126466859d003a018c18d804f0092135448f84531716533c46f88bd218219c445b88d7074e014a00ec0bb00c6012c2d1831b003a0d4c25b88d722da22bc3b790b31185007600d89e900c60c6c25b801d0b3a01344c28267136501360318707003a167400d89e9062e0c6c25b804d04d6171c0ec88550d3e42443a483a1063e249c1338918809b018c3a1831b099a1d8a00ec9e900c6012c2d1801c8097006c464401d80c61d0c00d89e9062e018418d87f3096e013c026901520fe1d8c1938613131e099c4fa401b86360a04027804b003614dc0308065063202ec027804b003614dc2a08063063612dc02f804d00920194090801d09c2112489684b50d26235c38281d8803b018c090804f0096006c29b8541063612dc026912d21c2171c854801c82431684466401d80c60c6c25b916d0f1a25ca00dc31b0b5a0dc424d849306ce0c5400d95fd003a05f4090804d225a058c2ce80630e8612dc027804b0ec61c5443b88a9115e449c3b6876f070214ec2718575063a261a1c0c59d0a82171c63b89d486e30c6c2668366862b16b42ce80630e8601341b39355062a36d21b3c59d00c6013445f912d0982235a140c5ed0bba0a021a9c6a9009e013494f4327809e0134329406380c63f0c3ab875511ae237c31488e6863b1db4900908f11f50c6e18d831d0eaa239a18ec31d00c7018402f806300ca23aa18ec31d1626237c2ce853e86370c6c589831d0e3e1d8c3a7859d009e01242db85b9095e11241938c7711421dbc1a9896d1376441c4d143539f860d4c314897286a712e431491d313550c9e4bc89c5220e26ba18fc04d0092581218ec31b0eae013c02486211aee2b8a18dcb1306360c743af859d063e16ac314916d115227249008998863f2c4c18d831d0b3a45b418f85ad135e43848ae896a863f2c4c18d831d0d360c7c24185ab0ec2271218fc8df21c222fa18ec75f0eb20c6c50487610c52280218dc75f16260c6c027804d0d52187218dc59d13ea16c42d589fd13821bf4923898e86331f842b34317862e26642a38984862f443c2a189b2862b44b42dd431388a616240c28b3e85bb1c3434e42d5835a305c0d842cb953a2a7c3188a98849f238c127423f8a9a1cf2088c08712c60442011c68d0e6a008c11f427f801e17d213ac14701ae1162086c10d0a6249ea05dc9e90eaa02ec13a8aab179a1d7455340bb84fe2aac05d82cb154d00e6343803885971d0c555870911a22f3463b83a9112e28c4848917310ea16740458c04824f030c0bf928e820304040938130858b046498b886e85870c6c9cf42bf8f2a4bc215ec7b722a50ac60a49186855f09f461382cc824f14c429281268553171482442a18b861704820429d872e0a748a783bf27350a761cb80b304824c2a14dc2f102de484a14cc1f914710a5e86681cd21ee4e5a143cab7017e2a02086c10d235d0a1621f9324850702ac2fa425d8d1244ec3e9825c8503012c8f0427f8eaa27a213bc715034909b63598b1684b30ea438495b684af28d43148a3882731d6c2f1800e81571d8400740938d0e1a04608400f8eb2003a02aca83017e2982007c00f0b2a015454e408b87260eac8b7923f273605bc0b98ddd1219015602a800f0b2a1d7c63b889d112e21448488a7b153e4ecc07c862915360e4c056929b247e45bc52282f102e60d3ca8d808b151101f607c8a7a80ab003c2ca8aa0801f16642e985e700fa003c12b80ab0ebe04e4472918b112e424402a86df0376445401f80930e364dcc922951304b1024e8c588972122024a055c75f14aa0cb4542400f80fa179c2e985950b321d7c1c9800f11ca02ac5398a7514d231dc44b909127660e849cd862914e24dcc12c9244815723941c988392316058c44b916f21221b7c0558265a26e28da055d34f222a0e841be837b049a0bc401680ab082a2432007ca6715062a1400791850c522294540407d80fa1d7c6fd425989ea24da03ec5990ebe01f453b409f914a30b203ed18b113a21445438abd157e18a455c88a5157e027c54a81152a3601f4028425794e62f341d28a5284ab1c544a5813e84a711ac24f850c8003000439f40238002008a0fec00103f908fe00082768443000414c40998002026210bc0011c11083e0008df8841b00049ca408d80020232012c001004908160008b80840700044ef41f58002271a0dfc00108dd06e600087008367000447e41af800237920d2c0010a3d068e0008c44833f00044c6419d800244aa0ccc00116bd065600094ba8323000495d418980022cea0b8c00129e9056e000914a829b0004a60413f8002236a087c001021d04b60009496824f0004189410d8002043204ac0010129041600081048243000488b411d800219d2088c0010ded03e64db8a9e81d30f5420440e1865a295a06ec4532a75030e1c788e2816f2afc54385451529002e3468241001502c63a689ef0d3e28d2056c3a9145d02ae1d48a2c814f21b4511409f94ee2afc54a8a8708ae462a04dd165157d024e595862914bd))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec19a8c1e8107004c5288abd0cf221fc1f88a3a807300e4152801310fe2d0c5e48b870d020fc201ccb8700722bec1c581e10e6e004c0418c65170e00e457d86230c623184633871329e62d0c918839322de48fc0b781730009020e07f814d056e08bc12e4039853a004e5438083013e139c1f789c30a06141c34180130e420bec050886125ae0bf44dc4013822e04e404f84e707de270c2818013114a02da009c0390026027c04184e701f640440b19213216e0fbc4e185030a82046a09cc083013e139c1f780390026270c2818541198a03ec8088163242642dc08dc3bd2aa5045e273809f01060fbc4e185070d0617e438682fb0142218496b82fd16aa227445140a1913e4ab2009c09f1386027c04184e70072004c07d901102c622541ce83ef0a0e140c08b88211046204c44f80a125ad045e1f78683088a118c32785bf03862f9207dc3ef109a212c42788611066228496b850701430c14956409f8106028430384e70bf24424170809e8143004c5e084e70072020c2fc80a1106a20c44198861113a1a04306874105f2027e04f877a8143139c2fc85070d020284306885d102622743a082fb013f4df4386809f18190286340839709ce141c28182410e6e17e42b4830505fa1d0444e8b550df61c8461980a10886083c6188623185a1aa430c949120aa028e09c859a81431a043a08897229a227414d83970a82139c2fc950f0ae6058c2ce84d324263034aa9921706cd004e04180130c12028444b93568143004c305808303ba1824019803904a2453453b84450146267c07d838703be06a4880889f02ca059c27680a081f7028c4cf80830072004c53b90bf0c160774304803305c609442fc80fb022e1dec27684ef0ada1114171838703be0dbc44f823b0143208c3b4846308d21e0c06a80a0822f267c222914d0d9a077c2bc889f02ca059c411846308d210c406a8117286503ee051899f010600e40098a77088a453430581dd0c1200cc17182510bf213ac3bd81df0a2e15e444f83d902ca059c411876908c611a43c180d52865028e041801314ee453430582e30bf2139c44a877b0146144407d40a38106004c53b84e70c16028c07dc0fb0a05045e3c188070ed20f64308840a8147020c17180130c12182c53b914d112a17e4273877b088a1c8405184631046227c0ef40a38866020c05181e301f720cc44e81de814716fc0e4401394ee045c8a680a3047208ec32a864901060b8c01c82510236267c4cd838703be227c44e88610fca1834186830707ca050c00980fb01ee15e2009c0132879046e2fc84e707de2c9c33392d711f2164c3bd841910c614443908825106e118c0f180d504f21612051c0830146139c533811b112e077a08dc0a309ce299c341899b133e13bc276808305c642fc1c389130e820dbc44e81670fca487c186814302361e5c3b283310395028e04182e30bf2045c051877a822f045c04141df870e4ab208bc38722b5028e04182e3217e0e1c34083690e82227419a87e5243d00e604185f903be0a942738039130225f45768bc10d0a078417183850466096c1f591e522ce098c10e827503e6028c08b8783061a23dc3f387e302ca218485f877b0c1a4d7c1f387690682072a1f5c7d1113e426a13ac233070a0b8c0f0868509ce1ddc3c1827504c61f3c3e687e515ea42fc183833526bd09d60f980a284b7139c219842d083107ce1c28081088e11da01cc1df054a020c27e81df054a0fbc34184450106242c48791b90071077e041856914ee0e4c0f9859b04b607841c581de84b72bec6178b1483e7288c041838b0106078453b81c30b7a0e4c3e284fd053e267c1f581f30272319c318876118c907ce7f78fbd21264e148118275206d077e7f781f3269e058c1fd40398e8200e444f889d10c2208c41992d708d252fc0f181df010210c406a91b68393154c2d3883c81072dec24084e9170e1a0c1f7844510c2208c96b846325aa086406a843104b6020c48493210391096e5c383ef0d06208c96a844508c6035443092d70b7a25344a886b5098a46fc41491a303c620c4419914d113a543c3a0825b2865078e27383ef182a051428141c9839224240f1448196f62e1c6178ba088ef139c11982e306de1fec4278578836711240d9446f849a05cc1be446b8b4202ea233c6451141115e2ab828288830cb451e43478d520d1a20cd1b10a050ffe58d8a4e87f72a1c53b866715650fde366857284f309e441f43d58b7614cc571404b80963ec47d785bf1f69049606c8800820b04140924205882a09aa071c0e304090ed63b0838c824f0f3c1e08126873f37c47d580d31d2d0e6e0a9831c871b174c2f385eb0bc609fa1c0d45f19a21aea088c1052ae1006e00d81108047006c011427f803609fa141c01b0505095600d8254801f006c00740ab803602aa045c01b011504e600d81388017006c005405b8036016a003c01b000d0dd600d8d2886e3006c3cd436780361542004c01b00110d4e00d84dc804b006c01243278036134218fc01b13e5005e00d8016863b006c491431b803626720cfc01b033d0c6600d8480862f006c4bf4315803625c2167c01b073d0aa600d89668543006c4b0428180362572135c01b12b1099e00d89568487006c4aa41d98036253a0bec01b1295048600d82ce812f006c1ba407b803624ea032c01b1271) (ReplayFast.packedGroup 6 0x351c02185ff0bfa276407e86d50a2a1d9471b8e23010a01162528d048067202c01a804500f638b428080331a4901ee216880f0f0620144058035002a351c02181010bfe17f403d8e270156031c07580df01ca01746f68d0519be084c10d8215014a01fc6eb8e011b8209443b282c301ea3492055c07b1c4e0574216880b102a00d42fe85fb0276201440880151a8e010c08085fb0bf210e44d0820b00ba036c6f68c910542089c6eb8e01038e370203dc15d102210b440485fb0bf203b421f85ef00be159c105871f0c7d01ae6eb8047866e3802022c8050f4200546a38045265a3492022c80b006a00ce00a8d47008617fc2fe819302fe337c6b5808101fa1d9200ac0150065007e0cb8e32802b007c0358d6b01ee005470f81010bf64b842858045102e36f4711852f1c5a140499e8148808b007c0358d6b01ee005470f80350bfe17f43ff81491c5a14bc71180471c661d9c040819b19bd007e6c880151c3e04042fd8c87003e0114716946524f61b3c297850b1c6e388c21080e9017620540d587b50bc204dc7134045803e321c69280151c3e0404215850102721ffc402883f0f42153c047850b228e35aa00fcc871a4a005470f85fb003e38b421585c10a0204e471b880b100a20543d0808f28da35ac079914707ba142c0748e22803f011471385bd198e054c21f91af025a159a00ac07b1c4e005400f8d91008b17142e18e2d0d9e38da00fd2e10a16053c00a8c871a4a00c400f8ded00f6389c06d85fd0bf617e410e84310d72045c31e8e2d10d216fc40a8e370812254c711401580f6389c00f8ded0bf617e400a882d043a10c435c863c802b210c00a92e10a16321c6928031003e37b403d8e2701b6040410e8431022e38b40a880418bd638ca00ac01f1bda04046c880150f76079200ac07b1c4e17f440c801524f6142c29794871c45005640c8c871a4a3644018807b1c4e007c6f681010bfa17ec716842f0082388c00a84091c02142c9bb40418082321c719949108fe069a020c07b1c4e01ac90c9465228e36447008e2d0a16171421780410089005610d80d7008e109400a90ef08b2142c3ce8543026a03cca3640158bfa17ec212801480f710ec7198473080100ce6438d24803f00cc0988e0100f64e84692801f1c5a0e6c69e820b044e35ac08d8dc0803f00cc719854108e602ac00f407b806604c4700843b021a38b403d85bd1c6611cc00f410d81de054c1cd8c910416089c6eb810d1b8104c6115814c80f7142c0208433008b15040808151015638ca020c845101204f2019c07b006601042858d911c4e38b42e2842f01b238b46c881011c6602ac3134041808a341402093a11a4a00c403d8d911c4e00cc71685c501b20f34700810129aa46ca022d3a11a4a01ec6c88e27006638b421780d9079a380409a8031004e28146eb80450422346a019c07b1b220f347008e27087a054c06c81010bfe17f410f843100663704113805f1876039c6828cdf008200bc9a5807f022e1d9407981308067087c01981171a7a4e846b58d25023706340a3407b879a38040998e2d087a01ec08d821f044e375c6e0927b021b00cc2fd85f9021a045c0e3881c826703ac0a783cd1c02389c08085ff0bf610bc0998c9100be375c1058227008a370409e803310d220bc404805d0efa13fc06781fb19be34141449438826710bc0a785fd0bf610d4711813d10d22054204850b0265053621d80ef007505262158138828f17fc2fc830303cd04f62fd85f90e46087c219863e8277101c71141398bfa17e428083f4826f03646dc411b844601ea08bc52f1c46011c080810d084e526a089c0d901ae389c6f68223063904362fe85fb0a1614bc2068e22820304346c8813b1a8e050469281471c0205247168137198e0402086c3cf1c02050c09e8d25190e351a05bc0810143064c66f409f810a02760bf8d6a810714047e2403989f200b2009c0830ec2004c041868b0d46133401c82d70d9100e600980830ad202dc26680390d1646e404f889f112e21843e8914d013a16748cc8c1a813b139c2b9865501420f8c188809d14a2133c51140a189ce15cc32380a10c1902de224868b0332306c2dd80b701f71cdc0a6824d049605f4266868b275210542999125062200b40d0818f022502de39b868b0892066460d84cd0d462b8c11086c8814329440f08a22813f46e48ec4083813e020c009829d016e2fb204fc083013e03ec08d839314462944041809f01f6046c84d889d0072028427381172136227414f838b03c217e4086411789ce4a6408b8ab88237195c5f641178656105a086c7370fca0434170830c821b1f9408b8fdf05ee14044428fed0e56043419c8f52822f0d2c39782c7061d03ee5288a23013e00e4273838b2136227c44e87d123ca08c45b3862316ca0ee44528b4c816f020c009829d0c46297c01c924d113a294427380b68143027c52880830026028407d863117dd03ee14e8631164a53cc5b440a194a2020c01c84e7002617e45f68abb053a43e4591409f94a2020c01c8013013e028205bc8a507722f52050cbed09ce21fc56f909b113a18c43118bef14be1c4c35586190772106c5ea409f8072139c5288013013e426c44e92990072426c44e84e715720ee44528a94813f1cdc0c88a22810729440418365007246e4511915b217e4d7c27385f905c6)) (q (ReplayFast.packedGroup 6 0x114429485210406115400d82d4814302840ac81a100ca10f418840a18eba1d842ae818b1b6d027e1438a5e813b1a2cac5404980923f146468fc8812b29a42d28a6a811f033476d40858e3a04fa040c89d10a212a203fc57b00c101ee266958480eb1a8c04a405d8e120172035c07100e901a613e82c080bb0e942074057835e0b32023c72b03e901160b9802c8087069c6b481b08027004c559404181e2294201bca3d074a2942019c5cd006500d637e83a71826551a019d00f0b9a3ddc19b903c803f50ec0d340158d66003a003c0430bfe17f40b480850f65000e00a8d47000e349407a80371c5a007c70f80350bf6000c0194037806a00dc68280471c4600546a380071a4a17f42fd849d1c6e1464206880d0f561f6201bc04119be00546a380071a4a03d401b80430089011e0208cdf002a351c0038d2501ea00dc01a804309323414022c0c900fe01ea020c035003e53a470f4007803e387c01a843b000e4c7c66f4007800e007c70f8035084e00ce71194c31c65001e0208037002a351c0218101000e37b40698775101201040198159006a17ec2fc80aa800f00cc0ac801f1c3e00d421d80151a8e001c0778c9100d501060198159006a082c18e8ded04360854700844f1b8100ce01a801f1c3e00546a38e2d008238cca618e23084a00cc0cb880d1b221eac4ec80a4808300d400a8d470a26145471b84971c4500d601a8037806200bc0238d24806b389c0228d9101b2007c70f80151a8e04042fe80351c6e170c0db87b50f76205440d8c5b00ae388a01ac0351c5a176401b80351c5a38cc0c5857d1a4a010461c855c808300d47168e27002a351c28585270082388a02bd49108b6555201bcd6b00ae020466f80370f321ebc0228d91002a351c713801f1c3e00d4716843d0ca21b44719847f034252446928e23011e108c020850300ba14644188e37229a42fc2e885731af205ac70083332ac5015e00a8d4701fa010c2ff85fd0ece00de3db80451b2200546a38e2701b200da022c01f1c3e00d4716843d1c4e00546a38043020217fc2fe815d008a35ac07e805719be00bc06a80810ece1d943bf80691a0a037c02f820b0ee6108ca458c471c4501a600a8d4701fa027a02bc19b1c65011600f8e1f006a38b421e80151a8e015c2858c4f0bb638dc28c804480af00546a3801f1c3e05fc6928e27008201169d48e22808317f42fd8dc4806b00d46c88e270082349400a8d47008a03f404e40459c4e00d46c880411a4a0114682805700d205fc05b8d6a80af00546a3851300ae38da034c0151a8e010c2ff85fd00d21e940508766808b389c01a8d9100823494022809f014300bc050409f819e00546a3804300f50116020809f1a49010600a8d47008600c407a80411c6e011402b8d05019e01ec03f808519be06046b5407b8bfe17f464a4045808238dc00a8d4701ea00c421780430bfe17f42fd87d904e61e9471187671c66066c66f807f0089010600a8d4701ea10bc28985bf154a226c020910e80af00546a38515094a388a01ace270b8a0364217801f1c3e00546a38101036e1ed440a80331c46524422d87bc806717f42fd85150811007e2fe85f90066007c716842b02920fcc692807b0066007c71681491a4a38cc0cb8d91002a351c0c58d6b01fa17ec0018e230932125c6828e370a264c1a00fc0330bfa17e402b8e27087e007c6c8815d0bde10b41f9845b0abe38cc0c281f0803f015c713801f0bc238ca00fc0571c4e10fc00f84bf1c01007e71985fd0bf200cc0658cdf006a116c1f984211c46015c713801f1a4a00546a380f501ad00d606880571c4e00546a3801f1a4a03d401a80c70842388c06bc4991a0a0fa46d740cb80ae389c21f80350202063c99f84791ad6032c06384211c4612646758d0481971a8c66380d7019637b468286c5092a07f2063c0151a8e010c0808399080a37b202bc033006a00546a38043020217f42fd85f908520fcc2308e3319be015c700819b1b220364063871f043e4f4a063c0330bfa17e421483f31c66118466f80c7031e35aa063c0330bfa17e421483f3003e3494719846119be066c6c880d900ae380400a8d4700ba15742de81bd069a339202ec0151a8e03642fe85fb0a1609cc8d38e230b86149c71b40578bfa17e4019842907e6118466f8e3300ae066c6c8405781b2057c2fe85f9006610a41f9846119be007c6928e33006a00546a38043020217ec02b871f27a6082c109821d0432375c6f68dc101ce268414b405781b2057c00a8d47008604040c78d6b057a1e644fd82f522a61ee43bb820b06c5007e01980350bfa17e40ac842d07e6007c6c880571c0201ec00a8d47008604042fd85f9000e37b410e80d700ba20bc055c63f0e3e0a1202bc01f1b2217f42fc8033085a0fcc22d8035015637b402b84051c4d02ae10d80151a8e035c91240a5831635aa03dce2700af1184023ccdf034238ca019c0331b2200546a3807b1c5a015c6928159014a035c06c81131bda389c6eb8007008d02960198d910ffe1edc00a80371a8d015e0198d9100f638b43ff87b722a600cc6c888050f4220443e380151a8e015c06b80d101b237b466f8e27000e046470082f51c66051c23c81ed1b8101ee0198d91100a1e8400a8d4700f6349407a850128d901ee01a880b0066364403d8d6b031638ca03dc7a3002a) (q (ReplayFast.packedGroup 6 0x382c2be84c881e7413c147905081b303643bc40ef8d661d8a076c3af05a5033e0678a3c805700ac17f40eb94a20e2c51140e9a49a2a62073caa101cb173c52c40e38fda462206fc6ff2231036e1a5911881b305040a28fc481af16ccaae406f89ca0f2a02fc05f00dd035611887d108ba0982069d09124f21dea067ca4f017e2902010c0270042043c030401f803e2a840678a77000e2a1c6fd867b0e7222843b7828102ee0e4c2ca83190176443c2ce9296819f0c6c6fd401f800e19ec39c801f000e0cb4056c63114b9007e44b909127660e8485c859d07260c7c0568899247e18a40b9816f0dd22a6c3558005800a1862003c67b000e2afc39c88972122007c53180cf153e45cc82640cf800e2afc0678aa90b421b7c6cb401f8cf61ce444b9091000e2cac55f4007800e142c33d8739112e42fc44f88670fae034c53187bf291228e44528695074208dc55b887105320b7442f8293052a109c1eb82bb057d001e33d8739113a034c5318a9301aa035c0678aa91526353433d8739112e453444e80d314c6001c54f84eb22ee19441e5400782c62a4c4198aa911c215a422985b72b7a2a1430b926b0b2252dc1db8ca709ca249408a80f70796007c6ab80071a1d035e0678aa9152619ec39c8897217e45340698a6327ae2a7c06b95bd075e217c51c40d7952619ec39c889d01a6298c06ac717156e0b94ab28a8481a719ec0678aa907260eb439c889701aa4534374871906f6034c54940d5875a0354a448a9281ab225c8a683ad0726033c55480d306f60b7c38795bd097a2a7a069c16302ee4f5c54f40cf8eb22afc067891f1606298a068c59d0115033e54f8759157e033c57f88972122582454985ad0b9e2f340688a62819f1d6455f80cf14420e2c1c48a4f14c64a6c6358bcc819f0e0c3598759038619ec1c68abf019e2a12068c08b18d5033e27388e515261ce444f889d0b5a4c04411883314ea03362228af1107103269808a1e81730a2c14640978d5e444a03dc7d110c217e41198385213a479426786b708be4a9203cc5a31525017e59b8f8905223b4a02dc1270ec21b0436386bd25361d5c02f875d01720ba439b800900f6238c191939301c64e849948ca300da31ec02d80790b3630142398479073e0db433f80ce80b701ec9c9875701721d8402f80090d821af4064805b0b06025a064d29b05d201ec19193290eae017c3ae82670d1e021203dc75701721d8402f800906b60ef41ac83532b36166a03cc4d50b75017e174805f06fe032405c87372112026424884930a6d017e36382e90192090412580cd00f2017c125824d06b2235403d802c819f06d43dc82b122c610b483c407980f207bc17340cd81924a3c125824d02fa19cc066816f005a055402f40cda51e0ba423d817f030608a4192407b80f61142064c35b0191032e39b819f049a00b2064c12311c502e621f82e901720c940af83290452017e26c805e817305643ae8284816f16644f640a3913a22ac84a4095906220cc848889d212902460a581431e7901c69cd86ee80df2cdc7c64047855651bc1564045840243dc4fb402ba2fe3f9c1829036801f011400c800f04823024051400f80de003c16a82411812003cafb8d8f0cbe309c13e873700de0f0402b92e5271e12c200cc1770631003e120827d0056074400c824104fa00ac0e8837f001e57dc604827f02ee113c8d5402b801e011412095f7181200ac03883c104fe01bc0234071aaa6496a015c2412aa60dfa007c0450482003c015955307820de2015c27d0482003c0e8801987760de2007c045048257dc60480cb26b2554c1bf80190e2a04fc29c810921ea00ac00781b080572c2c0974019808a309c13e80cb26b20244a8f82412aa60dfcafb8c090cbe01c40378019184a12d421b841d00561382048c32b027e1c4c86640718ebe0112037c045016e197c613827d29fa07a4a5a929b00de1d7c038818b02e60954004407182061c9c09f8173005a09541ef90c31a0501be02294b502fe53f2022c27d019a034406588e3016e090402286e906fe01bc94d81632bee302404886e70cbe01c43b1838d0b1101c63b1838d190e2ab405c871b00e20b2c41c9185150d024651b809514e501be06580cd11c609f40f48241008a1ba41bf80b72bee197c61380d102fe4a6c47181030ec60e340648091243a3094016806f095610549d58282819b090402286e906fe058c37380cb016e09f4afb865f065648fc06780cd0b1254bc037921d01a6032677d90371d66032480340d38d96014455682cb0e361fd45468631152502564208abc80e3025453b4045984e09f439b80710c36186419581cd010e53f409f810f07be0112068d29b265101c606780b7048257dc32f8c2704fa1cdc0688071010e53f40f581e9027e043c091818b02fe05cc016817d07be0dc406985ed0955034e1b8832704fd034612095f704fa3024067811503b62ab462682e106161f9412f8a72819f0904afb80cf016e070c3b140cf848257dc05b81b1019b0ed43b140cb848209f40e883bd06f102de61383ad016d01c61ff84fa805701c401586ee8193323c80e4047818e1cdc0d8952f008e2c2c26f80ba818f05dc2cd40b7ab6a496a055c1572a5d02963458488814302843b0815900ca10f416c831d05b6268416b875d07a215741e386bf0d8612b48928c5915c6) (ReplayFast.packedGroup 6 0x47746bb84af01ae2c640b08ae4803b1acc0d3943b08e20c84aca84af1632283c1344001805e0f1c34586c715860f3416882db018a1d743b089e907a2000426f80a103560efc00e875728ca0bb49cd88030065000616882db005e1a2c3638ac3018a1d5c3ae83d1078e1d841b883cd05b20efc0008449114a0f540644001805e1a2c3638ac30eae1d741e883c70ec20dc435f83cd05ae0b4439a935505021134ab98001011a061c127802b019d00be01783bf078e018c9cd87370d8e0b5c16882db07a22ffc01d86bf0d86080c0d6816f019610541ba403b80c60efc01787610b3616cc18f402f877e0f1c031939b0e6e1b1c3ae876113d200ec3a182d705a20b6c1e880770aba566c0bb817b06f60df4a9180c510064a0c37086e9034e1e2c46781112922185c036858f009a2244664802e80c71d7401d82d10e860b4c4208508807700ec03187350b3a0b4416d86a30d8e1b0c03a93a680c700ec2ce806280ef166c1b840638ec20f1c16b82d10eba0b6c1e889e90b3625dc36386c30256137c03a80a08077018c3b083cd0d8e1afc36180d907a20f1c16b859b12ee0efc3ab875d13d20b4416c82db00ee02844528e0b017a00ec06440bd835a080c39b80bc81b3428436182db05a21cd403a86bf0eae0f1c16b817701b204740008583017a419206cc17502ee1b0c16b86bf05b61cd410186c7079a1d744f48757078e0b441e8848503a6136c8dc952501ea028406c83a3176901de1e382d707a24c0c07e40638eba1d5c5598a77157e2a548e88a86805f3be47448edf043e438c017403b80ee04243518063007616cc299939304e20dd462c810080ef01dc84440638d46042401d939304e212c45bc8c9900c604069cd802481fb0a8c0d640f181860eca06cc2d50b2e010a06bc18f2b16166a06ac8a5180903460299276819b29940608a22805f00bc56440c9840e00ca00cc59d0032301202fc2ef00bd03061c483ec816f0e4c9cd401b848a092400d4047808e423c94980c908d5011e023859d2525011e44b914d016e4244273808b04ca011c06690e50ec202ea023c4e70e86011c05d875d0dbe22e205bc89721220e4c05b80cd01a216b406040d188d64512060c08b112e424444e88510386132c2cc875f01821c2414187df000e44542a0852d0e4a04fc1a78bf4819b1c2489b924701a228a205bc897229a2274419889f1046139c8729263017616740e183b5016d03268c58c7723fa011c06440c18fbe148c58440b984fa309c9ce40b78d0e139c06640b58d320352037c5f900dd02c6a9889e72a3502be2db80a98d5a014c89c408f80a64ad2041c3ef166a11940ed958280ff1db439e407394d212a451f405580aa2aea038c397249619f4038405f8dea0bc4225802c80a71d6438889e9075a0e4c38886e906f61c5c3ab817700a62a7c54e86291535014e3ab81630dd2017c02993d7109e2284af040698a8e001c3c0405f875a4b02029c7110eae014c02cc0071575014e38b8719151e1d5c38c8ba6808f1a2c2d681b3016d00e65eb91d680532dcc52c4021872a0c6200dc7350072006a004c35d078a0022006c2f10059002639a85690e521cb4397875d077a0f3c1e687550ebe0d841af800d0346114c06b80090afa15ec106802906ae00841b2939b02f205ec8ac90b706fa0804016922f0cd202ec0d3810728762c14257878b28f2163c78f802700be05ac3d887af0eee1edc0da8f90804f28b451d8771146d00861b080290e6a0d840d180d7001215f42ce8597034e014c01382df0b3a0d7c1a580bb004207dc588937b08ea129402c8a0f008e01765438a231bc22942023c05d14ae276c5304021882e0084a1d9303047a011a010c0bb055600c405c8021008202c445587eb068a07e455a8771151d014e17993ad03ae105c023943b006202e40108a0f1b3e19dc020910d016100c65138a3b16e62892014c7350209008650782b3039d00361b0875f0eaa0f3c1de875d0e6a1ca4396872f03464bf400480210dea16041bd8111034e02ec00680a900521324a14843704a62a542e78a56805300dc07883a50ee2295a006c75d0e6a0d8439681a30e5e1ca497e8021079e1d7c3aa80090b020ef437a837b022200a414480bb06ae069c2bf835f079a01240298069285211e421b86b108da4304006930300fe094402b81c5046a3edc7c98f49060a0b12014c75f077a0f3c05d872f06ae069c3aa8009079a50ec0579429087610dc20f846d122245d407e81cf00a600c4034821d00524a8c0474069879a0ef442d90250b8240a2014c21d0051014e79a8f390b823c5a014cbbf00624a8c06c80831f8100861e7872f0ebe1d54394873506c21cb40d1835f079a0ef43ae820d00a600a403992fd00120c7c2cb95f9018a01a401080bb015f13240e7804880431cd4229843700422d646cf4069a45e02d405d810318de283c0344029863e00a42368b3f1a1209ac0eb951680a71cd410687290e5a0d7c1e683bd00a602bc06081008207283c26441018e6a0aac0ea804508a6008417940af8e6a08341af932b015d03f612980fc815f014c39a83cf0e5e1d7c3aa872906c21cb40d183cd077a1d7405740fd817228b2057d2fd00120c7c2cb802907fa03f4057827d141d02be0578a0e81fb01a426384c9017501a65e8806880531cd427b802881ef10c4219822c81eb)))) (q (q (ReplayFast.packedGroup 6 0x225c84891371456282c27e8a32806f0e4c0bb83190b3a45c41d080370d0e4b9a01bd17107420e4c0bb83190b3a0c6c973868114dd00d601a8a25006e44dc454876d00a60a744208a3e80a7423c5064037806a1d0c1a48441179a01645274035806a1d0c05d8053141e08f443f8a3f006e23fc5228bcd00ed014e01a838322b2058c8b98709148a11ac84b40358122014c04780bb1492476444b9091006a293c2358b5b22da290c5258063a28a018a048c5cf1479023e8b98a4480a728946099136806b023c0008053144a1a7c04886870d1228fc506914f006a28f2029c08f012e024434d8a4b08820e4c002c05322de0eac91f846f02de001204bc6870d1228fc43f8a0c8123023c00086fd01761ceca7785630ac222741d08a430b3a11ac4288a4508a657fc5eb8ddb07a62904525834b01bd023e38f826c811b0b8c68f836e806716740b684f1167e031c853401d8d6600ca000c001003901a63598068804f1acc013405b80b60072011c0230039002e005801c811309bc00e401180220072040c099003901de10b801c80eb083c00e407381fe007200bc017003901c6329801c80db306c00e406b82e20072033c15b00390196a7b801c80c7478c00e405f90fa007202cc75d0039014e352801c80971a3400e40458eae0072016c761003900360bb86b3001a2a8433d804b008a2a1c0b188390e7229dc44b8599229a4adca87859d08861f7c01684cb090e060422b404b82ee1acc0068aa1150e058c63b80451072225c53b914d0b324adc2ce802d114a45e2022c1770d660034550929b0025010e3ab800c806700cc02180452b8628ba022c0471455010e0068a3a8067003451d800d006628ec2d28a2c806728bc51685a3123e02ea016c44909961f7c243943b09621aa4453834280571684517400d875a0e4c015800d00b200743aa802d04ad00ae1d6839308de0074356800d0eaa00b41bd82f1000a095a006c755075a1d6400e86af011e4a6c1c988992af60bc400683d129720f3c0bf818524da06042528067093a0abc9cf93f51a9a03dc4f48d370cc200ac1759047205a420c7628091054d00361c9957b075a11bc00682f10dea2264123929b011e1abc3ac8737008a128c25293f503720f84085800500961a440df847d2736010c0558033140a0f4a025c5b505923424686404587260eb4237957b0d5e091c1d682b5009634c41788004801b0bbc006402d875a00b41e3939b0512200c3aa801d2a662ab2016c3ad00a649dc1d6804507920a249cd805300c60dec1be82f1049a00b402f83470411017e00e8045075a0f2414481c117fe1d5402f800680c70eb41e4828903822ffc9cd818500b2082419e405982de4e6c0b9802d00a60d1a022c3ad016e014c02292770512007402c8755000e50ec15c839307a6129403892290c522872022c01d0eaa001c02280d100bf007402c82b90eb2014c05d94890b6e18a419e8c77113a2284428876f00be2d8450a8a8f24ca0e4485b818f0171017e5448a170952499452240458726011411283d28087128c252816f02e61cdc37a82ef06e60ddc01681b1008606e423e83e080b30eb402c839505d2021c3ac828900a64ac40ec939b228e35344c187550c2e40947b1833f200101663ac80bb003a19ec34c828900a60eb43aa8393000e4e6c054874f29124a0cade862900b21ce444f889d10a620ec4288ae100e6067402f8a8f0102292a02fd2290c36100c100905b044a290c50a838b1745016600e80071a9a291454d8a89069e0d1c9148069203601ac2098d38800b1ba400240558d4e241a026c76100b100860bb802080970ec404b40498b421cf403f8897115245341fb8744803b0074541403b8eda4a14441402f8146034c4428897250900760178abd003a0d940ff870905ca31d42728a910076225c848912f114a2ad201dd24d155d0076017801d157a29843848cad153a00ec454876d23160c6c539403b805e2af400e8709195a2a74530917304c900be00e85bd11ba23643aa8abb00aa443c38183ad01a202bca44859d153a2a4488392112402215c44680e2804b13949be401d817600743ac8393157a0c5454e875f157643f40238a90803b1d7c02a400185a21d7416d83bf07a200bc34587570d8e1afc3b089e90002165c00e818b0342009401d92b102460bb4032804b025601240ca80a080970fe434585bb1aee562c2088ae3119e0654ab686e3011100ee0128001005e165c3ae876113d21b1c1e68757077e0f4401d855d0b763014024804b0c2e0ccc7c2403b804a000400e81a10eba1d844f486bf0d8e00bc34582d10076065404e86e30dda04ac6f187308077000400e802f0eba1d844f486bf0d8e0f1c3ab82d705a20b6416d83bf07a2028401d939b03421a2c6bb84af2b161054572811f019500ee1768a0f01e50096643801d805e00042cb87610d7e0f1c3ab868b05a20b6c1df83d1003a1cdc9cd82a917fe04741268025034e0dec23f805f23ba03ec2dd4025803a1cdc35f802f0d160efc1e3939b05520474126800105a20b6c5ff86c7031e05bc052802d07b62b8a00ec02f0002165c3ae876113d21afc36383c7079a1d5c34582d705a20b641df83d105da0074a68803b004a19bc1ea812a80770b4401780010b2e0f441df82d90eba0b5c3ab83cd078e1b1c35f876105da0074a68868b05b6) (ReplayFast.packedGroup 6 0x1494d8059157e0ba454384e7221e005c51194fd2496004401e818701e1005e1c7805b25360004847889d1066214404485050e4a490408a834b01e1003e002800b00120d9402c8dfa80170114004c009002e003c00540178016008400d8009008631dc00b80bb0376001c381889d10a220ec03484c30979008600595f3075e0efc1d087170d4e010c00480070cf616dc2298055077a03b405682e5017e221c1c48a13137e55d4167401b8016010c004807c801f010c0078006802f002c0218009000e2294007c629013d002e00480050136002400f86df114a001c05d8c77113a214441d8569000a2a54602806909d612f41e1832f0a39002600280090eaa2a54387800b14ca0b9454384e51619002e00494b5022a1d540028a9501762a1c63b922b194d00263aa80090e2a19ec043800514ca0ba494d838f296a013c12181a51476061c1d083bf02c62a1c550895b2292167406a87d5001e029c55c4009800a00240058c77113a1d5455082e509ce4a444528ab880171d540028a8680131d540028ab30c462f5c55c400580162c0c002800900160cb41d2836500b22ac42b78bd7013d001600580bb065a0d9400282f500b22a140dd8079002d002e002800b00364a6c0108a2b005244da010c0bb000a4a6c3a18023004218cc013402180b2008c05d8009000a4a6c1c1870905ea1d0c30b802b0c1e00842ce80a3246e025400b85c70b92014c42893331526231c42087ec80570214133802080470024002929b05d215a4043874304ee007c85090a70b6601b4063401b80160e0c3848009000a02ec52a80230b3a168c52b8bd714be006c44f889d112e214c4289091225e0e840048bd714be1a6c2788569000a02ec3a195ff270e294c015801f15c20d7489f402b800201641e980db14c5008e17a801714ae2f0c8b688a90eda006e9268a5c802f1c24051883b012a48dc8a088f32166329c094812480171c2400480bb0016295439e889d112e20ec848801722da1d2452f8bd714ae4504272833b005d005e0058017017600242d18a5700b2298c01c8a5c802f02ec39e8897212244dc513889f10ce1c240048569000a1d0c4ed801f094e2ee452b87150b3a0e845eb90a114be008c20a801b0061002e3848009000a4a6c39e889d112e20cc4289091226e01dc94d913714560e3c174800100b228e40588a2d00a601cc019916c801302ec00483650016005c07c83a5179a016200bcae90175002e53d83a500521d2a004c0bb002e002c38480088017005c00280bb2536002c3848cad1455002e002800b002e11ac05d869f00b237640b192b107421d2c649802991521db49268a7e802f00140058a59253628bc89b888900b1002e002800b14b24a6c517913711521db4074400b800a02ec3a186df0016005ca7e924b02c60e844244017a5361d0c36f8cad1456284c1d486891679002e3a186df001332b452a40058e86001400b80090602039a004c0bb006a0014004800b0e7a225c01482e10e122f5c52b85a301a6139452a402996e600d2005c009000a00d405d83831a3e0e1c0058a5300521dc4afe8a56805302ccaf8805f06564ea4038400b8e6a462c44b909108a62f5c52b8d9d061201ac34f8a26801300140048a0f00561d0c39e8897212244bc5e880bb005600d40028009141e1cf444b909122da002c22987350b3a1a6c18487050bf61ac4014811d0cee00dc52b8a1505c657ac06084e316ad00de05d8035000a00ac0048a0f0d361cf444b9091061245b4005802908a61cd489783a10b3a227c43380170e86428401880dd00461c5400f808080631ac4382869b0e86100c208861503ee0ab415a8001078e0f44090849901de156c264402988a61cf444b909122da167485f822f048a09240308163011a295c102873d112e42448b6859d08a60914124806100461c54531862514b9008e278960f26e9002e0028009141e005c0724009802e001401a80290056001401a800922da22a43b6873d249a002a004c02b0e0a17ec0028035017616742d184530012008c85085910cf6295c27195ea801302ec229859d0e6a00ac382869b0bf600d43a1816300620e1c171930d11621cf41d0889f113a225c4298885217e138c1b78313270e08bc03a80ef0012343415b82c915c228a2018c0bb08a6168c39a802b000a1d0c52b95fd14a614f4696806b17a100ae00280310069005e0028035017611ac5ad8017141e01fc454916d005500c65b98a5e80572dcc37c4017817600d4002846b002e1ce444b90910e96012401f80bb08d600d40028049005600dc00b8739112e42443a583a10e864ec41ce8065006101265b980170e72225c848916d16b6295c0318a5e806f005c39c8897212245b45ad83870df100ae2508006802f190c32386810092002e1c38a5c800b002c01b803501761c24002846b16b6425c0b1916f0056005c516402b8e12425c45c857105c2193434f80490716284a00bca0b169e0e2c34d913c800b1d0c50b86890716426c12c8897145e4244002859d0116300a002c39322da45140028a9a80171c240158391006e0a746cb800b002e058c96090970742024c954402b806e02ec3a1859d08d6300c045802b226e22a43b6918b053a29aa03bc01d094d014e51a8bd7145900de01a839322e605dc18d83190b3a00dc02989d314221a249734053a316)) (q (ReplayFast.packedGroup 4 0x2ec067800b0cf6001c0048aff113a2144007910f1665003e3188a7e80130e1c004854914a9002e022800280132f8459940058eaa000e002800b000229440078a2321362274001839314ca0b84066816300ba00149aa8a87152a01bc559400380020014528800f1446426c44e8851112e227c075800b05c2000c0048011019a058c0098a7726aa2a1c0128a9480270014005800f144600040758a512136227c001889d10a200240088a6500f62aca008d173063628ec53b82b90169003e005839d002200040028a51073a003c532801314ee21fc0598a3b17a226f402f4013800a02ec343918b07e2227c51d8823059229b402584b91566020c543400f800a0004005839d001e28ec002801114ca010411f4011800a2a1c05d95c300ce0c6c54a801918ee29dc2a18466801f076c0028a5105c245cc43f8a65008229dc343918b113a1f941868115047a1cd40c484530d6209ec02b83a107820d441b54009800a000402c8abf0dbe0144004400b800a2a8400280010025002688c8a868003002c0048005001e299400080050016003c532800900b22afc008801b113a20cc17480870186045400b8a86803749345594017800a54c454a8873157218945594011800a002c004800f14ca016436f8011154100061c7805b00020ef404492408023) (q (ReplayFast.packedGroup 3 0xb40038001000601342de867b000a23b44748a8714a21b7c00f82e109ce31dc01d889d10f622344428b3306aa192c2a0854b0c76070c1c080151b610016001801f0002000c026800518aa001430f88a514f100162b480010006013437e800711ca139c9238c77113a225c8a690910c52002c89b801d008e0014962865124a6543a003c001000601340038009003e31dc30f8897212218a437e800910ea002c94d91370039002e07088a5013d00260168000800f2a1c0008003009a00b463b889d0c522ae44288833010e37ec174838f01622a540068316800b29445208a4311ca2912001c75f0003000400280030086) (ReplayFast.packedGroup 0 0x87590002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33024 : (runProg 6 (evenMask 217) (s33024,get4 s33024 0) p33024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h27 h46 h52 h58 h62 h64 h78 h79 h91 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s33024 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3601,Z7573,(R u1 Z4 1)⟩,⟨(R Z964 u91 91),Z4720,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5672,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6493,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3833,(R Z7827 u46 46),(R u1 Z180 1)⟩,⟨Z1125,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1125,Z1125⟩,⟨Z1969,(R Z5806 u114 114),Z1969,Z1969⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6717,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4171,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1300,(R Z5159 u114 114),Z1300,Z1300⟩,⟨Z2151,Z6054,Z2151,Z2151⟩,⟨(R u57 Z3002 57),(R Z7005 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4511,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1499,(R (R Z5376 u106 106) u114 114),Z1499,Z1499⟩,⟨Z2328,Z6294,Z2328,Z2328⟩,⟨Z3373,Z7280,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,Z7647,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R (R Z4918 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R Z5693 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z6538,Z2665,Z2665⟩⟩,⟨⟨(R Z249 u14 14),Z3878,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1165,(R (R Z5035 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u103 Z2016 103),Z5828,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2833 117),Z6813,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4234,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1335,Z5186,Z1335,Z1335⟩,⟨Z2216,Z6122,Z2216,Z2216⟩,⟨(R u52 Z3060 52),Z7089,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u78 Z696 78),Z4590,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨Z2404,Z6321,Z2404,Z2404⟩,⟨Z3420,(R Z7419 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,Z7718,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1865 u116 116),(R Z5760 u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 Z2692 52),Z6578,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u103 Z317 103),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1206 u32 32),Z5059,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2052 u39 39),(R Z5861 u114 114),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 Z2899 128),(R Z6865 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4291 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u27 Z1359 27),(R Z5274 u106 106),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2242,Z6182,Z2242,Z2242⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7167 u46 46),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4632,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5531,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2461,Z6361,Z2461,Z2461⟩,⟨Z3489,Z7453,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,(R Z7759 u46 46),(R u68 Z161 68)⟩,⟨Z1100,(R (R Z4975 u15 15) u79 79),Z1100,Z1100⟩,⟨Z1937,(R Z5782 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R Z6638 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4109 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5128 u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2082,Z5990,Z2082,Z2082⟩,⟨(R u121 Z2934 121),(R Z6942 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z595,Z4406,Z595,Z595⟩,⟨(R u96 Z1439 96),(R Z5302 u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2291 u106 106),Z6234,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7228,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z882,(R Z4679 u114 114),Z882,Z882⟩,⟨Z1706,Z5567,Z1706,Z1706⟩,⟨Z2491,Z6426,Z2491,Z2491⟩,⟨Z3550,Z7513,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3621,Z7588,(R u1 Z10 1)⟩,⟨(R Z969 u91 91),Z4728,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1789,Z5676,Z1789,Z1789⟩,⟨(R u52 Z2573 52),Z6502,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨(R u65 Z202 65),Z3854,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,(R (R Z5021 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1973,Z5811,Z1973,Z1973⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6726,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4179,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1311 u58 58),Z5165,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6070,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7023 u46 46),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4562 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u62 Z1509 62),Z5382,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2342,Z6304,Z2342,Z2342⟩,⟨Z3380,Z7320,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,Z7657,(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R (R Z4925 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5698,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u52 Z2671 52),Z6546,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z254 u14 14),Z3882,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1172,(R (R Z5039 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u103 Z2023 103),Z5834,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6824,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u27 Z509 27),Z4249,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1339,Z5207,Z1339,Z1339⟩,⟨Z2221,Z6134,Z2221,Z2221⟩,⟨(R u128 Z3085 128),Z7123,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u78 Z700 78),Z4602,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u27 Z1571 27),(R Z5407 u114 114),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2428,Z6328,Z2428,Z2428⟩,⟨Z3427,(R Z7430 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,Z7724,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5765 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2725 53),Z6584,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4088 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1210 96),Z5080,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2057 103),Z5954,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2908 u116 116),(R Z6878 u46 46),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u4 Z564 4),Z4296,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u27 Z1367 27),Z5281,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2254,Z6194,Z2254,Z2254⟩,⟨(R (R Z3234 u61 61) u64 64),Z7193,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4640,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5550 u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6374,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3498,Z7458,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3793,Z7782,(R u68 Z165 68)⟩,⟨Z1105,(R (R Z4993 u15 15) u79 79),Z1105,Z1105⟩,⟨(R Z1949 u46 46),Z5789,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2745 117),(R Z6658 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4117 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R Z5132 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2093 57),Z6006,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2938 121),Z6965,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4478,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1469 u61 61),Z5311,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2295,Z6250,Z2295,Z2295⟩,⟨Z3321,Z7243,Z3321,Z3321⟩⟩,⟨⟨Z895,(R Z4690 u114 114),Z895,Z895⟩,⟨Z1723,(R Z5573 u114 114),Z1723,Z1723⟩,⟨Z2495,Z6438,Z2495,Z2495⟩,⟨Z3574,Z7522,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R Z7608 u46 46),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R (R Z4909 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1796 103),(R Z5681 u114 114),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u52 Z2621 52),Z6514,(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,(R (R Z5025 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u103 Z2004 103),Z5818,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2805 u114 114) u126 126),Z6781,(R (R Z2805 u114 114) u126 126),(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4188,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1316,Z5171,Z1316,Z1316⟩,⟨Z2195,Z6082,Z2195,Z2195⟩,⟨(R u121 Z3026 121),Z7042,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4573 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1528 96),Z5387,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2347,Z6309,Z2347,Z2347⟩,⟨Z3386,Z7398,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3707,(R Z7682 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4930 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5704,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u52 Z2677 52),Z6552,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u78 Z269 78),Z3886,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1179,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1179,Z1179⟩,⟨(R u103 Z2027 103),Z5843,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6834,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4258,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1346 27),Z5234,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2225,Z6148,Z2225,Z2225⟩,⟨(R Z3102 u116 116),(R Z7133 u46 46),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u78 Z704 78),Z4610,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1594,Z5412,Z1594,Z1594⟩,⟨(R u103 Z2435 103),(R Z6333 u46 46),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3445,Z7439,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3750,Z7736,(R u4 Z144 4)⟩,⟨Z1076,(R (R Z4951 u15 15) u79 79),Z1076,Z1076⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5770 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2731 53),Z6602,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4096 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1217 96),Z5087,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2061 103),Z5969,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2926 57),Z6919,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4311,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1403 27),Z5287,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2266,Z6206,Z2266,Z2266⟩,⟨(R u128 Z3247 128),Z7199,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4655,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5555,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2481,Z6390,Z2481,Z2481⟩,⟨Z3531,(R Z7475 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3801,Z7788,(R u68 Z169 68)⟩,⟨Z1115,(R (R Z4997 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1959,Z5795,Z1959,Z1959⟩,⟨(R u117 Z2750 117),(R Z6673 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z384,Z4122,Z384,Z384⟩,⟨(R u121 Z1280 121),(R Z5149 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z6018,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),Z6976,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4494,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1473 u61 61),Z5336,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2313,Z6262,Z2313,Z2313⟩,⟨Z3341,Z7252,Z3341,Z3341⟩⟩,⟨⟨(R Z914 u114 114),Z4696,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1734,(R Z5663 u106 106),Z1734,Z1734⟩,⟨(R u128 Z2499 128),Z6458,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3585,Z7528,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,Z7633,(R u65 Z22 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z4914 u15 15) u79 79),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1805,Z5688,Z1805,Z1805⟩,⟨(R Z2660 u116 116),Z6524,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1158,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1158,Z1158⟩,⟨(R u103 Z2010 103),(R Z5823 u114 114),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2810 53),Z6798,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4216 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1326,(R Z5179 u114 114),Z1326,Z1326⟩,⟨Z2207,Z6110,Z2207,Z2207⟩,⟨(R u121 Z3037 121),Z7076,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4580 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 Z1537 96),Z5396,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u78 Z2389 78),Z6314,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3413,Z7412,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3716,Z7694,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4934 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),(R (R Z5755 u106 106) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u52 Z2681 52),Z6558,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4058 u15 15) u79 79),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1186,(R (R Z5050 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2044,(R Z5853 u114 114),Z2044,Z2044⟩,⟨(R u52 Z2878 52),Z6843,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u4 Z548 4),Z4279,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1351 27),(R Z5268 u106 106),(R u27 Z1351 27),(R u27 Z1351 27)⟩,⟨Z2238,Z6170,Z2238,Z2238⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7142,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4622,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1637 96),Z5525,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u103 Z2444 103),Z6340,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3471,Z7447,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3762,Z7751,(R u4 Z154 4)⟩,⟨Z1090,(R (R Z4971 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u117 Z1917 117),(R (R Z5776 u106 106) u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z6618,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4105 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1226 96),Z5108,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2066 103),Z5978,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2930 121),Z6934,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4390,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1431 96),Z5293,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2276,Z6214,Z2276,Z2276⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7221,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z859,Z4672,Z859,Z859⟩,⟨Z1680,(R Z5560 u114 114),Z1680,Z1680⟩,⟨(R u128 Z2486 128),Z6410,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3545,Z7501,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3826,Z7809,(R u68 Z173 68)⟩,⟨Z1119,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1119,Z1119⟩,⟨Z1965,Z5801,Z1965,Z1965⟩,⟨(R u53 Z2754 53),Z6680,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4158,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1293,(R Z5154 u106 106),Z1293,Z1293⟩,⟨(R u121 Z2128 121),Z6041,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2976 121),Z6987,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z644,Z4500,Z644,Z644⟩,⟨Z1495,Z5356,Z1495,Z1495⟩,⟨(R (R Z2320 u46 46) u61 61),Z6274,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,(R Z7268 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u27 Z935 27),Z4706,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1739,(R Z5667 u106 106),Z1739,Z1739⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6472,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3593,(R Z7557 u46 46),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3603,(R Z7574 u46 46),(R u1 Z5 1)⟩,⟨Z966,Z4725,Z966,Z966⟩,⟨Z1765,Z5673,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6494,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z181 1),Z3835,(R Z7833 u46 46),(R u1 Z181 1)⟩,⟨Z1126,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1126,Z1126⟩,⟨Z1970,Z5807,Z1970,Z1970⟩,⟨(R u53 Z2759 53),Z6719,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4172,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,Z5161,Z1302,Z1302⟩,⟨(R (R Z2157 u46 46) u58 58),Z6058,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7009,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4512,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1500,(R Z5378 u106 106),Z1500,Z1500⟩,⟨Z2330,Z6298,Z2330,Z2330⟩,⟨Z3375,(R Z7283 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R Z7648 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R Z4920 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5694 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u52 Z2667 52),Z6541,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z250 u14 14),Z3879,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1166,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1166,Z1166⟩,⟨(R u103 Z2018 103),Z5829,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6814 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4238,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1336,Z5189,Z1336,Z1336⟩,⟨Z2217,Z6126,Z2217,Z2217⟩,⟨(R u52 Z3072 52),(R Z7091 u46 46),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u78 Z697 78),Z4596,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u27 Z1564 27),(R Z5403 u114 114),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2407,Z6322,Z2407,Z2407⟩,⟨Z3422,Z7420,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,(R Z7719 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4943 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R Z5761 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2721 53),Z6580,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u103 Z323 103),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1207 u32 32),Z5066,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2053 u39 39),Z5865,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u128 Z2900 128),(R Z6870 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4292 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u27 Z1361 27),(R Z5276 u106 106),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2243,Z6186,Z2243,Z2243⟩,⟨Z3211,Z7179,Z3211,Z3211⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4634,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1643 96),(R Z5544 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2463,Z6362,Z2463,Z2463⟩,⟨Z3491,Z7455,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3782,Z7760,(R u68 Z162 68)⟩,⟨Z1101,(R (R Z4976 u15 15) u79 79),Z1101,Z1101⟩,⟨(R Z1945 u46 46),(R Z5783 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2742 117),Z6642,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4110 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),Z5129,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z6949,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z599,Z4410,Z599,Z599⟩,⟨(R Z1444 u91 91),Z5303,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2292 u106 106),Z6236,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7233,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨Z885,(R Z4680 u114 114),Z885,Z885⟩,⟨Z1712,Z5568,Z1712,Z1712⟩,⟨(R u128 Z2492 128),Z6430,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3563,Z7516,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,Z7592,(R u1 Z12 1)⟩,⟨Z970,(R (R Z4904 u15 15) u79 79),Z970,Z970⟩,⟨(R Z1790 u39 39),Z5677,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u52 Z2576 52),Z6506,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u65 Z206 65),Z3858,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,(R (R Z5022 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1974,Z5813,Z1974,Z1974⟩,⟨(R u117 Z2782 117),(R Z6727 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4185,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u58 58),(R Z5166 u114 114),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R u57 Z3013 57),(R Z7027 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4564 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u62 Z1518 62),Z5383,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2344,Z6305,Z2344,Z2344⟩,⟨Z3382,Z7323,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R Z7674 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z5699,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u52 Z2673 52),Z6548,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u78 Z262 78),Z3883,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1176,(R (R Z5041 u15 15) u79 79),Z1176,Z1176⟩,⟨(R u103 Z2024 103),(R Z5838 u114 114),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2845 117),(R Z6825 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4250,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1340,Z5226,Z1340,Z1340⟩,⟨Z2222,Z6136,Z2222,Z2222⟩,⟨(R u128 Z3090 128),(R Z7124 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u78 Z701 78),Z4604,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 Z1581 96),Z5408,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u103 Z2429 103),Z6329,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3430,Z7431,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R Z7727 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4947 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R Z5767 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R Z6586 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4090 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1212,Z5081,Z1212,Z1212⟩,⟨(R u103 Z2058 103),Z5958,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2920 57),Z6904,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4298,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,Z5282,Z1394,Z1394⟩,⟨Z2256,Z6198,Z2256,Z2256⟩,⟨(R (R Z3235 u61 61) u64 64),Z7196,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z833,Z4646,Z833,Z833⟩,⟨(R u96 Z1649 96),Z5551,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6378,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3506,Z7461,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3797,(R Z7783 u46 46),(R u68 Z166 68)⟩,⟨Z1108,(R (R Z4994 u15 15) u79 79),Z1108,Z1108⟩,⟨(R Z1950 u46 46),(R Z5790 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2747 117),(R Z6660 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4118 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),Z5134,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6008,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z6966,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4480,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1470 u61 61),Z5331,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2306,Z6253,Z2306,Z2306⟩,⟨Z3323,(R Z7244 u46 46),Z3323,Z3323⟩⟩,⟨⟨Z901,(R Z4691 u114 114),Z901,Z901⟩,⟨Z1724,(R Z5576 u114 114),Z1724,Z1724⟩,⟨(R u128 Z2496 128),Z6450,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3575,Z7525,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7623 u46 46),(R u1 Z18 1)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u103 Z1797 103),Z5682,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u52 Z2623 52),(R Z6517 u46 46),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,(R (R Z5026 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u103 Z2005 103),Z5819,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2806,Z6787,Z2806,Z2806⟩⟩,⟨⟨Z436,Z4190,Z436,Z436⟩,⟨Z1317,Z5174,Z1317,Z1317⟩,⟨Z2196,(R Z6086 u46 46),Z2196,Z2196⟩,⟨(R u121 Z3027 121),Z7048,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4574 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5389,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2376,Z6310,Z2376,Z2376⟩,⟨Z3388,Z7402,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3710,Z7691,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5706,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u52 Z2678 52),(R Z6553 u46 46),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4050 u15 15) u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1180,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1180,Z1180⟩,⟨(R u103 Z2028 103),Z5846,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2859,(R Z6835 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4266,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u27 Z1347 27),Z5251,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2233,Z6150,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7134,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,Z4612,Z758,Z758⟩,⟨(R (R Z1605 u79 79) u91 91),Z5414,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u103 Z2438 103),(R Z6334 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3446,(R Z7440 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3756,(R Z7737 u46 46),(R u4 Z146 4)⟩,⟨Z1082,(R (R Z4967 u15 15) u79 79),Z1082,Z1082⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5773 u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2732 53),Z6606,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4101 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1219 96),Z5103,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2062 103),Z5970,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2927 57),Z6920,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4312,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 Z1404 27),Z5288,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2267,Z6210,Z2267,Z2267⟩,⟨Z3263,Z7205,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z849 65),Z4659,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1653 96),Z5556,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u128 Z2483 128),Z6402,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3534,(R Z7479 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3803,(R Z7791 u46 46),(R u68 Z170 68)⟩,⟨Z1116,(R (R Z4998 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1961,(R Z5796 u114 114),Z1961,Z1961⟩,⟨(R u117 Z2751 117),(R Z6674 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,Z4134,Z387,Z387⟩,⟨(R Z1282 u91 91),(R Z5150 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2123 121),Z6020,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z6978 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4496,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1479,Z5339,Z1479,Z1479⟩,⟨(R (R Z2316 u46 46) u61 61),Z6266,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3351,Z7254,Z3351,Z3351⟩⟩,⟨⟨(R Z915 u114 114),Z4698,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1735,(R Z5664 u106 106),Z1735,Z1735⟩,⟨(R u128 Z2500 128),Z6462,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3586,Z7533,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7638,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1808 103),Z5689,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2661 u116 116),Z6534,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z225,Z3875,Z225,Z225⟩,⟨Z1160,(R (R Z5031 u15 15) u79 79),Z1160,Z1160⟩,⟨(R u103 Z2011 103),(R Z5824 u114 114),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2817 53),Z6800,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4222,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1328,(R Z5182 u114 114),Z1328,Z1328⟩,⟨Z2210,Z6112,Z2210,Z2210⟩,⟨(R u121 Z3039 121),Z7077,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4585 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5397 u114 114),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6316,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3415,Z7414,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,Z7699,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4936 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1857 68),(R Z5756 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2684 52),Z6560,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4066 u15 15) u79 79),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1192,(R (R Z5051 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2045,(R Z5854 u114 114),Z2045,Z2045⟩,⟨(R Z2883 u64 64),Z6850,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4282,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1353 27),(R Z5270 u106 106),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2239,Z6174,Z2239,Z2239⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7159 u46 46),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4624,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1638 96),(R Z5526 u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2450 u79 79),Z6350,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3472,Z7448,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3763,Z7754,(R u4 Z155 4)⟩,⟨Z1093,(R (R Z4972 u15 15) u79 79),Z1093,Z1093⟩,⟨Z1924,(R (R Z5778 u106 106) u114 114),Z1924,Z1924⟩,⟨(R u117 Z2738 117),Z6620,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4106 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1228 96),Z5111,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2067,Z5982,Z2067,Z2067⟩,⟨(R u121 Z2931 121),Z6937,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4397 u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1432 96),Z5294,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2278,(R Z6218 u46 46),Z2278,Z2278⟩,⟨(R u128 Z3307 128),(R Z7223 u46 46),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z864,(R Z4674 u114 114),Z864,Z864⟩,⟨(R u65 Z1689 65),Z5562,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,Z6414,Z2487,Z2487⟩,⟨Z3546,Z7507,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3827,(R Z7812 u46 46),(R u68 Z174 68)⟩,⟨Z1121,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1121,Z1121⟩,⟨Z1966,(R Z5802 u114 114),Z1966,Z1966⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6690 u46 46),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4160,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1294,(R Z5156 u106 106),Z1294,Z1294⟩,⟨(R Z2131 u106 106),Z6042,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2999,(R Z6988 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z645,Z4502,Z645,Z645⟩,⟨Z1496,Z5362,Z1496,Z1496⟩,⟨Z2322,Z6276,Z2322,Z2322⟩,⟨Z3357,Z7269,Z3357,Z3357⟩⟩,⟨⟨Z940,Z4707,Z940,Z940⟩,⟨(R Z1760 u106 106),(R Z5668 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6474,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3595,Z7558,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,Z7582,(R u1 Z8 1)⟩,⟨(R Z967 u91 91),Z4726,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1787 u39 39),(R Z5674 u114 114),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6498,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3837,(R Z7837 u46 46),(R u1 Z186 1)⟩,⟨Z1127,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1127,Z1127⟩,⟨Z1971,Z5808,Z1971,Z1971⟩,⟨(R u53 Z2760 53),Z6721,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4175,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,Z5162,Z1305,Z1305⟩,⟨(R (R Z2159 u46 46) u58 58),Z6061,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3010 57),Z7017,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4556 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1505,(R Z5379 u106 106),Z1505,Z1505⟩,⟨Z2334,Z6301,Z2334,Z2334⟩,⟨Z3376,Z7284,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,Z7655,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R (R Z4921 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R Z5695 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u52 Z2668 52),Z6542,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z251,Z3880,Z251,Z251⟩,⟨Z1167,(R (R Z5037 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u103 Z2021 103),Z5831,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2836 117),Z6821,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4242,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,Z5191,Z1337,Z1337⟩,⟨Z2219,Z6129,Z2219,Z2219⟩,⟨(R (R Z3075 u58 58) u64 64),Z7120,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4599 u114 114),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u27 Z1566 27),(R Z5404 u114 114),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2413,Z6325,Z2413,Z2413⟩,⟨Z3424,Z7425,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3730,Z7720,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4944 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),(R (R Z5762 u106 106) u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),Z6581,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4086 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1208 u32 32),Z5072,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2055 u39 39),Z5867,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2901,(R Z6874 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z561 4),Z4294,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u27 Z1363 27),Z5277,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2245,Z6190,Z2245,Z2245⟩,⟨(R (R Z3232 u61 61) u64 64),Z7189,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z811,Z4636,Z811,Z811⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5545 u106 106) u114 114),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2472,Z6366,Z2472,Z2472⟩,⟨Z3493,Z7456,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,(R Z7763 u46 46),(R u68 Z163 68)⟩,⟨Z1103,(R (R Z4978 u15 15) u79 79),Z1103,Z1103⟩,⟨(R Z1946 u46 46),(R Z5785 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2743 117),Z6654,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4111 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5130,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 Z2086 57),Z5998,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),Z6952,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z618,Z4417,Z618,Z618⟩,⟨Z1447,Z5306,Z1447,Z1447⟩,⟨Z2293,Z6242,Z2293,Z2293⟩,⟨Z3317,Z7235,Z3317,Z3317⟩⟩,⟨⟨Z887,(R Z4683 u114 114),Z887,Z887⟩,⟨Z1718,Z5571,Z1718,Z1718⟩,⟨Z2493,(R Z6433 u46 46),Z2493,Z2493⟩,⟨Z3566,Z7517,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7599,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R Z4905 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1791 u39 39),Z5679,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2585 u58 58),Z6510,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u65 Z207 65),Z3859,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1135,Z1135⟩,⟨Z1975,Z5815,Z1975,Z1975⟩,⟨(R u117 Z2783 117),Z6759,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4186,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1313 u58 58),Z5167,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2190,Z6078,Z2190,Z2190⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7031 u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4566 u106 106) u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5384 u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2345,Z6306,Z2345,Z2345⟩,⟨Z3384,Z7334,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R Z7678 u46 46),(R u65 Z34 65)⟩,⟨(R Z1018 u116 116),(R (R Z4928 u15 15) u79 79),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5701,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u52 Z2674 52),Z6549,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u78 Z263 78),Z3884,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1177,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1177,Z1177⟩,⟨(R u103 Z2025 103),(R Z5839 u114 114),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6826,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z523,Z4251,Z523,Z523⟩,⟨(R u27 Z1342 27),Z5228,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2223,Z6138,Z2223,Z2223⟩,⟨(R u128 Z3091 128),Z7129,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u78 Z702 78),Z4606,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1583 96),Z5409,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u103 Z2432 103),Z6330,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3441,Z7435,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,Z7733,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4948 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),(R (R Z5768 u106 106) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2728 53),(R Z6588 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4092 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),(R Z5082 u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2059 103),Z5962,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2921 57),Z6910,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4309,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1396 27),Z5284,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2258,Z6200,Z2258,Z2258⟩,⟨(R Z3237 u61 61),Z7197,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4651 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5552,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R Z2479 u64 64),Z6382,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3527,(R Z7464 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3799,Z7784,(R u68 Z167 68)⟩,⟨Z1113,(R (R Z4995 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1954,Z5792,Z1954,Z1954⟩,⟨(R u117 Z2748 117),Z6662,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4119 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),Z5137,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z6010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2940 121),(R Z6967 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4488,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1471 u61 61),Z5333,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2308,Z6254,Z2308,Z2308⟩,⟨Z3331,Z7245,Z3331,Z3331⟩⟩,⟨⟨Z911,(R Z4692 u114 114),Z911,Z911⟩,⟨Z1726,Z5583,Z1726,Z1726⟩,⟨(R u128 Z2497 128),Z6453,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3577,Z7526,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7624,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R (R Z4912 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1802 103),Z5684,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2639,(R Z6518 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),Z3868,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R (R Z5028 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u103 Z2007 103),Z5820,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2807 53),(R Z6789 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z440,Z4198,Z440,Z440⟩,⟨Z1322,Z5177,Z1322,Z1322⟩,⟨Z2198,Z6090,Z2198,Z2198⟩,⟨(R u121 Z3028 121),Z7071,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4575 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1532 78),Z5390,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u78 Z2378 78),Z6312,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3390,Z7405,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3712,Z7692,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z4932 u15 15) u79 79),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1848 68),(R Z5753 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2679 52),(R Z6554 u46 46),(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z277,(R (R Z4054 u15 15) u79 79),Z277,Z277⟩,⟨Z1181,(R (R Z5047 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u103 Z2029 103),Z5849,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u52 Z2865 52),Z6839,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4274 u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u27 Z1348 27),Z5255,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨Z2236,(R Z6154 u46 46),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7140,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4618,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1635 96),Z5416,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2439,(R Z6336 u46 46),Z2439,Z2439⟩,⟨Z3469,Z7441,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3758,(R Z7744 u46 46),(R u4 Z152 4)⟩,⟨Z1087,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1087,Z1087⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5774 u106 106) u114 114),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2735 53),Z6610,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4102 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1222 96),(R Z5105 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2064 103),Z5972,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2928 57),Z6923,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4374,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1410,Z5291,Z1410,Z1410⟩,⟨Z2268,Z6212,Z2268,Z2268⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7212,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4660,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5558,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,Z6406,Z2484,Z2484⟩,⟨Z3538,Z7480,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,Z7803,(R u68 Z171 68)⟩,⟨Z1117,(R (R Z4999 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1962,Z5797,Z1962,Z1962⟩,⟨(R u117 Z2752 117),(R Z6676 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4135,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R (R Z5151 u106 106) u114 114),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6030,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z6979,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4498,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1487,(R Z5353 u106 106),Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),Z6270,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3352,Z7259,Z3352,Z3352⟩⟩,⟨⟨(R Z916 u114 114),Z4700,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1736,(R Z5665 u106 106),Z1736,Z1736⟩,⟨Z2502,Z6466,Z2502,Z2502⟩,⟨Z3589,(R Z7535 u46 46),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7639 u46 46),(R u65 Z25 65)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R Z4916 u15 15) u79 79),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1815,Z5690,Z1815,Z1815⟩,⟨(R Z2662 u116 116),Z6536,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z228,Z3876,Z228,Z228⟩,⟨Z1161,(R (R Z5032 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u103 Z2012 103),(R Z5825 u114 114),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2819 53),Z6801,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z466 u14 14),Z4226,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1330,Z5183,Z1330,Z1330⟩,⟨Z2212,Z6114,Z2212,Z2212⟩,⟨(R Z3050 u91 91),(R Z7078 u46 46),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4586 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5398,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2401,Z6317,Z2401,Z2401⟩,⟨Z3417,Z7417,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R Z7701 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4938 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R Z5757 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u52 Z2689 52),Z6570,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4068 u15 15) u79 79),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1203 u32 32),(R (R Z5053 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2046,(R Z5856 u114 114),Z2046,Z2046⟩,⟨(R u128 Z2893 128),(R Z6852 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4287,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u27 Z1355 27),(R (R Z5271 u106 106) u114 114),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2240,Z6176,Z2240,Z2240⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7163 u46 46),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4625 u114 114),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5528,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2454,Z6354,Z2454,Z2454⟩,⟨Z3475,(R Z7449 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,(R Z7755 u46 46),(R u4 Z158 4)⟩,⟨Z1098,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1098,Z1098⟩,⟨Z1928,(R Z5779 u106 106),Z1928,Z1928⟩,⟨(R u117 Z2739 117),Z6630,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4107 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1231,Z5112,Z1231,Z1231⟩,⟨Z2068,Z5986,Z2068,Z2068⟩,⟨(R u121 Z2932 121),Z6940,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4398 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1433 96),Z5297,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2289 u106 106),Z6222,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7224,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨Z873,(R Z4676 u114 114),Z873,Z873⟩,⟨(R u65 Z1694 65),Z5565,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2488 128),Z6418,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3547,Z7509,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z175,Z3829,Z7818,Z175⟩,⟨Z1123,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1123,Z1123⟩,⟨Z1967,(R Z5803 u114 114),Z1967,Z1967⟩,⟨(R u53 Z2756 53),(R Z6692 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4166 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z5157,Z1296,Z1296⟩,⟨Z2138,Z6046,Z2138,Z2138⟩,⟨(R u57 Z3000 57),Z6992,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4509,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1497,(R Z5373 u106 106),Z1497,Z1497⟩,⟨Z2325,(R Z6278 u46 46),Z2325,Z2325⟩,⟨Z3359,(R Z7274 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z944,Z4708,Z944,Z944⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5669 u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6478 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3596,Z7567,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R Z7584 u46 46),(R u1 Z9 1)⟩,⟨(R Z968 u91 91),Z4727,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1788 u39 39),Z5675,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u52 Z2572 52),Z6501,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u1 Z192 1),Z3840,(R Z7843 u46 46),(R u1 Z192 1)⟩,⟨Z1128,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1128,Z1128⟩,⟨Z1972,Z5810,Z1972,Z1972⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6725,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4178,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1310 u58 58),Z5164,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6062,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3011 57),(R Z7018 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4560 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u62 Z1507 62),(R Z5381 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2336,Z6302,Z2336,Z2336⟩,⟨Z3378,(R Z7287 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R Z7656 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R (R Z4923 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5697 u114 114),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u52 Z2669 52),Z6545,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R Z253 u14 14),Z3881,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1169,(R (R Z5038 u15 15) u79 79),Z1169,Z1169⟩,⟨(R u103 Z2022 103),Z5832,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2843 117),Z6823,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,Z4244,Z493,Z493⟩,⟨Z1338,Z5194,Z1338,Z1338⟩,⟨Z2220,Z6130,Z2220,Z2220⟩,⟨(R u128 Z3084 128),Z7122,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4600 u114 114),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1568,(R Z5405 u114 114),Z1568,Z1568⟩,⟨(R (R Z2426 u15 15) u39 39),Z6326,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3425,Z7428,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,(R Z7723 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4945 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1891 53),(R Z5764 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2724 53),Z6582,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z334,(R (R Z4087 u15 15) u79 79),Z334,Z334⟩,⟨Z1209,Z5076,Z1209,Z1209⟩,⟨Z2056,Z5914,Z2056,Z2056⟩,⟨(R u128 Z2905 128),Z6875,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4295,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u27 Z1365 27),Z5278,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2248,Z6193,Z2248,Z2248⟩,⟨(R (R Z3233 u61 61) u64 64),Z7191,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4638,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5547 u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6370,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3495,(R Z7457 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,Z7770,(R u68 Z164 68)⟩,⟨Z1104,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1104,Z1104⟩,⟨(R Z1948 u46 46),(R Z5787 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2744 117),Z6656,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4112 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5131,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u57 Z2089 57),Z6002,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),Z6961,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z619,Z4418,Z619,Z619⟩,⟨Z1450,Z5309,Z1450,Z1450⟩,⟨(R Z2294 u106 106),Z6246,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3319,Z7242,Z3319,Z3319⟩⟩,⟨⟨Z888,(R Z4689 u114 114),Z888,Z888⟩,⟨Z1720,(R Z5572 u114 114),Z1720,Z1720⟩,⟨(R u128 Z2494 128),(R Z6434 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3568,(R Z7518 u46 46),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7601 u46 46),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z4907 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1792 103),Z5680,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2613,Z6512,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3860,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,(R (R Z5024 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1976,(R Z5817 u114 114),Z1976,Z1976⟩,⟨(R u117 Z2789 117),Z6761,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4187,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1314 u58 58),Z5168,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2194,Z6081,Z2194,Z2194⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7038,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4572 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1527 96),Z5386,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2346,Z6308,Z2346,Z2346⟩,⟨Z3385,(R Z7392 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3696,Z7679,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R Z4929 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z5702,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u52 Z2675 52),Z6550,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u78 Z268 78),Z3885,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1178,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1178,Z1178⟩,⟨(R u103 Z2026 103),(R Z5842 u114 114),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2847 117),Z6831,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4252,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u27 Z1344 27),Z5231,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2224,Z6146,Z2224,Z2224⟩,⟨(R u128 Z3097 128),Z7131,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u78 Z703 78),Z4608,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1588 96),Z5411,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2433,Z6332,Z2433,Z2433⟩,⟨Z3443,Z7438,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,Z7735,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,(R (R Z4949 u15 15) u79 79),Z1070,Z1070⟩,⟨(R u117 Z1907 117),(R Z5769 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),Z6592,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4094 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),Z5083,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2060 103),Z5966,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2922 57),Z6914,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4310,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u27 Z1398 27),Z5285,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2264,Z6202,Z2264,Z2264⟩,⟨(R u128 Z3245 128),(R Z7198 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4652 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5553 u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6386 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3530,(R Z7470 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3800,(R Z7787 u46 46),(R u68 Z168 68)⟩,⟨Z1114,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1114,Z1114⟩,⟨Z1957,Z5793,Z1957,Z1957⟩,⟨(R u117 Z2749 117),Z6664,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4120 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R Z5148 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),(R Z6014 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2941 121),Z6972,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4491 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1472 u61 61),(R Z5334 u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2310,Z6258,Z2310,Z2310⟩,⟨Z3337,Z7250,Z3337,Z3337⟩⟩,⟨⟨(R Z913 u114 114),Z4694,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1729,Z5585,Z1729,Z1729⟩,⟨Z2498,Z6454,Z2498,Z2498⟩,⟨Z3583,(R Z7527 u46 46),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7627 u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R (R Z4913 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1803 103),(R Z5687 u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2658,Z6522,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z218 65),Z3873,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R (R Z5029 u15 15) u79 79),Z1156,Z1156⟩,⟨(R u103 Z2008 103),Z5822,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2808 53),Z6790,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z456,(R Z4214 u106 106),Z456,Z456⟩,⟨Z1325,(R Z5178 u114 114),Z1325,Z1325⟩,⟨Z2206,Z6102,Z2206,Z2206⟩,⟨(R u121 Z3036 121),Z7073,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4579 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1534 78),Z5393,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u78 Z2383 78),Z6313,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3412,(R Z7407 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3713,(R Z7693 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4933 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),(R Z5754 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2680 52),Z6557,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z281,(R (R Z4056 u15 15) u79 79),Z281,Z281⟩,⟨Z1182,(R (R Z5048 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2030,Z5851,Z2030,Z2030⟩,⟨(R u52 Z2866 52),Z6842,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z546,Z4278,Z546,Z546⟩,⟨(R u27 Z1349 27),Z5257,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2237,Z6160,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7141 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4619,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5522 u106 106),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u103 Z2441 103),Z6338,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3470,Z7444,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3759,Z7749,(R u4 Z153 4)⟩,⟨Z1088,(R (R Z4970 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u117 Z1914 117),(R (R Z5775 u106 106) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6614 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4104 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1223 96),Z5106,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2065 103),Z5974,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6933,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4382 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),(R Z5292 u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,Z6213,Z2274,Z2274⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7220,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4670,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),Z5559,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z6409,Z2485,Z2485⟩,⟨Z3540,(R Z7483 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3823,(R Z7804 u46 46),(R u68 Z172 68)⟩,⟨Z1118,(R (R Z5001 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1963,Z5798,Z1963,Z1963⟩,⟨Z2753,Z6678,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z392 1),(R Z4150 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1291,(R Z5153 u106 106),Z1291,Z1291⟩,⟨(R u121 Z2126 121),Z6034,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),Z6985,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4499,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1490,Z5354,Z1490,Z1490⟩,⟨(R (R Z2319 u46 46) u61 61),Z6272,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3353,(R Z7261 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z917,Z4705,Z917,Z917⟩,⟨Z1738,(R (R Z5666 u106 106) u114 114),Z1738,Z1738⟩,⟨Z2507,Z6470,Z2507,Z2507⟩,⟨Z3591,(R Z7553 u46 46),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,Z7643,(R u65 Z26 65)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z4917 u15 15) u79 79),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1818,Z5692,Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z6537,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z244,Z3877,Z244,Z244⟩,⟨Z1163,(R (R Z5033 u15 15) u79 79),Z1163,Z1163⟩,⟨(R u103 Z2013 103),(R Z5827 u114 114),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2821 53),Z6803,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z467 78),Z4228,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1331,Z5184,Z1331,Z1331⟩,⟨Z2213,Z6118,Z2213,Z2213⟩,⟨Z3052,Z7087,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z695 78),(R Z4587 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1543 78),Z5399,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2402,Z6318,Z2402,Z2402⟩,⟨Z3418,Z7418,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3726,(R Z7708 u46 46),Z88⟩,⟨(R u117 Z1056 117),(R (R Z4940 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),(R Z5758 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u52 Z2690 52),Z6574,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R (R Z4076 u15 15) u79 79),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1205,(R (R Z5055 u15 15) u79 79),Z1205,Z1205⟩,⟨Z2050,(R Z5859 u114 114),Z2050,Z2050⟩,⟨(R u128 Z2894 128),Z6858,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4290 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u27 Z1358 27),(R Z5273 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7164,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4627 u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5529,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2459,Z6358,Z2459,Z2459⟩,⟨Z3477,Z7450,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,Z7756,(R u68 Z160 68)⟩,⟨Z1099,(R (R Z4974 u15 15) u79 79),Z1099,Z1099⟩,⟨Z1931,(R Z5780 u106 106),Z1931,Z1931⟩,⟨(R u117 Z2740 117),Z6634,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4108 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,Z5114,Z1235,Z1235⟩,⟨Z2072,Z5989,Z2072,Z2072⟩,⟨(R u121 Z2933 121),Z6941,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4399 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1438 96),(R Z5298 u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2290 u106 106),Z6224,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7227,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨Z879,(R Z4678 u114 114),Z879,Z879⟩,⟨(R u65 Z1700 65),(R Z5566 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z6422,Z2489,Z2489⟩,⟨Z3548,Z7512,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3830,Z7824,(R u1 Z176 1)⟩,⟨Z1124,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1124,Z1124⟩,⟨Z1968,(R Z5804 u114 114),Z1968,Z1968⟩,⟨(R u53 Z2757 53),Z6716,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4167 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1299,Z5158,Z1299,Z1299⟩,⟨Z2140,Z6050,Z2140,Z2140⟩,⟨(R u57 Z3001 57),Z6996,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4510,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1498,(R Z5375 u106 106),Z1498,Z1498⟩,⟨Z2326,Z6284,Z2326,Z2326⟩,⟨Z3372,Z7275,Z3372,Z3372⟩⟩,⟨⟨Z956,Z4718,Z956,Z956⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5671 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6484,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3599,Z7568,Z3599,Z3599⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33024 ok33024)
