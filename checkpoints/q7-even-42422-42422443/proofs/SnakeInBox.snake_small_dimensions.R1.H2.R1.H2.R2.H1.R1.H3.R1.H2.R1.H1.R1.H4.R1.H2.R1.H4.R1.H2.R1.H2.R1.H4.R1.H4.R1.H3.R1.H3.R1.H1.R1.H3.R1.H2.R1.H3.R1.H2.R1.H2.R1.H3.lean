import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s23423 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135032459349426276) (lf 90117) (lf 90117)) (node (lf 12685025421) (lf 8053768270) (lf 12685025421) (lf 12685025421)) (node (lf 12618104419557713788950) (lf 990888684574605326) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3547567)) (node (node (lf 13624369291) (lf 131948912164892) (lf 13624369291) (lf 13624369291)) (node (lf 103916265447589) (lf 8456699990) (lf 103916265447589) (lf 103916265447589)) (node (lf 1892455) (lf 1153022671488221232) (lf 1892455) (lf 1892455)) (lf 3424579)) (node (node (lf 10256777027746147745798) (lf 95665565384750) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228259873) (lf 1022425976996937748) (lf 4228259873) (lf 4228259873)) (lf 16980517101) (lf 3359091)) (node (node (lf 1318945) (lf 102260353433658) (lf 1318945) (lf 1318945)) (node (lf 6107537483) (lf 140749300326448) (lf 6107537483) (lf 6107537483)) (lf 2007157) (lf 918829990421299246))) (node (node (node (lf 106501) (lf 138547391611004) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169870) (lf 138546787582030) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1558312547386998810) (lf 990888684977258516) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3178773)) (node (node (lf 2214731791) (lf 8053768220) (lf 2214731791) (lf 2214731791)) (node (lf 12416508055) (lf 1035953266674679908) (lf 12416508055) (lf 12416508055)) (node (lf 57731273498665) (lf 1044938479991849016) (lf 57731273498665) (lf 57731273498665)) (lf 3457359)) (node (node (lf 5973155865) (lf 1135002772065714222) (lf 5973155865) (lf 5973155865)) (node (lf 55531042054213) (lf 1022405086678351898) (lf 55531042054213) (lf 55531042054213)) (lf 7449927727) (lf 3391869)) (node (node (lf 10773348927599102173188) (lf 102262635184186) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 114912724082885) (lf 127558584074344) (lf 114912724082885) (lf 114912724082885)) (lf 8121147495) (lf 1135006071070359604))) (node (node (node (lf 1630343) (lf 837768490630152220) (lf 1630343) (lf 1630343)) (node (lf 7583703087) (lf 1035953265466703956) (lf 7583703087) (lf 7583703087)) (node (lf 17248788697) (lf 846773497035620374) (lf 17248788697) (lf 17248788697)) (lf 3244321)) (node (node (lf 14027071633) (lf 1135033558256893980) (lf 14027071633) (lf 14027071633)) (node (lf 8120639513) (lf 1022399588180606988) (lf 8120639513) (lf 8120639513)) (node (lf 1080992019110232232) (lf 1153049060707205182) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3277145)) (node (node (lf 50031738707979) (lf 98962087002164) (lf 50031738707979) (lf 50031738707979)) (node (lf 56630687948871) (lf 124807187529760) (lf 56630687948871) (lf 56630687948871)) (lf 132507191877809) (lf 98964972404764)) (node (node (lf 2751782949) (lf 1135019264605536332) (lf 2751782949) (lf 2751782949)) (node (lf 100949364581849158054887438) (lf 1044959922079203408) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1007675) (lf 112159112495180))) (node (node (node (lf 1253521) (lf 1080966172666970140) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 126450683035734) (lf 12550840499) (lf 12550840499)) (node (lf 1876069) (lf 1153025968949411872) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 918829987535618094) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021045) (lf 1022405085873045518) (lf 139100906021045) (lf 139100906021045)) (lf 1941707) (lf 3359079)) (node (node (lf 10805764239) (lf 98964503199796) (lf 10805764239) (lf 10805764239)) (node (lf 5973352521) (lf 1022413883576811558) (lf 5973352521) (lf 5973352521)) (lf 974899) (lf 126452897726492)) (node (node (lf 15637749925) (lf 1026932873280389196) (lf 15637749925) (lf 15637749925)) (node (lf 5839167571) (lf 8559955859918876213260) (lf 5839167571) (lf 5839167571)) (lf 9445872513900345131196) (lf 125353251864662)))) (node (node (node (node (lf 548899) (lf 126452763656294) (lf 548899) (lf 548899)) (node (lf 1062952877965000868) (lf 131948912263246) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 66526426882133) (lf 990896381156114446) (lf 66526426882133) (lf 66526426882133)) (lf 3227913)) (node (node (lf 81000833945388945089052676) (lf 5772050460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702591025317) (lf 125352379449434) (lf 134702591025317) (lf 134702591025317)) (node (lf 108203214782563297027211302) (lf 936852088397889584) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260741)) (node (node (lf 1253527) (lf 1080959575597465646) (lf 1253527) (lf 1253527)) (node (lf 175926021586976) (lf 124809334915092) (lf 175926021586976) (lf 175926021586976)) (lf 15906676941) (lf 3506547)) (node (node (lf 1319065) (lf 102262635135034) (lf 1319065) (lf 1319065)) (node (lf 6107521035) (lf 972878681226281016) (lf 6107521035) (lf 6107521035)) (lf 8121131061) (lf 1080959577006932014))) (node (node (node (lf 1155205) (lf 837765192095219740) (lf 1155205) (lf 1155205)) (node (lf 97318524477583) (lf 125351037157460) (lf 97318524477583) (lf 97318524477583)) (node (lf 16913244364) (lf 1153022669609173012) (lf 16913244364) (lf 16913244364)) (lf 3326229)) (node (node (lf 5435957261) (lf 126450683035676) (lf 5435957261) (lf 5435957261)) (node (lf 16577454247) (lf 125352782266468) (lf 16577454247) (lf 16577454247)) (node (lf 66528037642341) (lf 1153029269094957112) (lf 66528037642341) (lf 66528037642341)) (lf 3260753)) (node (node (lf 14563877015) (lf 8855355988668131672116) (lf 14563877015) (lf 14563877015)) (node (lf 97926681115941660810297348) (lf 1022418280818081818) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175194343) (lf 3506557)) (node (node (lf 8412526037914533249156) (lf 1026922978078392378) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121510062301325) (lf 140752723623998) (lf 121510062301325) (lf 121510062301325)) (lf 7986798679) (lf 98965107228724))) (node (node (node (lf 335889) (lf 98962086723612) (lf 335889) (lf 335889)) (node (lf 11879702697) (lf 125352782102612) (lf 11879702697) (lf 11879702697)) (node (lf 17248788641) (lf 990888685379911706) (lf 17248788641) (lf 17248788641)) (lf 3227941)) (node (node (lf 1812111379) (lf 131949851967516) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 1022408384273760268) (lf 1531963) (lf 1531963)) (lf 1007725) (lf 3440987)) (node (node (lf 18143888236565) (lf 98964502921268) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 124809335013408) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9445818464107210014928) (lf 9060335644)) (node (node (lf 3288670245) (lf 1026932871938080844) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434573) (lf 1044959922616074328) (lf 62127843434573) (lf 62127843434573)) (lf 1711436586065756268) (lf 8926167118))) (node (node (node (lf 1646745) (lf 112155421147164) (lf 1646745) (lf 1646745)) (node (lf 1466515) (lf 8456454230) (lf 1466515) (lf 1466515)) (node (lf 107598678076773038304280644) (lf 846773497975144484) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391803)) (node (node (lf 46732801187861) (lf 95663283617838) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 1022431474152505358) (lf 1564735) (lf 1564735)) (lf 1958059) (lf 3342697)) (node (node (lf 1319055) (lf 918836584605384762) (lf 1319055) (lf 1319055)) (node (lf 14027399367) (lf 1022435873809694758) (lf 14027399367) (lf 14027399367)) (lf 111830139851395718072385586) (lf 8926461980)) (node (node (lf 1400875) (lf 9298239989218691383372) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 990893082486964236) (lf 6107586579) (lf 6107586579)) (lf 14093884496544902529086) (lf 8456421381)))) (node (node (node (node (lf 1204359) (lf 126452763705446) (lf 1204359) (lf 1204359)) (node (lf 1062952877964951692) (lf 125352379449422) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 66526426865689) (lf 1153040261392826382) (lf 66526426865689) (lf 66526426865689)) (lf 3178765)) (node (node (lf 1171471) (lf 131948912214044) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 1135033558256894042) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 128108608413863) (lf 140750106263600) (lf 128108608413863) (lf 128108608413863)) (lf 3260743)) (node (node (lf 2214797335) (lf 1026916380605972526) (lf 2214797335) (lf 2214797335)) (node (lf 13356277955) (lf 1022405086409916438) (lf 13356277955) (lf 13356277955)) (lf 1941709) (lf 3408249)) (node (node (lf 11208532131) (lf 1035930175722405946) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 124809335210040) (lf 1679437) (lf 1679437)) (lf 7852564565) (lf 837768495663366196))) (node (node (node (lf 1105927) (lf 95663283355676) (lf 1105927) (lf 1105927)) (node (lf 7010555477762724118670) (lf 138546787303508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1810593) (lf 140750106034196) (lf 1810593) (lf 1810593)) (lf 3277079)) (node (node (lf 9731956877) (lf 8456454172) (lf 9731956877) (lf 9731956877)) (node (lf 1107989974287270038) (lf 126452293894246) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66528037642313) (lf 1044949475376562256) (lf 66528037642313) (lf 66528037642313)) (lf 3490133)) (node (node (lf 12416458905) (lf 98962086936628) (lf 12416458905) (lf 12416458905)) (node (lf 918844288368394372) (lf 124809334964250) (lf 918844288368394372) (lf 918844288368394372)) (lf 62129856913489) (lf 3408255)) (node (node (lf 10847144904496058220550) (lf 1080966173606936634) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707800064226900869260) (lf 140752723673156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 66527500640313) (lf 102263507550266))) (node (node (node (lf 79791760605869320014184452) (lf 98964099989532) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1080961229026295952) (lf 126452293746772) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1153042465383121056) (lf 990888685782564896) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3211559)) (node (node (lf 10403094675) (lf 810743596478529582) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 1022425976460066828) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 909387) (lf 3318163)) (node (node (lf 1279039888305635348) (lf 98964100300852) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 126457193447558) (lf 1022413883442593828) (lf 126457193447558) (lf 126457193447558)) (lf 9445818464106941382832) (lf 9060384796)) (node (node (lf 7046832169) (lf 112158642438220) (lf 7046832169) (lf 7046832169)) (node (lf 12396576851988690042896) (lf 17181728988) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1711436586065756268) (lf 8926216276))) (node (node (node (lf 1006739467) (lf 1080976068271767580) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 125352782102614) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705812644037) (lf 990888686185218086) (lf 134705812644037) (lf 134705812644037)) (lf 3522875)) (node (node (lf 83418980840616371656237060) (lf 95665967972398) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823216705583) (lf 140752723230734) (lf 69823216705583) (lf 69823216705583)) (lf 9224444023323630321834) (lf 3506539)) (node (node (lf 12819062927) (lf 102260353384506) (lf 12819062927) (lf 12819062927)) (node (lf 14564270277) (lf 1022418282294476848) (lf 14564270277) (lf 14564270277)) (lf 2007251) (lf 138546786828295)) (node (node (lf 1433771) (lf 5772050510) (lf 1433771) (lf 1433771)) (node (lf 48933972254741) (lf 1153002877996924942) (lf 48933972254741) (lf 48933972254741)) (lf 17249050865) (lf 131950321729626)))) (node (node (node (node (lf 1335443) (lf 138547391594616) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 126452293746766) (lf 34637904994319) (lf 34637904994319)) (node (lf 12691900403601361141784) (lf 990874391325884436) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3162383)) (node (node (lf 11745222795) (lf 6040502300) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 131949851967578) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1908841) (lf 1153040263674527792) (lf 1908841) (lf 1908841)) (lf 3457357)) (node (node (lf 3825410069) (lf 9298239972726016966702) (lf 3825410069) (lf 3825410069)) (node (lf 14161600707) (lf 1022431474689376278) (lf 14161600707) (lf 14161600707)) (lf 7584211023) (lf 3539321)) (node (node (lf 55528894308389) (lf 102263037804602) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124497688531386436) (lf 140752723574840) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16980549813) (lf 1026919680013271092))) (node (node (node (lf 581639) (lf 1080959575597105180) (lf 581639) (lf 581639)) (node (lf 8781505959233624260750) (lf 131948912263252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2105553) (lf 1153029266679037972) (lf 2105553) (lf 2105553)) (lf 3490077)) (node (node (lf 10805715085) (lf 1135032458745249820) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 1135039055949430896) (lf 1515577) (lf 1515577)) (node (lf 1080992019110461640) (lf 140753059151976) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473751)) (node (node (lf 32437539397651) (lf 98962086985780) (lf 32437539397651) (lf 32437539397651)) (node (lf 1026932878649892996) (lf 1022407286104293408) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 13577312605488510992432) (lf 3539327)) (node (node (lf 15503515811) (lf 112155958034508) (lf 15503515811) (lf 15503515811)) (node (lf 44535523139655) (lf 1044959921408114758) (lf 44535523139655) (lf 44535523139655)) (lf 13872496542763149099064) (lf 1135009369605242938))) (node (node (node (lf 1187973) (lf 102260219002908) (lf 1187973) (lf 1187973)) (node (lf 3557187603) (lf 138546787582036) (lf 3557187603) (lf 3557187603)) (node (lf 1876195) (lf 882808891795603488) (lf 1876195) (lf 1876195)) (lf 3457327)) (node (node (lf 12013723795) (lf 837765194242801710) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 1044959917515800588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 614443) (lf 3424613)) (node (node (lf 10805797015) (lf 1026919679140855860) (lf 10805797015) (lf 10805797015)) (node (lf 5973286983) (lf 1022435873675477028) (lf 5973286983) (lf 5973286983)) (lf 958547) (lf 6040027143)) (node (node (lf 12416524455) (lf 1035940071327088716) (lf 12416524455) (lf 12416524455)) (node (lf 16174948557) (lf 1152999579327774732) (lf 16174948557) (lf 16174948557)) (lf 141304224653533) (lf 8926462036))) (node (node (node (lf 9597722763) (lf 5772001308) (lf 9597722763) (lf 9597722763)) (node (lf 11363716797751741530132) (lf 126452293746774) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9003074085041039229124) (lf 1153025969352065062) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408193)) (node (node (lf 98966046916740) (lf 1135002771931168814) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819325103) (lf 1022408384810631188) (lf 12819325103) (lf 12819325103)) (lf 8389501029) (lf 3408241)) (node (node (lf 1237135) (lf 1080966172667134010) (lf 1237135) (lf 1237135)) (node (lf 15638143177) (lf 120958091026480) (lf 15638143177) (lf 15638143177)) (lf 2056419) (lf 8455946247)) (node (node (lf 12550758539) (lf 138546787287118) (lf 12550758539) (lf 12550758539)) (node (lf 12544308434414017740820) (lf 1153011674090078222) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260675) (lf 8456454151))))) (node (node (node (node (node (lf 90119) (lf 125353252077668) (lf 90119) (lf 90119)) (node (lf 12684927117) (lf 138546787303502) (lf 12684927117) (lf 12684927117)) (node (lf 103367511405016791359471638) (lf 1153018271159943182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3383707)) (node (node (lf 7453250302387237781643) (lf 8053702684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 138546921832534) (lf 103916265447573) (lf 103916265447573)) (node (lf 57731273252903) (lf 855787295105073200) (lf 57731273252903) (lf 57731273252903)) (lf 3178821)) (node (node (lf 1252047977019793414) (lf 1135002771931185198) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 3825606689) (lf 1022431474555158548) (lf 3825606689) (lf 3825606689)) (lf 16175177933) (lf 3391859)) (node (node (lf 2214830105) (lf 102260621869114) (lf 2214830105) (lf 2214830105)) (node (lf 5302214723) (lf 140752723509296) (lf 5302214723) (lf 5302214723)) (lf 8389599349) (lf 95666437734446))) (node (node (node (lf 172037) (lf 138546921832455) (lf 172037) (lf 172037)) (node (lf 91277957943849737030778894) (lf 8456699982) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12765696388194831515674) (lf 7969822183543728963604) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195157)) (node (node (lf 5435957263) (lf 138546787303452) (lf 5435957263) (lf 5435957263)) (node (lf 16577405095) (lf 1035953267077333092) (lf 16577405095) (lf 16577405095)) (node (lf 66528037642343) (lf 140750106329144) (lf 66528037642343) (lf 66528037642343)) (lf 3178833)) (node (node (lf 10268893333) (lf 837768491972378676) (lf 10268893333) (lf 10268893333)) (node (lf 55531042086981) (lf 1022407285701640218) (lf 55531042086981) (lf 55531042086981)) (lf 8523735119) (lf 3416479)) (node (node (lf 12148088997) (lf 1135009369000984634) (lf 12148088997) (lf 12148088997)) (node (lf 112713566560397) (lf 17181409379) (lf 112713566560397) (lf 112713566560397)) (lf 8121147479) (lf 98964502642693))) (node (node (node (lf 139271) (lf 98961281417244) (lf 139271) (lf 139271)) (node (lf 7583703081) (lf 1080989262411497556) (lf 7583703081) (lf 7583703081)) (node (lf 14832836769) (lf 990888685111476246) (lf 14832836769) (lf 14832836769)) (lf 3277089)) (node (node (lf 14027202705) (lf 126452293746716) (lf 14027202705) (lf 14027202705)) (node (lf 12416622761) (lf 1022401787203895308) (lf 12416622761) (lf 12416622761)) (node (lf 1080992018976014504) (lf 140752253911108) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342681)) (node (node (lf 12550627475) (lf 1080962874132316212) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 1022425977802244128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507057660081) (lf 98965106622492)) (node (node (lf 3288670247) (lf 112158642389068) (lf 3288670247) (lf 3288670247)) (node (lf 12322920481182758551566) (lf 140752723771472) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2072827) (lf 112158642372613))) (node (node (node (lf 1384593) (lf 102262634922012) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 131948912263254) (lf 12148170899) (lf 12148170899)) (node (lf 59930430971941) (lf 990899680899006496) (lf 59930430971941) (lf 59930430971941)) (lf 3473717)) (node (node (lf 1220629) (lf 9298077843139431333934) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 1022407284896333838) (lf 16980091067) (lf 16980091067)) (lf 1941675) (lf 3408231)) (node (node (lf 12819112087) (lf 1135006070600597556) (lf 12819112087) (lf 12819112087)) (node (lf 7047094345) (lf 1022418281623388198) (lf 7047094345) (lf 7047094345)) (lf 811091) (lf 131948911755269)) (node (node (lf 12416589993) (lf 1026932873683042380) (lf 12416589993) (lf 12416589993)) (node (lf 6107603027) (lf 1153002877862707212) (lf 6107603027) (lf 6107603027)) (lf 9445872513899808129212) (lf 8053768197)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135033558256893957) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280492531852) (lf 8053801038) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 66526426882121) (lf 1153025967741452302) (lf 66526426882121) (lf 66526426882121)) (lf 3260681)) (node (node (lf 9887797105876965343236) (lf 6040485916) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702591025301) (lf 1135032458745249882) (lf 134702591025301) (lf 134702591025301)) (node (lf 131407277777063) (lf 972880885416919088) (lf 131407277777063) (lf 131407277777063)) (lf 3293509)) (node (node (lf 1237139) (lf 95665565417518) (lf 1237139) (lf 1237139)) (node (lf 175925618933792) (lf 1044959918052671508) (lf 175925618933792) (lf 175925618933792)) (lf 1941733) (lf 3539315)) (node (node (lf 1319057) (lf 1135009369000935482) (lf 1319057) (lf 1319057)) (node (lf 13758980291) (lf 1022435875017654328) (lf 13758980291) (lf 13758980291)) (lf 8389566565) (lf 95666438078510))) (node (node (node (lf 1220741) (lf 918829986595848220) (lf 1220741) (lf 1220741)) (node (lf 131403519221927) (lf 126450683002964) (lf 131403519221927) (lf 131403519221927)) (node (lf 1810649) (lf 882808890990297108) (lf 1810649) (lf 1810649)) (lf 3162391)) (node (node (lf 3288604689) (lf 131948912263196) (lf 3288604689) (lf 3288604689)) (node (lf 16577257623) (lf 1135032458879664228) (lf 16577257623) (lf 16577257623)) (node (lf 62129454227529) (lf 1044956072177893432) (lf 62129454227529) (lf 62129454227529)) (lf 3342673)) (node (node (lf 10805780629) (lf 918833288486420532) (lf 10805780629) (lf 10805780629)) (node (lf 97926681115943860034904068) (lf 1022425977399590938) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16175194287) (lf 3539325)) (node (node (lf 1368103) (lf 1035930177333149754) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 1022435875822960708) (lf 121509793800333) (lf 121509793800333)) (lf 2023655) (lf 918836587491065914))) (node (node (node (lf 598033) (lf 1026919677798285340) (lf 598033) (lf 598033)) (node (lf 16174686383) (lf 1080990361923141716) (lf 16174686383) (lf 16174686383)) (node (lf 14564335777) (lf 990893083426488346) (lf 14564335777) (lf 14564335777)) (lf 3260709)) (node (node (lf 1812127763) (lf 138546787581980) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 1022413881831981068) (lf 32439015923739) (lf 32439015923739)) (lf 893003) (lf 3473755)) (node (node (lf 18143888236557) (lf 1026919677798596660) (lf 18143888236557) (lf 18143888236557)) (node (lf 109964519030918) (lf 1044959918857977888) (lf 109964519030918) (lf 109964519030918)) (lf 9445818464107210014896) (lf 5637373957)) (node (node (lf 3825541157) (lf 1035940071327039564) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434569) (lf 140751984681048) (lf 62127843434569) (lf 62127843434569)) (lf 1711436586065756268) (lf 8926462030))) (node (node (node (lf 1646761) (lf 112155823800348) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 1035953265466703958) (lf 12550824083) (lf 12550824083)) (node (lf 107598678076773038304280612) (lf 1153022670682914852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440955)) (node (node (lf 83417800140907063963435012) (lf 95663552053294) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228341807) (lf 1022435872199081998) (lf 4228341807) (lf 4228341807)) (lf 1859787) (lf 3359083)) (node (node (lf 10403111055) (lf 9298077849736501100602) (lf 10403111055) (lf 10403111055)) (node (lf 14564270279) (lf 124809335062566) (lf 14564270279) (lf 14564270279)) (lf 2023669) (lf 9060679708)) (node (node (lf 3959808043) (lf 1080976069211586636) (lf 3959808043) (lf 3959808043)) (node (lf 48933972369477) (lf 1044938477039058956) (lf 48933972369477) (lf 48933972369477)) (lf 1720444884832141374) (lf 8926511190)))) (node (node (node (node (lf 1335431) (lf 126452293746695) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1135032458745249870) (lf 1433647) (lf 1433647)) (node (lf 12691760790363645214744) (lf 140752253468686) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195149)) (node (node (lf 43433863553039) (lf 8053751836) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857885867424759972) (lf 126452293746778) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076870068535266394310) (lf 990896383437815856) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663)) (node (node (lf 3825410071) (lf 1026916381008625710) (lf 3825410071) (lf 3825410071)) (node (lf 13624713411) (lf 1022407285433204758) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 3424633)) (node (node (lf 12013838499) (lf 1080966172667199546) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 120958628094008) (lf 44535388921925) (lf 44535388921925)) (lf 7852564533) (lf 918833288956182580))) (node (node (node (lf 122887) (lf 95663551791132) (lf 122887) (lf 122887)) (node (lf 8781505959783715651750) (lf 8456421460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777873) (lf 990896381558767636) (lf 1777873) (lf 1777873)) (lf 3293463)) (node (node (lf 10805715087) (lf 1035953265466703900) (lf 10805715087) (lf 10805715087)) (node (lf 1107986675349635222) (lf 1135033558391292006) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 108807751456828358694338600) (lf 1044953873423073368) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539285)) (node (node (lf 14563942553) (lf 98964100202548) (lf 14563942553) (lf 14563942553)) (node (lf 8412634141899923931268) (lf 138003474497562) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129722695761) (lf 3441023)) (node (node (lf 10847144907794660253702) (lf 1135009369001230394) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8707854109071898132620) (lf 1022431477910601798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13872496543863466164312) (lf 1026922978548154426))) (node (node (node (lf 1253511) (lf 98964502642716) (lf 1253511) (lf 1253511)) (node (lf 1466419) (lf 131949449314388) (lf 1466419) (lf 1466419)) (node (lf 827491) (lf 1153018272367902752) (lf 827491) (lf 827491)) (lf 3260711)) (node (node (lf 12013707411) (lf 8855247898978539700270) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 1022431474018287628) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 909355) (lf 3514795)) (node (node (lf 1279039888305635340) (lf 1135006070466101300) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1646665) (lf 1022418281489170468) (lf 1646665) (lf 1646665)) (lf 9445818463007429755056) (lf 9060401180)) (node (node (lf 7046897705) (lf 112156226535500) (lf 7046897705) (lf 7046897705)) (node (lf 101553901283135817486237712) (lf 17181925596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141304224719085) (lf 125353251864660))) (node (node (node (lf 1812045835) (lf 112158239719452) (lf 1812045835) (lf 1812045835)) (node (lf 29140480991253) (lf 1080990361923141718) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705812644005) (lf 1153018272770555942) (lf 134705812644005) (lf 134705812644005)) (lf 3309887)) (node (node (lf 810731505810817156) (lf 95663283666990) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1432213954964701230) (lf 1022401787740766228) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 7584194661) (lf 3539307)) (node (node (lf 1269903) (lf 102260621819962) (lf 1269903) (lf 1269903)) (node (lf 15638012101) (lf 124807187660848) (lf 15638012101) (lf 15638012101)) (lf 2007219) (lf 138547525812252)) (node (node (lf 1532075) (lf 6040485966) (lf 1532075) (lf 1532075)) (node (lf 12544308436063486623812) (lf 1153003977508569102) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17249042672) (lf 8926462042)))) (node (node (node (node (lf 1597587) (lf 8456699909) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 131949449314382) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564262040) (lf 990879888884105236) (lf 14564262040) (lf 14564262040)) (lf 3211535)) (node (node (lf 783705509597364358) (lf 125351037157404) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 138546787582042) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62129454243941) (lf 1044956071641022512) (lf 62129454243941) (lf 62129454243941)) (lf 3490125)) (node (node (lf 5972893717) (lf 1080959576537169966) (lf 5972893717) (lf 5972893717)) (node (lf 8338874188302428700867) (lf 1022435872735952918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584210991) (lf 3187075)) (node (node (lf 10773132748219717271556) (lf 1026922976333479994) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 100344827885064449117683724) (lf 124808529936464) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443547829) (lf 1035926879268028468))) (node (node (node (lf 1171591) (lf 95665565057052) (lf 1171591) (lf 1171591)) (node (lf 1450033) (lf 8053801044) (lf 1450033) (lf 1450033)) (node (lf 1712289) (lf 990910675210141716) (lf 1712289) (lf 1712289)) (lf 3522845)) (node (node (lf 11879456909) (lf 125352782102556) (lf 11879456909) (lf 11879456909)) (node (lf 8120639541) (lf 138546921832568) (lf 8120639541) (lf 8120639541)) (node (lf 1080992019110461608) (lf 1153030369009254462) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178841)) (node (node (lf 50029725442067) (lf 1026919677798547508) (lf 50029725442067) (lf 50029725442067)) (node (lf 1630279) (lf 1022408385615937568) (lf 1630279) (lf 1630279)) (lf 111225344864161882050265136) (lf 9059926021)) (node (node (lf 15503581351) (lf 112156226469964) (lf 15503581351) (lf 15503581351)) (node (lf 44535523139599) (lf 140752723689542) (lf 44535523139599) (lf 44535523139599)) (lf 1024123) (lf 102263507894330))) (node (node (node (lf 1253509) (lf 102260353220636) (lf 1253509) (lf 1253509)) (node (lf 3959840803) (lf 8456699988) (lf 3959840803) (lf 3959840803)) (node (lf 1892579) (lf 1044938478381236256) (lf 1892579) (lf 1892579)) (lf 3309873)) (node (node (lf 14161207443) (lf 9297996778346138517550) (lf 14161207443) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 140752723214348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 109412288176133264657432618) (lf 3457381)) (node (node (lf 10805797007) (lf 1026919679543509044) (lf 10805797007) (lf 10805797007)) (node (lf 7047028807) (lf 124809335046180) (lf 7047028807) (lf 7047028807)) (lf 958515) (lf 9060433948)) (node (node (lf 15637749927) (lf 1080976068271882316) (lf 15637749927) (lf 15637749927)) (node (lf 16174948553) (lf 6051198665889813790732) (lf 16174948553) (lf 16174948553)) (lf 141304224522429) (lf 138547391594580))) (node (node (node (lf 10403029131) (lf 6040436764) (lf 10403029131) (lf 10403029131)) (node (lf 11363716796102272647188) (lf 131949449314390) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9003074085041039229092) (lf 1153049059096592422) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473729)) (node (node (lf 98966248267908) (lf 95665968021550) (lf 98966248267908) (lf 98966248267908)) (node (lf 1564847) (lf 1022413882368851988) (lf 1564847) (lf 1564847)) (lf 7315693645) (lf 3441009)) (node (node (lf 1564823) (lf 102262635085882) (lf 1564823) (lf 1564823)) (node (lf 8560262142083443769540) (lf 124809335144496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1859795) (lf 9060728860)) (node (node (lf 11879669901) (lf 8456405070) (lf 11879669901) (lf 11879669901)) (node (lf 48934106587207) (lf 990883187016384526) (lf 48934106587207) (lf 48934106587207)) (lf 3293443) (lf 1080989263820882020))))) (node (node (node (node (node (lf 155659) (lf 125353386295396) (lf 155659) (lf 155659)) (node (lf 15906349221) (lf 8456421454) (lf 15906349221) (lf 15906349221)) (node (lf 12618104419007622332438) (lf 1153022669206519822) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178761)) (node (node (lf 1155085) (lf 138546787237916) (lf 1155085) (lf 1155085)) (node (lf 134702859493557) (lf 1035953265466703962) (lf 134702859493557) (lf 134702859493557)) (node (lf 108203214782563847118798918) (lf 882808892869345328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195205)) (node (node (lf 1252047976952643590) (lf 95665968037934) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 175926021652528) (lf 1022435872601735188) (lf 175926021652528) (lf 175926021652528)) (lf 1974509) (lf 3424627)) (node (node (lf 2214830097) (lf 1026922976333430842) (lf 2214830097) (lf 2214830097)) (node (lf 6107553867) (lf 124807187726392) (lf 6107553867) (lf 6107553867)) (lf 8121131109) (lf 95666437783598))) (node (node (node (lf 303109) (lf 138547525828732) (lf 303109) (lf 303109)) (node (lf 97318524510351) (lf 138546921832526) (lf 97318524510351) (lf 97318524510351)) (node (lf 12765696388194831515674) (lf 990893083023835156) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277077)) (node (node (lf 2214731789) (lf 8456421404) (lf 2214731789) (lf 2214731789)) (node (lf 16577405079) (lf 1080989263351119972) (lf 16577405079) (lf 16577405079)) (node (lf 62129454243913) (lf 990896383974686776) (lf 62129454243913) (lf 62129454243913)) (lf 3211601)) (node (node (lf 10805780631) (lf 837768495193604148) (lf 10805780631) (lf 10805780631)) (node (lf 97926090784102505085681668) (lf 1022408385213284378) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8523735087) (lf 3441021)) (node (node (lf 15369314469) (lf 102263037837370) (lf 15369314469) (lf 15369314469)) (node (lf 121510062301381) (lf 17181728956) (lf 121510062301381) (lf 121510062301381)) (lf 8523800679) (lf 98964973010996))) (node (node (node (lf 335877) (lf 98961684070428) (lf 335877) (lf 335877)) (node (lf 7583703057) (lf 125352379449428) (lf 7583703057) (lf 7583703057)) (node (lf 17248788689) (lf 1044938477710147606) (lf 17248788689) (lf 17248788689)) (lf 3178789)) (node (node (lf 1204243) (lf 131949449314332) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 1022405085738827788) (lf 12416622745) (lf 12416622745)) (node (lf 909421) (lf 140752253927494) (lf 909421) (lf 909421)) (lf 3359067)) (node (node (lf 12550627467) (lf 98964100268084) (lf 12550627467) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 1022431475360464928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 141303419314353) (lf 102263507337244)) (node (node (lf 3825541159) (lf 112155958083660) (lf 3825541159) (lf 3825541159)) (node (lf 12322920480632667160590) (lf 120960775381080) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2056379) (lf 112159112544332))) (node (node (node (lf 1646737) (lf 1135009369000722460) (lf 1646737) (lf 1646737)) (node (lf 1532083) (lf 8053801046) (lf 1532083) (lf 1532083)) (node (lf 57731139018789) (lf 7674737335355692335136) (lf 57731139018789) (lf 57731139018789)) (lf 3522869)) (node (node (lf 29139004497941) (lf 918829989951537198) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091061) (lf 1022413881966198798) (lf 16980091061) (lf 16980091061)) (lf 1958115) (lf 3424615)) (node (node (lf 1319063) (lf 918836583800078394) (lf 1319063) (lf 1319063)) (node (lf 7047159881) (lf 1022424878693253158) (lf 7047159881) (lf 7047159881)) (lf 811059) (lf 131948911755271)) (node (node (lf 15637815465) (lf 9298194953222417596492) (lf 15637815465) (lf 15637815465)) (node (lf 6107619411) (lf 846773496364531724) (lf 6107619411) (lf 6107619411)) (lf 9335178535360133824700) (lf 8926462038)))) (node (node (node (node (lf 1204357) (lf 1135033558256893959) (lf 1204357) (lf 1204357)) (node (lf 1062952877965000844) (lf 138546787336270) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 66526426882073) (lf 1153029266276384782) (lf 66526426882073) (lf 66526426882073)) (lf 3293449)) (node (node (lf 9887797112474236461060) (lf 125351037141020) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 103915996881045) (lf 125352782102618) (lf 103915996881045) (lf 103915996881045)) (node (lf 135805324288199) (lf 120958896963632) (lf 135805324288199) (lf 135805324288199)) (lf 3342661)) (node (node (lf 1253401) (lf 1135002771931217966) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 140752723279892) (lf 4765294659) (lf 4765294659)) (lf 16980484301) (lf 3252619)) (node (node (lf 2617548835) (lf 102263037788218) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 972878682836893752) (lf 13758980235) (lf 13758980235)) (lf 8389566549) (lf 1135002772535476270))) (node (node (node (lf 1351813) (lf 95662746484764) (lf 1351813) (lf 1351813)) (node (lf 105015240155279) (lf 131948912230484) (lf 105015240155279) (lf 105015240155279)) (node (lf 1810641) (lf 120958896734228) (lf 1810641) (lf 1810641)) (lf 3211543)) (node (node (lf 5436088337) (lf 8053800988) (lf 5436088337) (lf 5436088337)) (node (lf 855785096216887446) (lf 1080990362862747750) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66527500738633) (lf 140750240579646) (lf 66527500738633) (lf 66527500738633)) (lf 3375445)) (node (node (lf 12416393365) (lf 98961684283444) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 1022431474957811738) (lf 125907840311491) (lf 125907840311491)) (lf 16040911023) (lf 3359103)) (node (node (lf 10846892702916925472774) (lf 1080966173204283450) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8707854109071898132676) (lf 124809335308356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 66528440295513) (lf 102259816349701))) (node (node (node (lf 335897) (lf 1035926877187244060) (lf 335897) (lf 335897)) (node (lf 16174686377) (lf 126451891093588) (lf 16174686377) (lf 16174686377)) (node (lf 17248755873) (lf 1044938477978583066) (lf 17248755873) (lf 17248755873)) (lf 3309861)) (node (node (lf 3422773267) (lf 8456699932) (lf 3422773267) (lf 3422773267)) (node (lf 11585104751532957909034) (lf 1022418279878557708) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 892971) (lf 3490139)) (node (node (lf 15944730714125) (lf 1035926877187555380) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035937878814244998) (lf 140752723378208) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8892402629997261095088) (lf 8926167068)) (node (node (lf 7046766629) (lf 112158239785036) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434513) (lf 140752723837016) (lf 62127843434513) (lf 62127843434513)) (lf 208915598884980) (lf 8456355845))) (node (node (node (lf 7379454317793767374980) (lf 112155958018076) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482805) (lf 1080989262411497558) (lf 1482805) (lf 1482805)) (node (lf 107598678076771388835266596) (lf 855787294299766820) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473723)) (node (node (lf 83418980732527781374738436) (lf 95665565319214) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8523341883) (lf 124809334865934) (lf 8523341883) (lf 8523341883)) (lf 1859755) (lf 3391851)) (node (node (lf 12819062935) (lf 918836587021303866) (lf 12819062935) (lf 12819062935)) (node (lf 15638012103) (lf 1044959919260631078) (lf 15638012103) (lf 15638012103)) (lf 2056437) (lf 138546786828293)) (node (node (lf 3959775267) (lf 112158642733132) (lf 3959775267) (lf 3959775267)) (node (lf 48933972369429) (lf 1153049057351761932) (lf 48933972369429) (lf 48933972369429)) (lf 1720444884832075838) (lf 8456421383)))) (node (node (node (node (lf 1204363) (lf 1135039056419192944) (lf 1204363) (lf 1204363)) (node (lf 34637904994343) (lf 126451891093582) (lf 34637904994343) (lf 34637904994343)) (node (lf 103972048106303450790821912) (lf 1153049057485979662) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3244301)) (node (node (lf 9961448974183116652550) (lf 138546787287068) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759956) (lf 131949449314394) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076870068535266394278) (lf 1153025970023153712) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375437)) (node (node (lf 5972893719) (lf 9298194936729743179822) (lf 5972893719) (lf 5972893719)) (node (lf 14161584323) (lf 1022408384944848918) (lf 14161584323) (lf 14161584323)) (lf 7584211047) (lf 3449251)) (node (node (lf 8338730055520019054755) (lf 102262635151418) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1044959920468590648) (lf 42336231399437) (lf 42336231399437)) (lf 7852433461) (lf 98964972666932))) (node (node (node (lf 188423) (lf 1026916379263352860) (lf 188423) (lf 188423)) (node (lf 8781505959783715651726) (lf 125351037190228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 2105561) (lf 1153025968144105492) (lf 2105561) (lf 2105561)) (lf 3326231)) (node (node (lf 11879456911) (lf 1080989262411497500) (lf 11879456911) (lf 11879456911)) (node (lf 1107989974287171734) (lf 1135039055815180400) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 132506789404901) (lf 127558114312296) (lf 132506789404901) (lf 132506789404901)) (lf 3359063)) (node (node (lf 14564139161) (lf 1135006070466002996) (lf 14564139161) (lf 14564139161)) (node (lf 1026930679425286276) (lf 1044959918455324698) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129454063665) (lf 3473791)) (node (node (lf 11745435815) (lf 102263038083130) (lf 11745435815) (lf 11745435815)) (node (lf 8707854107422429315212) (lf 1022435875957178438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13872496543863466164280) (lf 1080966174076698682))) (node (node (node (lf 1384583) (lf 918836583665713180) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 1135039055815114836) (lf 3959857203) (lf 3959857203)) (node (lf 843875) (lf 990893083829141536) (lf 843875) (lf 843875)) (lf 3309863)) (node (node (lf 14161191059) (lf 810743598894448686) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124557991190806554) (lf 1022435872064864268) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 811083) (lf 3375461)) (node (node (lf 1279038238836817932) (lf 98964502954036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4899528773) (lf 124807187562532) (lf 4899528773) (lf 4899528773)) (lf 974965) (lf 6040027141)) (node (node (lf 11342766245) (lf 1135019264605601868) (lf 11342766245) (lf 11342766245)) (node (lf 12396716465226540220432) (lf 140753058463843) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 141304224719069) (lf 126452763508820))) (node (node (node (lf 2885787659) (lf 112158642372636) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 126451891093590) (lf 31339638464533) (lf 31339638464533)) (node (lf 128108474179749) (lf 855787294433984550) (lf 128108474179749) (lf 128108474179749)) (lf 3350935)) (node (node (lf 83572884127876) (lf 95663552102446) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819325103) (lf 1022405086275698708) (lf 12819325103) (lf 12819325103)) (lf 8389533805) (lf 3285391)) (node (node (lf 1564827) (lf 1026922976333381690) (lf 1564827) (lf 1564827)) (node (lf 14564335817) (lf 138001327194160) (lf 14564335817) (lf 14564335817)) (lf 2023651) (lf 8455946245)) (node (node (lf 11745452195) (lf 126450682986574) (lf 11745452195) (lf 11745452195)) (node (lf 12544308436063486623764) (lf 1153006176531857422) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3162371) (lf 8456454149)))) (node (node (node (node (lf 1597603) (lf 8926511224) (lf 1597603) (lf 1597603)) (node (lf 91276186993368266130636814) (lf 1135039055815114830) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1558312547387064394) (lf 1153011674492731412) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3244303)) (node (node (lf 1187857) (lf 126450683002908) (lf 1187857) (lf 1187857)) (node (lf 12819308695) (lf 8456699994) (lf 12819308695) (lf 12819308695)) (node (lf 66527500755045) (lf 140752253747248) (lf 66527500755045) (lf 66527500755045)) (lf 3359055)) (node (node (lf 3825475609) (lf 1135002771931463726) (lf 3825475609) (lf 3825475609)) (node (lf 1613893) (lf 124809334931478) (lf 1613893) (lf 1613893)) (lf 8523735143) (lf 3219847)) (node (node (lf 10773348921001831055364) (lf 1035930175722438714) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124497688531386380) (lf 124809066807384) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023543) (lf 1080962875541815348))) (node (node (node (lf 1237127) (lf 1135002771930857500) (lf 1237127) (lf 1237127)) (node (lf 3288719401) (lf 138546787336276) (lf 3288719401) (lf 3288719401)) (node (lf 2105505) (lf 1044956069761974292) (lf 2105505) (lf 2105505)) (lf 3178785)) (node (node (lf 14026940557) (lf 1080990361923141660) (lf 14026940557) (lf 14026940557)) (node (lf 66524279119913) (lf 1022395190134030348) (lf 66524279119913) (lf 66524279119913)) (node (lf 8855486620552901755048) (lf 1153035866567475262) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211609)) (node (node (lf 32437539397643) (lf 98964100251700) (lf 32437539397643) (lf 32437539397643)) (node (lf 56630151028807) (lf 1022413883174158368) (lf 56630151028807) (lf 56630151028807)) (lf 13577312605488510795824) (lf 95666437472284)) (node (node (lf 8486285992611741450374) (lf 1080976068271784012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523106831) (lf 1022435876628267088) (lf 44535523106831) (lf 44535523106831)) (lf 1040507) (lf 102263642112058))) (node (node (node (lf 1384581) (lf 102260621656092) (lf 1384581) (lf 1384581)) (node (lf 3959840787) (lf 138546921832532) (lf 3959840787) (lf 3959840787)) (node (lf 1859779) (lf 140750106132512) (lf 1859779) (lf 1859779)) (lf 3375413)) (node (node (lf 12013756563) (lf 837765196658720814) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 1022398488803180558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1958125) (lf 3506533)) (node (node (lf 12819112091) (lf 1035926878798266420) (lf 12819112091) (lf 12819112091)) (node (lf 5436416069) (lf 1044959919126413348) (lf 5436416069) (lf 5436416069)) (lf 974947) (lf 125353251864604)) (node (node (lf 11879653541) (lf 112158239834188) (lf 11879653541) (lf 11879653541)) (node (lf 16174948497) (lf 7231790286609372577804) (lf 16174948497) (lf 16174948497)) (lf 139104664527069) (lf 138547525812308))) (node (node (node (lf 11476770955) (lf 125351037091868) (lf 11476770955) (lf 11476770955)) (node (lf 11363716797751741415444) (lf 131949851967574) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8707908163813707907236) (lf 846777896827027504) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522881)) (node (node (lf 1237015) (lf 95663552118830) (lf 1237015) (lf 1237015)) (node (lf 4228325425) (lf 1022418280415428628) (lf 4228325425) (lf 4228325425)) (lf 8389501005) (lf 3457393)) (node (node (lf 1564815) (lf 1135009369000886330) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 138003474677808) (lf 1663051) (lf 1663051)) (lf 1859763) (lf 810743599364210734)) (node (node (lf 12685025445) (lf 6040502350) (lf 12685025445) (lf 12685025445)) (node (lf 48934106488855) (lf 1153012773601722382) (lf 48934106488855) (lf 48934106488855)) (lf 3416479) (lf 1080989262411497479))))) (node (node (node (node (node (lf 548875) (lf 1080990363332509798) (lf 548875) (lf 548875)) (node (lf 846773498378748044) (lf 126450683035726) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1777753) (lf 140750105985038) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 9887580933094851559428) (lf 8456355868) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101716973625493) (lf 1080989262411497562) (lf 101716973625493) (lf 101716973625493)) (node (lf 108203214782563847118798886) (lf 891816092124102704) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227973)) (node (node (lf 10268893331) (lf 1026916379263713326) (lf 10268893331) (lf 10268893331)) (node (lf 175926021652512) (lf 120956211978260) (lf 175926021652512) (lf 175926021652512)) (lf 16980484325) (lf 3473779)) (node (node (lf 1297054836503805968) (lf 1080966172667183162) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 6107521091) (lf 1022425979412856888) (lf 6107521091) (lf 6107521091)) (lf 8121131093) (lf 95666437799982))) (node (node (node (lf 565253) (lf 810743593928343580) (lf 565253) (lf 565253)) (node (lf 105015240155303) (lf 6040502356) (lf 105015240155303) (lf 105015240155303)) (node (lf 16980353229) (lf 8560117993903508357140) (lf 16980353229) (lf 16980353229)) (lf 3293461)) (node (node (lf 3288473613) (lf 125351037190172) (lf 3288473613) (lf 3288473613)) (node (lf 12819161239) (lf 1135032458745413732) (lf 12819161239) (lf 12819161239)) (node (lf 62129454243881) (lf 1153025970560024632) (lf 62129454243881) (lf 62129454243881)) (lf 3244369)) (node (node (lf 12416393367) (lf 918833286070501428) (lf 12416393367) (lf 12416393367)) (node (lf 97926681079912863791333380) (lf 1022413882771505178) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449731119) (lf 3473789)) (node (node (lf 15369412773) (lf 1026922977675739194) (lf 15369412773) (lf 15369412773)) (node (lf 114912724033677) (lf 1044959920871243838) (lf 114912724033677) (lf 114912724033677)) (lf 8523800663) (lf 98964502642695))) (node (node (node (lf 204817) (lf 98961818288156) (lf 204817) (lf 204817)) (node (lf 11216124826914795094032) (lf 1135032458745249876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832771233) (lf 846773497304055834) (lf 14832771233) (lf 14832771233)) (lf 3195173)) (node (node (lf 1543675923) (lf 1135039055815114780) (lf 1543675923) (lf 1543675923)) (node (lf 101716906541208) (lf 1022407284762116108) (lf 101716906541208) (lf 101716906541208)) (node (lf 893027) (lf 140752254074968) (lf 893027) (lf 893027)) (lf 3391835)) (node (node (lf 102264984453258) (lf 1135006070466068532) (lf 102264984453258) (lf 102264984453258)) (node (lf 98531217821732469624815622) (lf 1022435873407041568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132506789224625) (lf 102263641554972)) (node (node (lf 7046766631) (lf 112156226519116) (lf 7046766631) (lf 7046766631)) (node (lf 1712209) (lf 124809335472216) (lf 1712209) (lf 1712209)) (lf 2072701) (lf 112158642372615))) (node (node (node (lf 1384601) (lf 102263037575196) (lf 1384601) (lf 1384601)) (node (lf 1466531) (lf 138546787336278) (lf 1466531) (lf 1466531)) (node (lf 59930162274341) (lf 990910676015448096) (lf 59930162274341) (lf 59930162274341)) (lf 3359035)) (node (node (lf 46731190542357) (lf 95663149400110) (lf 46731190542357) (lf 46731190542357)) (node (lf 138551150198964) (lf 124807187382286) (lf 138551150198964) (lf 138551150198964)) (lf 1958091) (lf 3457383)) (node (node (lf 12819112079) (lf 918836584202731578) (lf 12819112079) (lf 12819112079)) (node (lf 13490512069) (lf 1022425978204897318) (lf 13490512069) (lf 13490512069)) (lf 679987) (lf 131950455947292)) (node (node (lf 15637881001) (lf 1035940072937799756) (lf 15637881001) (lf 15637881001)) (node (lf 6107586627) (lf 990888684440387596) (lf 6107586627) (lf 6107586627)) (lf 1720444884832141422) (lf 138547391594582)))) (node (node (node (node (lf 1138823) (lf 126452293746693) (lf 1138823) (lf 1138823)) (node (lf 1062952877562298508) (lf 8456454222) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 66526426865737) (lf 1153030365788028942) (lf 66526426865737) (lf 66526426865737)) (lf 3326217)) (node (node (lf 918813498284261508) (lf 126450682986524) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322458773) (lf 126451891093594) (lf 134702322458773) (lf 134702322458773)) (node (lf 135805324288167) (lf 1044938479454978096) (lf 135805324288167) (lf 135805324288167)) (lf 3162439)) (node (node (lf 1677910037) (lf 95665968070702) (lf 1677910037) (lf 1677910037)) (node (lf 97322144410151951708749891) (lf 1022401787874983958) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 2072813) (lf 3375481)) (node (node (lf 2885984291) (lf 102260621885498) (lf 2885984291) (lf 2885984291)) (node (lf 112163810721930) (lf 120958627897400) (lf 112163810721930) (lf 112163810721930)) (lf 8389566517) (lf 95666438127662))) (node (node (node (lf 1613957) (lf 95663149137948) (lf 1613957) (lf 1613957)) (node (lf 96218744414351) (lf 8053768276) (lf 96218744414351) (lf 96218744414351)) (node (lf 2105565) (lf 1044938477575929876) (lf 2105565) (lf 2105565)) (lf 3227927)) (node (node (lf 5436219409) (lf 138546787336220) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270054) (lf 1135033558257041510) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66527500738601) (lf 1044942878306795588) (lf 66527500738601) (lf 66527500738601)) (lf 3424597)) (node (node (lf 14563877013) (lf 98961818501172) (lf 14563877013) (lf 14563877013)) (node (lf 125907840344261) (lf 1022435873004388378) (lf 125907840344261) (lf 125907840344261)) (lf 1974385) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 9298239979323086733370) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8117504253868195217548) (lf 1044959921273897028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 66528440164409) (lf 102259816349703))) (node (node (node (lf 598057) (lf 1080962874132037660) (lf 598057) (lf 598057)) (node (lf 16174686353) (lf 1135033558256894036) (lf 16174686353) (lf 16174686353)) (node (lf 17248690337) (lf 846773497706709024) (lf 17248690337) (lf 17248690337)) (lf 3162407)) (node (node (lf 10134659219) (lf 138546921832476) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 124807187365900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 909411) (lf 3539291)) (node (node (lf 18143888187405) (lf 1080962874132348980) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035937878814244998) (lf 1022408385884373028) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9445818464107209818288) (lf 5637373959)) (node (node (lf 3825606697) (lf 1135019264605585484) (lf 3825606697) (lf 3825606697)) (node (lf 12396716465226540220488) (lf 127558584336488) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 208915598884972) (lf 8456355847))) (node (node (node (lf 1138699) (lf 112156226453532) (lf 1138699) (lf 1138699)) (node (lf 31339638579237) (lf 1135032458745249878) (lf 31339638579237) (lf 31339638579237)) (node (lf 130307766132901) (lf 846773498109362214) (lf 130307766132901) (lf 130307766132901)) (lf 3506491)) (node (node (lf 83418980840614172431630340) (lf 1135002771931119662) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341871) (lf 1044959917650018318) (lf 8523341871) (lf 8523341871)) (lf 1663147) (lf 3457387)) (node (node (lf 1269911) (lf 102260219166778) (lf 1269911) (lf 1269911)) (node (lf 14027399365) (lf 140752723427366) (lf 14027399365) (lf 14027399365)) (lf 2007267) (lf 138547391594524)) (node (node (lf 3959775243) (lf 1135019264740130892) (lf 3959775243) (lf 3959775243)) (node (lf 46734814781461) (lf 846758103335731214) (lf 46734814781461) (lf 46734814781461)) (lf 14093884496544902529086) (lf 125353251864666)))) (node (node (node (node (lf 1597579) (lf 131950321844336) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 1135033558256894030) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691900403601495359512) (lf 846759203250028564) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260685)) (node (node (lf 9961593089371192508422) (lf 8456405020) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002839869819446395028) (lf 1135039055815114842) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076870067985174806694) (lf 990906279042613296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440973)) (node (node (lf 2214797333) (lf 1080959576134516782) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 1022425977131155478) (lf 13624729795) (lf 13624729795)) (lf 8523751535) (lf 3473785)) (node (node (lf 1351717) (lf 1135009369000951866) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 140749837197368) (lf 44535388872717) (lf 44535388872717)) (lf 16980549861) (lf 98964972716084))) (node (node (node (lf 319495) (lf 1035923578652311580) (lf 319495) (lf 319495)) (node (lf 8781505959783715618958) (lf 126450683035732) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777825) (lf 8560172037099036901396) (lf 1777825) (lf 1777825)) (lf 3375389)) (node (node (lf 14026940559) (lf 125352379449372) (lf 14026940559) (lf 14026940559)) (node (lf 1107989973884518550) (lf 131949852033136) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 128108608659625) (lf 17181671612) (lf 128108608659625) (lf 128108608659625)) (lf 3424599)) (node (node (lf 1269787) (lf 98964502855732) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 140752723329050) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13577312605488510992464) (lf 3506559)) (node (node (lf 11745419427) (lf 1135009369135480890) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898083468) (lf 124809335324742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13872496543863466033208) (lf 102263507845178))) (node (node (node (lf 1646727) (lf 102259816349724) (lf 1646727) (lf 1646727)) (node (lf 3557187619) (lf 131949851967572) (lf 3557187619) (lf 3557187619)) (node (lf 811075) (lf 1153022670414479392) (lf 811075) (lf 811075)) (lf 3359023)) (node (node (lf 10403111059) (lf 837765193437495342) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029098) (lf 124809334849548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 811051) (lf 3391845)) (node (node (lf 1279039888305586188) (lf 8486529193584326639668) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5436416071) (lf 1022425978070679588) (lf 5436416071) (lf 5436416071)) (lf 958563) (lf 8926216220)) (node (node (lf 11879653543) (lf 112158642454604) (lf 11879653543) (lf 11879653543)) (node (lf 12396716465226405969936) (lf 140753059471464) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 141304224719037) (lf 131950321729620))) (node (node (node (lf 1812062219) (lf 5637783580) (lf 1812062219) (lf 1812062219)) (node (lf 11363716797751741530148) (lf 1135033558256894038) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134705543946405) (lf 990896382766727206) (lf 134705543946405) (lf 134705543946405)) (lf 3375425)) (node (node (lf 810731505810817156) (lf 1026916379263664174) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564859) (lf 1022407285298987028) (lf 1564859) (lf 1564859)) (lf 7584194637) (lf 3375473)) (node (node (lf 12819030159) (lf 1035930175722340410) (lf 12819030159) (lf 12819030159)) (node (lf 15638077641) (lf 1022431476434206768) (lf 15638077641) (lf 15638077641)) (lf 2023603) (lf 8926511132)) (node (node (lf 12550791339) (lf 8053751886) (lf 12550791339) (lf 12550791339)) (node (lf 102762974708232082422267924) (lf 1153009475066789902) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195139) (lf 8926511194)))) (node (node (node (node (lf 7158066364012550996100) (lf 138546921832453) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 131949851967566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1558312547387064346) (lf 846773496901402644) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3260687)) (node (node (lf 1140973581) (lf 131948912230428) (lf 1140973581) (lf 1140973581)) (node (lf 16577454265) (lf 138546921832538) (lf 16577454265) (lf 16577454265)) (node (lf 57731273498697) (lf 120958897029176) (lf 57731273498697) (lf 57731273498697)) (lf 3440975)) (node (node (lf 5972959257) (lf 95665968316462) (lf 5972959257) (lf 5972959257)) (node (lf 55531042021443) (lf 1044959918186889238) (lf 55531042021443) (lf 55531042021443)) (lf 7449927759) (lf 3375485)) (node (node (lf 88255274414891845003001860) (lf 1080966172667232314) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124496039062568972) (lf 15235514556) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8523817079) (lf 98964972961844))) (node (node (node (lf 1368199) (lf 95665967710236) (lf 1368199) (lf 1368199)) (node (lf 3288719377) (lf 8456454228) (lf 3288719377) (lf 3288719377)) (node (lf 14832836817) (lf 140752253517844) (lf 14832836817) (lf 14832836817)) (lf 3211553)) (node (node (lf 11879587985) (lf 126451891093532) (lf 11879587985) (lf 11879587985)) (node (lf 8120639529) (lf 1022398488668962828) (lf 8120639529) (lf 8120639529)) (node (lf 1049465172316979368) (lf 1153040264614051902) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227993)) (node (node (lf 50031738724379) (lf 98964502904884) (lf 50031738724379) (lf 50031738724379)) (node (lf 47834057990211) (lf 1022418281220735008) (lf 47834057990211) (lf 47834057990211)) (lf 141303419363505) (lf 95666571690012)) (node (node (lf 1384489) (lf 112158239735884) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758551622) (lf 124809335406672) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1007707) (lf 1080976069681348684))) (node (node (node (lf 1646725) (lf 1026922976333217820) (lf 1646725) (lf 1646725)) (node (lf 1482931) (lf 125351037190230) (lf 1482931) (lf 1482931)) (node (lf 1859747) (lf 990896382364074016) (lf 1859747) (lf 1859747)) (lf 3391797)) (node (node (lf 14161240211) (lf 918829987267182638) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 1022401787338113038) (lf 12685107381) (lf 12685107381)) (lf 1941731) (lf 3539301)) (node (node (lf 1319067) (lf 1080962875072053300) (lf 1319067) (lf 1319067)) (node (lf 5973286981) (lf 140752723410980) (lf 5973286981) (lf 5973286981)) (lf 974931) (lf 126450682527751)) (node (node (lf 12416524453) (lf 112158642487372) (lf 12416524453) (lf 12416524453)) (node (lf 1728595) (lf 990873291277369356) (lf 1728595) (lf 1728595)) (lf 9445872513900345131228) (lf 8926511188))) (node (node (node (lf 10403045515) (lf 126450682937372) (lf 10403045515) (lf 10403045515)) (node (lf 101716973740197) (lf 138546787582038) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003074083391570215076) (lf 990893084902883376) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 1252013892092182534) (lf 1080959575597432878) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 4228325409) (lf 124807187431444) (lf 4228325409) (lf 4228325409)) (lf 16175177957) (lf 3482023)) (node (node (lf 855771900466610318) (lf 102263037739066) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5302231115) (lf 1044959919931719728) (lf 5302231115) (lf 5302231115)) (lf 9224480056518695862450) (lf 837765197128482862)) (node (node (lf 11879620749) (lf 131948912230478) (lf 11879620749) (lf 11879620749)) (node (lf 12618104419557713788998) (lf 846773496498749454) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3514795) (lf 125353252028516))))))
set_option maxRecDepth 524288 in
private def p23423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac07c40f5805603d204dc03b0135125e22d849699db00ac67640f7805603da07dc02b01f511ee22c847a892b116c24a449388b6124a0d4c02d03510cce0178332866300bc1984337805e0cda19ac02f06690ce6017833885b7171416d447d88b211f223fc45908fd17962e185e48bc7170c2f145e18b8617822efc5c30bbd37362dd8dcc9b6714146d94d5f807e357a2fac5f50015365e02880eb0c46181a1a7c34f08ba0c642bf40e18afe0384041c4ed09d6020c6a34ca39b2e0aba62ecc5d19460c0c6484dcf8a3a121a6e6c5bf0b7a2a7a6e5c5a50b4e29da63ccc0b042e31e26e4c5250a3a245218dc36b06e20c6a6e3c15f08a1199e2dd86669b8b332436a4dc38b1607ac17885251a3f16ec68f4dc18b1613e42e5c5bb0b9536fe1c28ccc9b7b05345904ccb99960c1a2e6c5bb0b9933660f58cd89b7706ac11d821e9b730f9420f4d1f8b961cb668f872c8d431bfc3504d0385de0bb43bf46679a06199a6dbc72b0c020c126dac25504ed36ce014802d049607c41054db189d2153a6d2c2e7041d33be67785688caf1cbc32b422d83822db2112c225045a0b72046c0511b4a02325f0c029005a152c274820a97bb00ac014802f17c211945ee4daf8a5212526d6cceb0ced1b6e37f86da8c131c3430480509b1b36340284d8f80a2363c0cd4dab8b1613e42298297032e11ac2e58da98db21c543924227844e06f235dc6bb0c571c6c3154da78dce1b2a05fc131017d1c0e39187030ad136760c38d9d0c5d1af635e86238e3a188a6d2cd990c0d346606381008c27346430943dd87ba01b26d1c03d007e0ada6d0c5930e0b1c5438285688cbf1c8c32f4d9f8c7a186638d86188d7f1afc6cec70d0c811ae62d483ff0d7212126cdc6a51b331c743094d9782f60aca05fc0bf00d9365601e803f0565364e35683f49b2301440ce8d8f8c8e181a20cc4190c17014430586c09b1b182438686a69b1700ec11c46498e1a1922402c803100a01b26c4cccb0609339e09a806c8d9b169c1f2841f0d9a1b4c337873719ce0b426c3c24b0a5608d26c2c1130242100267ecccd0b1a33f2212c2d11b0210926c1c1c903353606338867f0d9d1ade38a86b699f7170409f8cfa9aff19fc33846e78dfe1b9a396c72d0cce17a62de85e90ac20b326becceb0e3d35ee29c823b046535e61f2841c85af17142f0857305ad1a76397869c9a5711546954d778b4a14742f34d75868212126a4ccff1a9135ce0f182c69ae3182c0284d6f87ca1002693c491097d180e30185e68e43145c2f346ef8dde136a2fec5fd0e411b1e1e4853c8c0716fc39687310c0617f438f86c71a4e132c2e74d4d83ee35326b6c13705b134de2df838109fa34da6b5c1f709e135a61c684f08d8b1cbc3624d498b7e108420f84d11a9117b62de85ec9acf148c2f64cff8b761cb439886030bfa1c7c3638cfe99af171466b41f983f205146a2c2f71a890b662e2826505ee0b626b2cd1f0cad17262de85c91a5e358e2de85a50a3a17a2244c455091135862c6893c9abf116c22f81bc8dd7180c37584da8ba317446aec4db0e3e1cbc37545ff8bfe1b326a6c265026e17146a64d5b89fa35662de8d570b9219f638f86030d8a1cb433e4d57870a148c2de85550ab2179c674841c9aab1c8c3634d5383e6338e2e2826519c50e361c6838b003d33a667486c69aa30b8c28782089a9f02141054d4d85f20b726a5c6e50e6535262af85e69a8f117422f801e9a8b171413282dc9a87169c2f346998dfe1a626a0c4270a1a178a69fc5391a7b1c8439186f89a77332437b4d398a22342a69bc7310bfa1b1c39686030e3e17242ac841c9a6b145c699c5bd0bd134c622c850b1a1534be68f872c8dcb1c543724d2d83d6087a376c6ed09b534ae1a084888d731b9c37f86b89a53136c36586ff0ddd338e17b82d68bdf338c2f74d278b7e10742ac85cc8bcf16f42f34d25826a0b1a691c1eb0482087a690c6c51a3f1cbc38f46598dfe1962111c5bd03d60bc411185ef0cb21bfc39a460b8dea182a68ec31106990a6e01681d5032206a2148c2910ae60a6a68dc6231a331c7431f4d1781aa034c2bf40458092011403980869a2b098416b4d1384be0ac225dc5ab0975344621e843b0a9d31961ac836118c9343e14a82910b36078425f4d0d83ae07541044d0b8b8a07cc2784001800e00041f8832481e703440794d0981a204b40794d0780820db40364d05811e144410446478e3a191a001c0070006000402883430c0a1a3e38d868e9a07180c38f85d09a0316ec333866f0c0617fc38f86cd19ff107c210855919fb132c2e84cfb85a6159c2114cf983e6083c10482db00f602ec0474cf78b86141c2cb85e099eb33c42e88cf38e3e180c3338701059a135c2b44cf1898e13342b482cd19df1c1438a866a99db033c07c4ceb8e5e199a674c5fd0e61339e26985e899cb16f4178852503d617b4671ccdb05a111e622c847899c318bc386861c8cfb16f429183850bce157c20e46018c0219f266fc5cf099a0b3266ec5c504ca0b5a66ac2cf0ab6335266dc7310cd31c8c3344cd984aa0b3266bc26503ee0b5a66ac2d1099a172a669c373098133462de86c50d8e180c2fe871f0e62172426285e68ddb1c8c3764ccf8b120aec2db4ccd8b7e0f8c20e4ccb8cee3326397872c8977116c29681bb092d12e625c806b0975) (q (ReplayFast.packedGroup 6 0x3b160758005010d3b0e06880f49d8311d419a4ebf874a0cc275ec07b011d3aee07686211d7318ac37a46278c9a189a75bc62b0201186e6cc861a87ab0f5430e4eb588e20cd22f4ccc919d617a2759c6790cee19a466485e89d6315f42ba82b29d5f170475686ef0cda1cd42f44ead8aba1594755cd331d53336c166407d80fa3a9e05e808e9d4b07740d44d3f9a7e172a751c6d90b6924f62c885930b0a24f2750c3e507c228f274fccef0df93a76307870e9d37158416641fb83f60ec274cc12d05060b1a74bc077012d0f5631780fe879f0f3c02583d49d2b16ac24b4e9386c22f02748c18d03612da65da8b6909062f22747c06300c20b1a746c3e507c228fa745ce8b12c2165452d4e8b8b0e162449f4e018b1e3802744c1eb04413a1e6f38e858db21cca741c18d03353a062c585c89cff0cec2024e7b83e639ec7304e7d825e03ea73dc57305b539e613282dc9cef34bc2e64e758c4618b2739c5251a6539c607482789287227c51680e9128539be2c185cc9cdb13ec7204e6b84aa0b3a734c06104a10b7617a81f705b9399e1c0839e9ccb03a41fc46378d8a18da731c59f0bd5398628782e30bc1397e0dd82b69cbb02a41eb8d9b9b36022a72dc4fd0b9d396639b87290bda17ac26285550b95395e0cb827c9cab065c2354e538a4a17b2728c58d0b99393e2cc85e09c9b16843824e4b83e20832724c1f10469391e2cd857e9c8b07c42784e4387c6107a720c32308d938fe0d382989bb7166c6ed4e3d8b9634bc2f54e3b89aa1072366c13f0d9938e62c785ca9c6f10242004e3588120fca719c1a708f533fe67f85ea9c63163c2e64e2f8b0616345294e2d8c1e1c7a715c6090c3938a6277820c9c4f126423d4e2580ca0cca711cd21084137ce1f08df29c43069c285847e9b5716346d58d210e45387e26585ca9c3b0b842f24e1b84aa0b4a70cc3e107e509c635786d90e0a0fd413885b69b1b36341e94e178b3e160c7074e158b16172a709c1f31a2938461f18e089c1f334420e84cb09a238362e58d2f0bcd38262c6870b19a210743988e089c17332420e8e0989a2179a703c4990676124a702c5ff083d380e69785ca9c0303a41fc85cb1bff1ac43944dfd8b1613e46ba4deb8b0a0f942048dea9bf7109c6e74df99aaa10726fbc58d1b5537d6192867500a137ce20483fe9be3141c2cb85de9bdf1c042d98ded8d6a1c3a6eac5071ba937ae1918cf49bd317f438845d186fe17426f3c585093a16d26f2c1e70981378e1f28409199a37861ff86b70d91377e09680f69bbb127466fc4fb19bd33d667a87229bb7069c1494dd98e623554391470b9aaa17f43854dd7820218ac2fc4dd58b2e11e26e7c50d0bbd36e635886dc9b5713f42e54d839a42173268cc1eb1a3135e62c184fd19fa35d669085ca9a33172c682cd7d05a133f61f28cfb870210722e8c5bb03d6174225ec1e5097933e61c2841c99eb0fcc678c6af0d91337e191846899b307ac16a4cd583ca1302397c4090b651c8e1c08ccc811b0084046471d8b7636aa212c5c108491c6e2e28cf88e2b16ec67a47138b76337a35cc4550d711c361c08cfa8d9b1704366470b8b7633f2384c0291a0913262648cf08e0f16ec66a47018b5235d2111c52504451bfe22a8dce844b171411246fd8b82336237ac0351a31089e01f8226817f078c05f46f38b7a36e2370c5bf1af11b5e0128d8280030d7c00042d18b820b42234c45308d103ae01180ea890b1154242419d804a06720cfc025033d066e012819a864f009c1934325804e0c92194c0270651022e010808a810f0084043408980420222080c0350201041601a8104820700d408140ff806a03fa077c02301dd02560198094812f00cc04b41af806e06ba0d8c037036106b601b81ac81e3008c078432b804e0caa0d0c025034106ce01b81b281db008c076434580720d121a3c039068d0d0e01c8342869300e41a445eb8b7a17aa243c455090d1b4e39186d68c1f1cbc30746b58e5e1b82354c72f0d69002e37a800a8d131bd434446538dea194a325c6f50c95185e37a86168c3f1bd430f46918dea1aa2343c6f50d2119fe38686868c5f1c3431746658cfe199231dc67f0c751ac636986b08d371b4c34d46398da618e2377c6ff0ddd1ba637f86fc861f1c5418746d98e2a1c4a330c7150cc11abe38a86ae8d1b1c5436c46758cea1a32368c6750dd11b0e33a86c28d5719d435546938cea1a4a339c6d10ce5196e368865a8cab1b4432a464d8da219322fbc71d0bed1a1638e86848beb1c6c2fa464f8e36193a2b4c70b0ad11bc638485688d031c1c2b4460f8e0215a226dc6f309b5183637884da861f1a0418740518c1e0142303c60d00a1181630380508bf31814028400b8bf2002a2fdc5fb001517de2fb800a9ba70c8c27d8591073e0214107819708d917be17885250b7a04fc0f585ee8ce319c433f87391a65359e2de8d66859b170416642d58b820b52167c5c1059d0b4e2e082d28b9f16ec2e744218b7e108220ec5bf0839107e2df841e884716fc211446b88a611aa236c45308d90c6e22e831a9b5f116c6d74d8783e2361a68ec0411a3935460f98d509a83170c6a04dd18a46350a68ac5c51a2934260158d0881e700ac07941bd807e06f21a8c04106a10d36020834c869701041a542dd8b8a0b72047c029011d065622f819481f3) (ReplayFast.packedGroup 6 0x3d2e22c845d06693d2633482cc9e8f1d043a1806c9e8b139422c845d0a92152c5eb81fd16be11945d88f43874a0dbc1994f41849a079c2a54d958aea15f46ca4f3f8aea15f422d845f05620acc17d81bc9e7b116422d8f3b916e231424d88be9e7304b407d484f88b2116c427884d0936212a79bc7310cd20b3a79acad7029e2c22799cb9506062dfa798c2011e593cbe22c845d06e20cd2796cb4917220c0c5bd40f396922b5c0a7814b161203cc5984f2b83be06a2794cb4d17320c0c5c14f278496152a792c6cf1afe0b3a791c38508413c862ed8bce9e3f165c2f24f1d8a2e167c6994e338b3638ca693c36d1a4d302e01a8c0b17e5182e30584128d0f0d6418683f1068e105434386c09e3309d407b8bf09e23142c23c4d2783b6349a784c31106693c0e34486c086d704a41b5841a9817302c0b28bf6981700dc5fe82a70542302c17f8c049cc318fc31180ea9c1306a414d81e1092937be284832d08fd20ee288820e81e704bc07945438b0a3c0a2a0c5430a8213c241cc3e5084520c609882c68aa7154c41848378a020b8472745538aa620fa419c5a707ca383a2a9c55310651c6e21185ff0e6e37422a9c2cb0e3620f22a8c55309ba154238dc3e50b4e1c6a41ac50307b21522380c4550e0120be6aa8cf89057172c6908cf8905337a42d944a5839a1292413c51908aa128c6f746b58d6a1c7a38dce09105d1a0625485b28bbb1c7c2e645d58e3e33246bb45d38b6637b4242457784c6345c14c42cb9e120b2c2cb8599106a20bc413883b1cc217742f885d50ba620fc41c859f0a2e0aec25484f30b6a1c5c36d86e908d211ac29c8537063a0c8c0cb823b078e20ac2bb83ac8bbb3984788868110520b2c2cb8835105e39846a0882b064613ec2b98f090bba20cc1f183810e3611b436a86c5106d1c6e39e81970e351a0678e82cb0b32209c12a85c10b2e20d44178e611a8220ac19184fb10763c642298f090bba20cc1f183810c1e1b5423484a90d0220e278ece611e23143c2f14e61859620ec2cb88350b32209c4178e611e320954788866b0e6620fc1768f1b9a663c5626982cc9e2309542e082bb1e32114c78483ed8cc21b64382827907da16da165c2cb1065398617188289adb0aec6da4b81826e108a416c50f05c6198e21785e4859720ec331883f0be220e416588290a1e145c2cf82e303e6179441684271a6620bc415873107c60e046aa88379ada108a416c2e919b90b2e2878663107e20ec2cf85f11072145c1768d330e62355439986d90e6a16f4784882d093216d415d8827106e0b942f28427105e20ac1f184f708460b2c75686ee906f0e04415842705ca1792416c837070a20b241bc663107e20ec2cf85f11072145c1768d330e661b643308f09106e179417288270576095413b85b5032e12a478848378cc620fc41d859f0be220e428b82ed1a661cc46aa85bd1e12109c417882b07c613dc2118f0d0597135c16587028cc7198c41c8501170212646fd882b0bbe20cc1c0882f07c63982340c4991e12114c27d8323093a1a0441b86990a520e641e385489e2311ec41a4e61885a10742a485ff0a521cdc7308836970337ec4158663107214042ef8833070220bc1f185bf0bc220ec78c8f09170220d4216841d0d921b645ea883708aa1c14788882905c2209c15d85b49e23095417288269cc335dc41f4bd5896a14a42a44b8187020f8c78484fb06462e02331c83b1bf620ac78484f70cc633dc41a84a9105e20cc19183e307022e0623486d50d8a1072331c50f1bf620ac41d882f106616fc1f183811e2a2f54254883508f211ec78c831d032e13dc78482e51cc207f441388290576095413b86630cba1a6430783990a6a2e025eacf15106620bc1f185bf10763c245ea82e51cc2209c41482bb04aa3c4478cc5a310613c566fd882b10660e0441783e31e2a1b2c20e4f15893237ec41584f70dd23c5429b83c910593c5e7428d329e2b145c41f4f1385760954788c7030e2216d236ec6db0d951a6e1cf869b0db93c3e2f88dfa9e1b145c1768eae9e1733e42ff87290b9d36b66d683049e1320ec2c3882e9e0f16ac2bf4efb8a2e167c2548efb1a653bf677e87348da71b4c37c4ea39d461cca782c4a908d63c042da4f03895211a2780c6d30e21395636d8e549dff126c2344efd8dd214e2719c50b1c653bee69d85369df316342e54ef781b603642bf4ef58a5a08ca779cee90bf13bc61f880c701dd0ede26e84e707610ebe1db84e1075d19d61aa830d01da19d41924eef825603d2345c35f04ea196c0cd864d0d1506be24181ae9ddb142c23d4eeb815a19040c34ee98c5603fa773c021015217e2246c48d06993b960528021006a031c30286231dc9000600080889dcb053c0764ee383320ca2770c441087e153a76fc59b08fd0d0e027804d077a0d0c08186358d2618d232dc3f1061a0c92123c6070cb6091a252c037004a063425281af0c9e19142fc84ab03393b2e76586449cd3019c7344edd89ba139c1d94edb8a22391233ac6750c51364633b8306894b0094252849b1b213b6606780f49daf0d6c3044ed589ea38e2769c5ab0a5a06ec24a457789c213bc10442b58a1e16642f242ad856a15dc1564ed18236031c767c3fd02013b3637386809d97193c0d74ec984be15fa0c9c19303510a3e0f080191a2e0a3c763c4730351))) (q (ReplayFast.packedGroup 6 0x364620804d018a3bc4148cee90c41036e5b98b75051e307c13480d9188206fc0628019035211cc23a857f190a037c62380db026a04c46458c4f07e205246c740db837e0b1a06cc1bf16e62dd406c8c7d05420a9463781c70382323c06d8c6881b303645b98b75038a072c0e98c6f18d2323c1558290854f052462742919f1e3bda06cc0cf1f760a4406c82950b36006c7df8c8f1d82321463e81c518de09b460f8107054e320c1e98fbd85fe313a1e9c1c518de349c64381bf1f7a0044006806d0986366c05980c10a5e2f945ff8c89077a0f4a7ddcfbf191e3eec0df8b7316ea0a842d58c6f01b607046344fbb9f76323c7dfc1c703a631bc1508c7c9f7709b40678c1f009e01340df80c5002a2dcc5ba8fbf1dee166c7dd84be9f7f033c06c856b054a0a527dec04f009a031400a8fbb80ca0db41bb837906e6321c6448c8b190a0fc407786250d12196c7dcc391072e3ede0478be481b7036c00c8ef704fe3b1a7dac3f11f670cc46424e4784be391a188c31106ce0cc27d8c0a9072e022273ac073011136760888d9d0201363e0878e751b1d3ebe050817d17fd3eb60638fad01de09b47478c5c9f5b18843158d8e9f5701e4058808e9f5311346484fa783ce0b1a76bc0391dad3e96006801100d90a2668b80f484ff0a2413f857e95f7366457d4fa387560cc26fac039061a37d27d0c1e7097d377e1418dde9a130a0c6844ec186e63b027cfc21b01293e761de80969e83008c7a04f9b8046046c1b08f409b3700a405c806c87a70d74051839700e2366c1e94f9985d61bf27cbc5830b950ad617282b49f2b0c5419b4f9386a60194341865b0722023a7c8c0c904ea03aa35fc1870d7e104a7c7c47305353e3608880cb1b3a03fa7c5c1c1031a067a7c4c1e703be11ea73ace7501d9346e0c38d1b01d93e1e013835f1ae13afe1b78ebe9f0b01dc04a4f8385163ce27c0c5990b2e06a27bfc209041e02ec0474f7d87fa2c7a686cd0d044e0ac27bdc07f1a8d3de60508ae89eef14d45a24f739db22c427b8caf502362d1a7b7c4a314813dae0878d8f818e03fa0b3c5750afa059c0b082b6845b363c1168b5c9eb7151425c4f4f823e045c5824f419ae218940764f3d805a00a41074f3180e6021a77dcb8506062dca752c45908be3a9276cc1231db12bfe57f827516a93b9603381a301f53b161d4808e9d0f116422e8a2a9b1f07340e38b4e975f06346c74bab825a3b0a5b4c45908ba0cda078c0f10c092d8605280ad15a52bee3118ec481e3188c0784a6b802a03d2515c3ab066d198e5158a2e8bc32b3c0a78afe81e7143c079856f0cc61782526c2871e89250e03c809a824f049c5bf81c316d9049e0e881c716c103ce0798435024d22ce6b88643030d049e079856f0a1e10ac2ef40f3928629345a682e501e6272c7b4850f12863ce422c845d0ade37ec19b8f4509ca116c22f8a6b1e82152c1a682c70402092c0868127037a2c3457d8f7308b2116c5d78f4f16b22eac5b4846511652ebe22c845b111e223424e889295f72f245ae8b1f175e2b645b6835f07e207047724a6b85ca03cc7478f6912863ce42b78dfb161a29ac3458bd694d7053c7ad8ebd15b5250e07982e508b611744a1834d139701a44e5494385ca03cc52685db0be210e45a48bc70572116422d8efb176e0ff44a188a1113a226c45285a11d0e35da4a1cf69178e3bec1fe803512863a645e781d914d6120c5b54943978e0d6408f8f451e6a08045e78a6b09062bec4a18bbf1e4314d45bd4afb88b6117c5818afb15ee2be405681d10a6a00940ec81bd0426091a77dcf691df61a2c5e74efb9df6342479a802900f62c7401e80d71a8d3bee5988b1d029233b45844a6b88b2116c5358a75095229ca59bc4f31df51a2e22c845b0d15293621e850f0ade29324e5c06b058d03ce079856f0a1e272c526c4310bbd272e21e80f2939304ac07d48bd948a126c526484f939a272c24e89c88d77040435d841281e703cc7b78b988d173cf445e8181894612a445940f385ca143c3458f211ed606047b8884f166e176c79880f2966f0b940c08f210a1e1a2c7b88f6b166e3dda7b8c4e50ade17c42a485df087e3d5a0c0cf6b166e1a2c27284590a1e3dc42f8854b03022c341008f73116d3dc67b58b371e420b947bb85db1ee23cc479a4f77961a3ca47b882011ee7053c56d4b379ed60b94790811d166e176c2f88f711ee62cc47bac0d101f13dce0a58f3115ad3dc64278f3c966f0b942b78dfb01f603e4030801501a2023c59b8adb179b052c5e64f218d162f5c3458f20979b029403980870c27184c0c3468b88b2116c34585f109711a2e345845908b612fc0f28f288d170dcc1b6837706f201ac03482e51ea2139422c845b08be143c25c85f10a9e080412580fb037a2ec45af8adb179a2eec5e18b0d16de072c1cb818d0d153dae7b58b4c9edf176c5c84f6d86de3d2a7b5c5db16913da622c845b03ce12fc03482c69e8b116422f8f2a830315bc2878f450bbd03ce0c080f31eb13d9e675865c9ecb0aec7518d629ec70054047484f8576213a7b0c11102013d7e34486309ebb00e401a8b169eb7052459b4a2b88b2116c515849d14513d665e385b117213d5e5eb8f55979a16c45cc48bd88b2116c45e849d11693d4e16984d908453d4622c845f03c206a27a7c3f117613d365d883f11799) (q (ReplayFast.packedGroup 6 0x31040d0804f006a008c022801b16e62dd41f88fb5190a0e9419a8c8908c211c405483610afe35c430286310c8e3e2c637848f1da21a1a117c015002202e4047812519160fc4642821187563232092c379091503be00d8c4f0292053c6238be5191a035c620804f01b2322c1e9844118b901f605e83a900fa1c2206cc3f11f6a0eac64240c180c231a460f801501b2049462080c1189e05240a78c4717ca32340778c8b026608441b0835f191232141d28ea68423043c01a8023008a343a099c09d015a3af41d48c8881df043c0628133098204d43168c7d0c4609d40774133821e3e942208fac8183307c06c8125188201846348c8d02663e9406081a18886322a060c0c11912027408780350046011406283611ae21894077826d04ea20c463e4133983e018406c81251882043c6348045018a04cc0988c8b18fa09d407786250c960684741846118de0af46938c86840f081c2718210824b004406b8c47029205346278be5024a366a06cc06506a60db41bb837906e6321c6448c8b190a046c0278c4101ae03641538c46809f0de4645811b06da321c1a980c50552013a06cc023008a005406b8c47029a2f940b0808f17fe0e4468d4061983e008c02280150022036462080d7188e0a3c0308c4f024a15dc683822f029a2f946468d9b0172058404783a91dd20db45ff8391191232146438d1b814637d2683c01b1d8232141f886759f52322a117cc1f01b231042bb810700c2313c092828f008a031400a8011001a08bc7a08c85013a01b46838377190e322433a80a907223eda2bbc11b0232322c155c3d318f9041e00d8039006e321c2bb8c6e80c3006c7c080d9188200440068061055632241bb810700d90aae06c8c4101ae311c60f8d1b191604a41554d1b815a052408b80c51a35018660f80d91882035c6238149022e03140328061013a106c6458d1b87e2346a770c3f1087f322c21f8c8c851f006c1a9828f1d8f0d2c6434e61826603047d24d0f8bf21b0e31584c1818a03fa237c36d0695036606c8c8706da104e00d834a868702a46444329821e031400c830d07e20af4778826d0352118419482a90d050af60628621055318ac76740d981b20a3e1aa822f1909036660f80d9191609a62158c8c84c70ea4646422f80363b0206cc01900363e04768862d0c46043c2488ef108c209b40d4404f821e00d4022801506ee0dcc6448c851dce3e4c5f24045803206fc02780d91882011463e81cb03a631a4647822f06da0de41b98c87191632141318c1f082609b40d484610921098e06c8c41008a31f40e98c8f045e0db4643837919160ff41b98c85061a0ddc64481cb18d207146378b7316ea0a3c1548c8306862ffc0b48fbc845f011463e81d3191e072c63481c518de0364620804f009a01240df80c500362dcc5ba826301a203541478c470ad6123c1348213097e0d34230846f08ea321c642830d01fe18b431886850c3e0c9c7c2839117fe08bc7d5820c84c7011463e81d3191e072c63481c518de06fc00c801b183e3b0464282630352118423782bd1a1e1b0c73084c09a1f011463e81d3191e0364620804f0036322c248868781b6321a248c3f1061a3b447af8328857b006c0228c7d039631a40e98c8f1d82321460f81c518de0364620804d090212446438d0f1916104c1fe82bd0d0d343e0228c7d039631a40e98c8f038a31bc00c81bf04c6123c7638c1f01b231040248b7316ea106c0998c4f1dc215fc06f8d0e9dc30364620804901ba343e62381491f19122e0998d9a84c7006c0228c7d039631a40e98c8f1d82321460f81c518de036462081bf04da098c14a8d0f0b36124424584c3190e14142098c8b1cc33b846464269803206f41348f068d87122c0de852b098118a623a84be88270ff4027804d1de20fc431486c30825345e7818412854739840c340458036011463481c1039a31bc64782a30aef124406d4477826a3e9a151c04518d2073464783d3190e322c06280d9188201341fe81010c5a1a143118d99008a31a40e08c6f0546073464782690aee345c642830d08ee013c0268ef107e23b8a68bc04900362dcc5ba8373066a0cc423883911a2e15fc60f80df188e32341d58be51f1f053473a4577808a31a40e08c6f0546073464780d91882013400d8b7316ea09b42bb859b0516307c7788c850c7b0dcc19a404581b2310402680c5003601142d582a318de071c64783d31916036c64383fd020218b431186850c7a09b41438c1f1de23e067608c848c7b013c0df80190352118423a8c85061a0ca41f884779e72307a06dc36d069901165ba8b7304d2036c022857f037e09fc06c8c41009a03146928c8b01fe00640df81a908ee32142308f81191a18b4342804f1f06307c1f8832b072210a2022c0d9188201340df80c5003215c406a80df183e311c07f862d0c460114645863d1e2209b407581491f52313a788cf11035118f609a83710835011602680d91882031407f862d0c460054022826d1de203ac6428149189e3ba46464045809a036462080c501fe18ac31e862d1b3201240df8015003206a42858479191a011462784738292061a022cee9008a11ca774c14d08e711cc5f24d8f97ca3234239c0b9054b0eac04740db854a036a1e9c13505550a965b98b75051e307c00d826d058a3b0464282a519160aae1bc841a854b) (ReplayFast.packedGroup 6 0x313c0998035016e18c4011804501b235c4642800700d6006c1b18357191e321c1a684b70c7902de0628100816300d402280c5003604440588c4701be03740688c1f004602dc64480ad0262375a05bc0b1188e034460f8111018a00540608f610c5a188c0768ee1020d02c60628f610c6619540588bff042202da083c107190908460038063008a005404d82131f5e320c17f8c7d03b2077c6378c69025f06340d64125990e120c64740b7806a04440628f610c6202dc6ce40d9804e0d746b840b7800e018c0228015003605240a58c1f17ca323406980d5024a023c64283a9004e322405680b6816303147b08631022200d40038063008a005400d80a1016205240a58c1f17ca323406980d5024a023c64283a9004e322405bc1311ae102c605080c51b39001e0588c89087e04bc00d8ec701b2313c05b8bff0142001c0678c41022200d402280c51d9e18c47c38211190904be06c8c4f016e2ffc05080b11912001c0678c41022200d402280c506d20dd41b78c87191632147678f870c6102de0588c89016e04bc5f282631f5504be00380cf18820364627811101a2311c052814b025e061a117c37500d904be1088c85004e001c0678c4101b2313c0888035008a190432186091f0e0d4c645812f1f4908460588c89020f006c75f8c8c816303646278007019e310406a80d3008a031400a801b026203bc5f28107004e321410880b10249084600380d9189e02b40678c410222034462380c517fe084464383d5034108460838027190a006c1b38331020e009c64280c5008a001c0678c4101b2313c00d80d301aa04c4077821117c9041e00d800701a6035409880d9189e02b40678c410222041a0d0c0771f3904c61a9836306ae323c0988c8681df0084056811101dd04c65b98b7506ba321475a848d0afd03666468449192102ce309808880c318fc0c340078216001a00cc17917fe00360508165189d001e0068c8f04d2322c1b28061183e0114062801b188200d400c8007190a0fc47a08ebb07fa321c1a5836903423222003c0191882003464782691916018460f80c5026202cc6278ebb06ca03640988035000e08ba06cc131006a008c02280c506de32240568dd6800f32341b28023008a006c7da80d907220e945f28c89014a3b9c76b8d710d1e185435386c101120f5c20b800709460d1a117cc8d06ca04c401a8045018a006c6438367062203641d28be5051e3222098c01b07fa321c1b3834a816700540598d8e824b0a9464640b3845e321c1b38019188200d40068c8f04d2322c1b28061183e008c02280c500360a9c63e81311f4a027405986051e822ffc6cc8124854f321c1b38365008a031400d85b1054e3ed41548c89074a3232154c035051d0a9e07686bd082908be00c8c41006a0034647826919160d940308c1f008a031400a801b045e3b44316862b0c4603b464682a517ca3b9c644836f074a3ed2117c36500460114062801b00ca027405c80b31dae3d045f28bff0c2a04967da80710722022200ccc41006a0034647826919160d940308c1f004601140628019190e0ff40928c4f054e3214117809d1bad0a9e1348c8b001a323c1b28c1f065231a42328490845f08bc6448291888e3232117c00d191e09a46458061045e307a147ceb71dcd08be01a8365008a005464682a517ca3ae47734125991e322c1b28015029e03040928be5191a0dec03282a48033310400a841300ca0da41b38c89190a3ee400c81a1815a04cc627401984d2322c60f83f1006a0034647836500c2008c02280191ae2181431286851de20cac136846108ca06a4634413381460682092c023008a006c0a4814f188e2f94646813301b2182a083c045018a03be01a8ef28183053c5f28c8d017b02f4762404f81ae311c0118045009e05845ff80a31dae187474b4061983e045c08d8675189d013e1de817917fd003660f8011001a013c08b811b189e0494645404f809e01846348c1f0182322c1bc841b025204d46208c7d04ea031414880ea818300340278c1f008a031400d80c101da1884312864f0d1203bc1c88211190a0d7c32d832b064a321c230800906da349c25f8c6f090206c2077cc1f009e041c006801b01823d8c02280c5013a02f47cd8c8881830fc46428c8d06e63e8a006cc1f009e041c5f280c101de0034645811b051e0314022801b045e3d041ac8ec6851f0114062835306ee0d0c7a0400d818a006c1bc8eb5190a0034620810f01da1884315810f098100361bc8107008a0314008800d025201b404e828f1e820d541b58c86851f046415540ef983e15dc5f280ef045f029404f8c4f034305a45ff40ef983e013c5f280c101de0e4408380c5008a3d041a980ed0c4218ac00d8fb306a6006c5b98b7506aa321c2468ef709823102077c107018a01147a0835301da189430b8011001a006c5b98b75011201cc0388c4717fe035c06f80dd188215fc0778c8b091a321c1ab8c891cc202dc627806d026a31f417f8171190503be06280451e820d4c076801b057a123464340c1820e013c60f804500360304645811b07e23214646837306620e441d28c8901520d8404640c1809e01846348c1f06f2030462081290835030608780c5018203ac136827508ee31f2060c6c30c41013e0308c69183e030407380e901de08bc5f2814d188e323406b80df01ba)))) (q (q (ReplayFast.packedGroup 6 0xb52693c40907e90b562e086c90d9e1c146bf84d705a90fb62c383ec9a3b0fc42dc4d1b87c6322a66ec38119b9345e28d8c46988307c41e983298a2207c422c834b034e0ca21e9c4590a160d2c6208d0686630e142124207805a00a41034315869638cc1e98315066134562d18e369a1f36b41684d07869638cc198c373066133d62cd8e3e988f0c8c6234ce78b4232167698ab299070b7c5c7453f83e635146428ce70a8a14fc2f88cd712c6233c074850515760aec2c38825104204dc6a981fd028a050c54f8d4707c6342c1be84230d921abc33086d907f209f413c831d0ac211f464185b499cf32142f88cd703e635144b188cf15760aec2c3813701d214140f98a9f07c628941c284230d921b3c330863b04fa05540cb8d4e99bb34a46434cd785ee323266ac313071d32460f9826105be0b6a646c2df1c25322e1c284228d8f14643634c898cba2acc22a860e990f0f8c62e4c85851e17ca641c46515552fa66258c5502962fa263ec6db0d32374a637c4f31e0931a654689e318bb0e042114c4f9efe01ec1074c4789e612a41d186d30a71310618984f09817137427383ac97ff0c4c19b4be58b2213cc25483e306460e0423486dd08452f5628d853897271c4432f8278971f0bd466b4b8d90a60aec4664b8993da0aec4954b7592aa2dce15d8a9c9287233445288318b46209e20485b68dff12a437a46bd9d1a168c20486bd0b6e110437f870e8e1b06ec77a470985fe3142380c5ab1cbd1bfe5c98b8f0c1d1bd62518aa28d870e8c45d46c1810201ec1d946bd9d1a168c20485b7171a2e2474e46b987c6108a347c1b701b11a262d085150946121c6f685b48d0f16fc1f187028d0b142c0fe847b08fe0dcc66a46759396379200cc5870031196e07485950d921b3c35786610c760fe40a8831d05fe395c23f464b8b3e169c51744db8702136c3778d7f0d961c32323cd4307ca37e439841a9884e06a2321c4a90b0a13cc25b8f1d04761cd472a82088c7f079c1b684c28c5314142a746258a5215346dd8dae8c2f06ec2d58ed3055e184e24c82b90b6907d612084b681bb12a406e419583ea06dc0ca452189f2162c23541b183d611ac23485b50b660afc160835f03361914323864f0c0a08fc18480a11d12087429081b081bb146c06e45778702388c6e045439d463c72267c5850b162962260c1e7098512de28b84f31e3a12a477e4491930e224409f8a38891b14b476981bb093235ea155c71f09a60aaa245c1f319b912060f8850509e111de25d846f1da511d62de852503d60bc4377866d0d960b54239c56708450b5e28781f305ad0f767018d3287b70f6c1ee447189523dba076c35f01d911b62d18de2869f01041a7412586ca049222bc58d1c31037627a80dc8887032c6ce40158b3e0052077c0cb01dd10fe0888472882f133c756441587c633d20d0c0a30341104e053808a87ab028c7ce43d388b2391a1d4c1151d9d06be0e381ae861f16846f342e188ae0c3a0cec1e1033904c60f0813081830b8406043a583823a0a1d1c4f30a850dee28f870086d713fc5ea436785c639ea1b0c5a50dfd0d6608786f4844f075c113412b82563b0a1a9c03318150d361b38f088697166c710434386ce347219ac241064d0cae2c48d6c86533b6c1d1820a864f0bac6d68f98857b092c72542ab99d60b32154c2e51c9d0a9e73b8d32852317f42e6428f85c6354a145c2ed027e19c416842699d46179a131cd8105a508de6748d3284631b9c2434211898a133475541d985de14940f585e90e3e34cc3988669059a156c2e641d583c6339a0bdc12d02f506ce1b080af0bf106a628685e4833b0dcc314417b9f060a22099c035022a1822098c475035104960e981210c11041e282854c820b09547cc8f6704f1040627e8381073103b668b832481bf0dfc1cc40dd848214e204bc6190c56025c00280fe81b308dc274823081ab146c11040d38a0e3c7a060cd150b32138c2f240b78e7217b203ec5110759013e39386db08d901162798efe803316a42048826802b160c706400d8682127435c40099ae21b0420b40078012321c003806b08250026003806700d600241ac80b6801303040048c41019e307c06b8c47000e00540068c6f03aa076c6478019029205346278c8d17ca01f40278c888033002462080cf183e008c02280390182001c0068c6f03aa31a40ec8c7d01ae311c7c88625003235c2006c00d17fe00240bc8c40801b0024620800d0012310406b8c4700ee00e406080cf183e008c02286090c3a3e7c0bd8c828183002462080cf183e001c033806b023602da004c00700d6019c00480b78836322a004c009000e01ac00d83fd1d8d02c603880b6801300240588291189d02de04f808880133224004810f183e044c63e80b1189e02dc0628104816f001c0f38c8f03be31a40ec8c6f00d6006c319864d016e32142328f8b04da272205bc9c906620cd4145850908f5002601a8007008a031400d80b7183e034c06a8131001204043188d71004a3b946344009803602dc60f80d301aa04c40038063008a031400a80a901462f945ff8fab07220404319862d0c9a1a140608c6f03aa076c6348c8f191a0a946428465064e00240ce40c1818a028c5ff80a917ca04043198655000e018c00a806b008a006c4a1821303e206cc384848103c20d3409240b78162) (q (ReplayFast.packedGroup 6 0x34c2ce81fd0311167664d8c7f0e1a19d223dc67305a90db6182867b0cf21ba43348f150a710c4637f85970e5d0b8616a808b020602fc495885312aa13dc5f585870d3604fc36586c90d9e1ba436c8d7f0a72134c28a82d305a22574129836c85ab022c08180bf0a5e17cc2c382d50576095419a88e50b3a0b2a16ac8d5125607ac28d84f7188e256c2cb850701a6214c16a85390df2355434d895485ab214c49585c1093211ec0fe8b7909b62552045c103017e14bc2f982d504822e3411d858703e2022c15d82550f460f8c18886370e2216d42d086df01d20b8236fc1f10f4d18de12a82bb0b0e197c738863686230f8c12a85870932128c1888ed3143203a409f838504f21b7c2114b938b0e128c1888a7901d22e4c35e47a38576161c45880e904f2199438c8c190b6a16843d18a929833126425188dd9da62a4a31bc25503e218dc3d3c8c30f470bec386408b87220914121823b0b0e1e8c3d3885312aa0f8c09f8937070a108c36486cf0db218ec6bf88dd17d616d42d982c105fa0c0c20782d102a618140f78d9901152fae24c84a31da625725f4cd550cd22f962118bdf89b20b425c6c58711aa0b2c15d8255106303a413c86650e32241435ec58710611a1e1f08e348c6f161c34342d5817e040c31b82d50ce51a4e24c84a31da6279a1a4c5191b590b562c382d512562e2443a89df04aa03a41f182e1827e09e45f2865c85ab14bc2f985970c6e07c428785870e5e1af416a82bb04aa03a413c865d0cca1b1438c869b0b72102453442d589ee090412282430476161c3d187a712aa0f8c09f83810d361b2c36486cf0dce1ba436c863b1afe23742da85b305820bf41818409081e0b54168815100a217e412d825d09a607bc1f886930c9e17d429b81ad05c20f24243834891bb15842d082cf12ba0ba438646bd8be6165c287858710a62e34458825511ba1af445248dd90a6272c1798197065619743dec6c50e451cbe24c84a3062211ec769819712ba2a4c195869b0dbf1b1432e4673820602fc37f852f0ce624ac5c488750dbe277a339c6ff0a5e1ef433984c112b62a3415d86df81d204fc5e68c4a8ce7161c36a86df0d8a199434d895516ea18fe12a8e708c6f14bc2f982410b0e235416588e5057609542cec0e904f21974362872e89830c8c1d142f388f611fc1798de483070aec0c18c9e86db0ba42b08616820702fc1b68102888306ec15743118932128c76988c285e70c4425d4183830612e465a41839da618fc25d410384be14bc2f985990b86143c07982b505ca11042138449088a0c54179829505263b640d182890982237437f8c8f1962316c6598c45194207fc0c18409081e00d408182bf17d618ac77344c1898219cc2978587027e16742548c8f189a39a476142f38a5e0c5412f82b9058a18dc0f888dd0dfe2f7c0cb828717d2277c54684f7188e0bcc191851309e22ffc62c814f18552fa62c383e3027e2fa44f18c6909ee1b2c36486cf0dd21b646bf85390b6a134c2b082d297d313cc2358c6f0daa15845f2c6c519d63d4a5efc29914d63dfa37fc4991da61bfa46ec8750f7b22ec6ce88868c6f130431b8673921e277c68b8a8c8c6f161c09f859d17ca239417581eb1a1d167648989e305d63372260c875107e345c45d436d86da02fa1cfcedf052e038e18e80e307f10db6120823b04be14bc2f985990b86143c07982b505ca109c22483150c6e065c1b681a3052a038c76c8289073e12a4260830318b50e7e1208913073e3b4c18186ff18b50a2625c84c30b5601a414444c189e6161c254846b0db61c5c637830f0abe16746dc82b311ca06ec4f3436d8b32097c11d82410a1e0b9415a84270a5e170c18a8637032e03cc2c382b9050e0e7c637836d0b3a3e5413f439f848208ec2c388bb12262a344f181f1027e0e0427b820d190e021436586c903521a6436c839d073e14d468e436d85720904297858709e612a423586d50db61b1438b85b90ce612e4260836d09760b2c472872f921e1a6e09f8c868ce730bc1f88cae8c6f082414c81f101c62394489890f07c636e2197c5a30e5d062e0568442831311ec23f81e5062212ec669406d810a30840a78c51089e0ebc0c58189065e01b2179cc4709a20c8c34d83a282f70a7c0bd41a9990e18dc0aa40bf8a5e17cc29f850f0352366c2eb85db124a219c07482bb0f7a1eec29788dd05e604dc05f8c7f184a08044e48be8817f1ef43dd852f017e26a42548bcc85e7312c4e58e8f1e7230846b981d5021a39a40848c3b04260bec60c84091866040c17986730c65237611d824111ba07c417d870d135625fc00c8998979b272c79c84c1187902fe4e58f391f1230841638201017e04345ef8bcd183536e62c38323074636e41fc4dad879214da6cec519095213cc19183c907461b4e36985369b3714fc0d489250576219c074842f185b327c79c8c2c835314bc2f9850f0b8614fc2cc82e5035225b44d283811b360c544d48c470a3225fa18ac25f069638cc18a8ddb1f1216ac6694d9b92da13dc2c3823b048223740f8820d1af6082404289a9032e12a4191869b08d5098e1318c869b1f108c26a87049897312c7ba8c249af7069c68380171efd35b60a683f89a9f06ac15c82ae8d0f11542d086869a53126471946ed8dda1be429c4cdd87c6146c0f585c109ee321c66e855d0aca) (ReplayFast.packedGroup 6 0x159c2b083f90b6a0c7424c84650e2d1a4611d820c8cf319e4003858d0b9a1c7c36286908cf319e4003858d0b9a1c9438f86c50db207cc39787a78ce6346a3d1c57504ca0bdc6a281451b46050c6a3472f926e288c15d86bd140919e664880070b1a173438f86c5026e390a208c6ed000e163433c841113da277c4958b8907c6173439286af0cc21b6443a80e904fa09e41fc81970ac20c742da85050932119423e89e2882319e400386ed0b1a13f42e587250cc21b642088a9d16ea255445880e904fa09e40cb85670ac238042da8505063a0c8c24c871788fa2a32384c673190d19e633c8cd712d9056e2c6815b0b9919e6003858d0dda173438f86c50e4e1b6c27e84110cf2269237fc71f0d8a321c1f187250d5e1c9c34c86fe882336ac003440f881e104445946ff9ada399a33cc50503e6324416f8c4f1af604dc0cb8c870cf11bee05581d111651be624c823b0a991bb600385c70be51b7e17d848c8d870f8c09f84228d83135c2b282cc8d27121c63f46919b7e25fa342c32301bd19ee07487a48cf33904546467589320c7423c4673826e35122e8c4fd0a4e1742336c5270ddd055674b811d02a9196e09f8d1a87d716cc1f583a28ca733ac36283e3027e2f9231bc14907e917ee16a85d989323b4a2dcc4ef041516760d686530c6114fe1c0839c8a630c8c1fc44878e12324a23dc4f51df10f3e09b8d1a86db145425185a1090d0ca6285847c816701cc052814b01650c5617e830318bd0a8e064811705450c46011802707f106a625185a10b69056e38f86c51c8501b62cd850b0629001e003806d0be22aea0aac3631c55022e28c853880db001c55b806d0a7e26d455d84270a1a022c7458961119a02fc54e80e904aa0f8c0aa82d31cd6136421186c90d9e198431d827902a30bfc0a8415587c619ac33786af0bfe18e41fc842302aa0c741be8085076902fe09f8a9c8117001c55b806d02b62aea036c007011617cc4b088cd01d227b429f89b504aa3a2c0368a9d09ee0f8c09f869b0352098c36586c909a61ba4357853d072e0fe2036c00712c2233429f89b5153a143c1f1813f0d3601b405f8aa90b2e196a133cd55190d092632a85fa832b099c0ca40bf990e3604735408b8a7e001c4da85f30b8616644f688cd011617642ed8a9d07021a6c0c186cb123e1b6c34c81f1062a374c554408b856a17ca036c3230b2213dc1c0869b0d961b6c34c8cdf0a6a0e6200bc3230b22114c1c084f70db61a643778cdf0a620e62003c06d0a7e022c00b80070be22324124815b017d0bce09f82888493161c15d825501d209e433287190d7a29f20adc4270569040e0a48306800f14fc036808b0b82161c2f9815b017e0aec12a8103064e24844678007153e03a42a283e304f2339c7698c8882b710bc2f9853f00da022c467815b049624841248a9e85c31344211415b8206005c2f9853f00da022c467850307b20e4454f83e3027e2df464b8c490d82051c06280d101ae308462180e701fe18c434883cf070a108c36486cf0db235fc14489210a5607c419482fb046a1c345558c9302b62acc384830e85130bac0f582d08207005c2f9853f00da040c045423187e2319a081c23b0a060f642c388cf153e0924490852b03e2153424c810305d20bf43868233156606ac2d08a250b6a147c11887168207140c11d89210a56153424c813f07c6207c411810307c604fc5f487110b0e0b3c168856109b216d42d98423057e0b04181840f0d9e091c31d80a702a509260f582eb07c604fc16881039c0a19ba00dc2bb0c7d001e17388cf000e03a407c8c1e802f10bc00b400b801618c200bc53f00da022c2c380170be227ac15a80bf0576095408140178a7e01b400d89ef0be614fc036808b119e005c54f8183049624820c1c2eb03d6069200bc9ef119e005c12489208207232407482790cba1b1434d8a98803702fc15d82e7119e03a461640178a56233c0818d071882005c00d8147153e04fc599410393de233c2c38aab064613ec081818284930bac0f58a9f034b04fc34d81899b020b420c1c4690daa1b1434d8a9e8207126424e8c84817f258c2f8895e811726dc2f889b080db10bc08180bf0b0e022c03681a5057609541798183099a134c29c86fb0cc21b6413c82d501d222920c1c0bf011614bc2f98103031201b40d282f30306165c06982bb04aa0b840f882e90a5e16740fe86851bde11da0c1c1f10a5e17cc07982bb04aa0b8417485c10b860c44169836d0b3a060c12485d708f603a45e68cab0512309223dc4f308a6221c4588519070a1bb21b6c8bb065f04fc54643118b0e19b433586db0cc21b6413c85b901d20fc436142f384aa0aec24c8ed3172506964298beb065e069449b8d1b12a9069617986c880db02fc29785f30b0e01b415d8255066a20c4165406d817e040c04581890a5e17cc28688d510a60bac0f5851b0622256c2cb80d3065e0b440368e2703490cbe09f8954834b0bcc335406d90a61ea43d281fd040606944aa813f17ce31247ba806c862313cc25485390df60bce36c82d512910b86182836d0cf213347a442d58b0e0cba0c4c52f0be602fc081808b05aa0b8428782bb031221d434989df01d204fc6168c4b0bae272c79c8bcd05e607f461041898a5e17cc05f810301160b54170850f03e2095415d84f706220db4174847b0b2e))) (q (ReplayFast.packedGroup 6 0x8dc3794a138b3616645558a8b142629bc529c3851b1d292e2cf8ea3189d290e28c851b11e122f65218a53093a292a238c4711179291e52a8a590952291a553c4a309362a9a137c26f189d364e39186dd1a2926ae12086c6933b13f42af85551aea33ea4c8c2bb0b1216d24bbc99d13220e144bb4991932226ac4bb8d8f8a46191a6bdc5170c8d35b62cf85e69ad733245ea4baf83822eba1b8c071012907561b8802f007602d40ea443f814210fc6cf8f84994f0c046534d698a060f642a64719800e37ea332c6650e321af2693c49908f934761f28cf88207040c13c4d078a06341a0cfc1c1033d311622c8c448e5f17143974be78b862f9a0fac2ef03e9345e2d38c889a2b164473644898b4a1222190c5c306411e8e27687a299bf164466f44cf8b22133a16bc2e305ad343e01b8ef284e3162413846f1893212742498ab2898f3c0418743af87c61bc42e584c709961c143648ccc87170f641d983af1dba0e2c31e88349a0f0f642a744d78d921b3c3828d7f09ae0b4a682c5991b9d33c62cc8dfa806b00e401a84028a0f0f8c1f08a68834f141c0d34cef896a11f2673c31d0932375266ec1eb05991b1e27b86c699a70aa44aa4cc79c662a2a65ac499196714142958f269963145c29b4caf942e12d450e46bb822a1aea656c3cd077d19d629b8675073532ae2e0852503d61bba340c5850d01328636c866a905f20bc64442a98a1e0aa264fc1f10a56092c1194c9b9afe1ce433785ff07ca0b846994c9789460dea0cfc18d1d96067a62ec13f18b9323e09f8d8e9913148c6994c858a4a148c4774c7f8a5220d2637c33b080531a626084a905aa275a37cc5870df1319e10883dc98bf34bc6e040f7802203da27fc52909fd316e2948c2a82b7161c0ad4c5989ea172a07bc05301ed099e133873082ff00f401d817e8de31c9438f87050d8a38ea27fc4ff0de11bae0f586ea98a3161c6ee4c4f8b3e1c82626c6f3189733a46a14c498a2e350a5bec5bf0bce1ccc5be8730988f336c78e4c4588b612e45eb46f987c21be21f5c5a307d5310e178852503d63aaa1f5c58707c210243078d9284df12a4279859f0b0e1cd439983eb0db61b64235826f0b6910761fa8cf108390fae25484530b3e16f42c387350e661b6c36c83eb0e091bc625a854a8dd7149c1bf86ea8cdb0e1433644d587c603a42c38255027e1bc421184d909aa33bc1694c4189d2083261fc3c7078511e627f8478987b33246758f1a987712741b044898a3a1222619ce1f0d7130be3948e30985b34142e646f184aa161c36486cf0bfe1abc3308d7f07ea09e416985af09ae1bc2615c5a308120f8435b86d907fe381c16a4c258e4a3702611c4f30ddd308617d8cac983f167c5ea4c19805a00ac14c4beb8a460dfc7574be78b323b225eac2ef1ce52f366ec85ea97270ba464640e38a16038a5c6cf1d1b8a130237fc3230dfd2e2661f8cc707e2330a5bec7051aaa38ea2b4c5bd0ad12de619d84ba8c271704334861296eb1b6430b4b338e6637424f6c2fb0c2d278e28b84f507b9105e12982cc87db0bb42cf85bd0576095420b83ed0cd719ac4f14569882e15a43828d7f13c71ccc78d441789ae105a4a1c49d061e37b41b0492b81d230fa417c82f0e6106de01f85c50a0614ac73c81f7036e050c3d18d6891bb167c153c52505de0a9a397c52b1ad5120629584808ddb10246114679827e1092309c6c10e05104607e841089170b8c24544118572344a1cfc31d06950cd617180d28643143c0798e44854709045ea41b1848206c213ec2bb066906c628d853c834f00bc016847e82b70f84693410782920a8a00dc3e11a29001e37680070cf20f640ad8a9d003616342e68725121e14ac36c824b020e126415f401b82b609f4003858d0b9a1c7c675828905d607ac166825b0ace22c409c813d153a1c94330801b12aa1cac30086d90d5e069c0d882bf85aa29a20d8c2bf05821fe43fa84990b6238cc1f983f5151a0c7c19081490bee0c2411f8604834f1af4534415b800e09f42c683e30b9a1c7c362815b083e04fc466415b800e163413e85cd0e3e1b1439286d90cc2056c0d3801b0576250a0d3c8530cb61cba0adc00704fa1bb433c858d0b9a1c7c39286d90a060f640ad852b0496153424c82d50d8a229432d8a0482b7097c136858d0b9a1c7c67587250db21abc1f1850302b604fc41f82eb03d60b342b081b11176166c0d38e330c260e7a0d8c1eb0b1a173438f8ceb05d60b3412d8561027e1de41f187250d5e0c4439586010db21c9c32c86db09f206c424c849d0822230a418c4550a3e0e1437744118a5216ac2084679800e09f42c685cd0e4a198433c8a9d1062255400d88b090631bb433c89df153a001c2c6827d0b9a1c9c36d88dd121e20c4546850503e2092c0d3820b1f560bec6c348dd8b1a173438f8ceb05d61b042e88a0e9063337c24c849d11b9104620881ab1b5d1ea625a8ed28e2f115472646f988120b5433a83f28cf3001c2c6827d0b9a1c7c362872310ea196c4e1441189321cac30087250d5e1c9c32c84110a9a16c411d83f50612087405082a281c7069c76f80e319e916b6357858d0b76114c66f83230e0a16b41f944118e56180439286d9060a1be42da427d8dda001c2088679134a2a74281858d19ae2dd44aa88b10b9a03a439286af0cc21b6413e8279032e) (q (ReplayFast.packedGroup 6 0x1dc0d58ca28447240c2048c2b14fe246203bc2ed044634b4019823f19ca310c06680770ace096c18f8023004e0fda18fc6050bee0c7c1f9480b91f2166453b859911f2202c406832f05ea0bb473187330db21adc39a86590372167c2de819f08a616042b9856b07c20b5420086bd00361c146c284ad095e0bec15c80fd04ba24546e482b301fe07ac0d58631043e08fc6b848f9865e0bd41768e630e661b640dc859f033e166424e851d183e0b5417d890314ce07ac46cc28b11450bd60dc832f033e166417a8cd712ee12746bb87330db20b544cb42f599ae0cbc2cf82f51cc61ccc36c87dd0372067c2cc856b11b607d44d78c5b132d1f762c0857313d90bd60dc832f0b3e16642c0857305d20bbc5c988db0c2e12ec387833b0d5237cc4cb41b9865e167c2cc81b90bd62f546bb82ed11f2293c17a898a837323644ec832f033e16642b587350cb206e424c849d149e14a46d78d69035608ec76988f90a4a0bbc6968cd7131506e639986d90e6a0cbc2cf85810b6a166437382b913aa23e40dc82f7131607ac292832f0b3e27920dcc52511b2276428185990fba1f6c197859f0ae615bc2b6856b183e0abc6898a4f021614a40dc838d09e207cc0f4898b13cb28f4145889493ab0cbc0cf85990ae615ac4ea49d9865e067c2cd85990b0215cc2b58a4714aa313c52581f50e6a0ae447c86e713ab0bec55082ae939f1b14705496b9b7e238e6748a6e91b3335c46c832f033e16644e788e312d6268c6f5899691c7273c19788d90b3e067c2cc856b05da17ac39986d913b2238c4f2849d05aa2752471c59911b215ac0cf832f139e0bb42cf8b7505f6276447181f513d217ac3998c5b13a927662cf85eb0e6a1b6c39984c118a22f3454b89d918b628da5bac32f0b3e17ac39988d90b3210044ea8a37979a299a4ecc9e5179a2a424e7c32f11b2167c0cf84530b3216042b989cf131628f427d838105da17ac39a873319561b6447c82fb183e185c52749678376327a46cc9d912ce2364197819f09f2167c2c085731c7a33447078d4905de0f9409b82dd11e527664b388d9065e167c2c082f7183e28dc15382f511e9259e46c832f0b3e067c2c08c3b1c22259c4ec82f5054e23824b3c32f0b3e38442c0819f187613e46fb8e3d0e4a0ba4177840111fa0bd453048d9833e0cbc5ba84f90b3e16042b98967187638444bb89691bee38f439282e905de1b6430b88d892cf260c636896696eb167c5ba4c6d8b3e356c71e82ed12dd30ee62f8d76983f35dc60f873291af148c29288d6983f1b64372832f033e15cc2b58c3b1a9e0c3a200c32f08120f842004b759b821c7c6648cb8954306ac0dd8c3b149d29fe2cf8c4f1d0a1a0248cc5290a5a246252fc59f19712476176891c94b3169c4504a35931212ac4ca4441999a17fc72c432f946a1104197819f09f235644fb84ab140128d619784410b02173438f8cc914163744532498585de394a197ca9d130a26d42208a5b033e13e42c085cb0e3e1b141978a22942704dc64849a7826e0df435c4985833e110427c8581130a296c54e85cb0e3e1b14466865b14452616220819f05da370438f8cc919d624762f685eb09a63a6a336c19f09f2160413f45dd83d619b2220c59915761664220891d05de16642ee8599130914c61f18530930b2a6c46585990d9a29fa220c59914b2320c4d98a9b14420bb422045dd99ae26ca255c5a71c2111066b387311aaa196c46543cf8a2e17b2197c3cf192108860f582411b82359411042858482146c2dd84f308a60bac0f58dc10e4e1c7c39586590dd21bbc67586011a5a3a240d882a305120c1418481c701460eec2558e97023a38aa13fc3e31055067e197859b1552166c197819f19ae269a0cfc59b065e284c522872d0b360cbc1768a130b02244417d8a5f065e166c488826d0ae215bc2b6856b154211040dd828504fe31d40cf8c6c88230a246be8f96865f166c1978a13082223dc2c085dd1992307c5244411865e166c524832f0b3628d4197859b190626142cf82fb08221334262828b11191046509832f0b36320c4c282ed0b3e16042b98f970b921c945ba8a40865f366c38f8cc908220cbc2cf8a130b3638446434cb985da17aa643cbd5120d0bd617a8b8f050a1102208ca1308220cbc6c7859f0b0215cc39286538db227b2197c32f0b360bdc4d48a130b360cbc17485810ca529c66438d211bed11062b9856b08810cbe646859b1352104445d8a131ca21c9436c8a7112261c7c675832f051129c62c085730c2e168c5384411882232e42cf8a130b020a9a396c52503d60bc43968e5099731044509859b0b0232e44d482eb0ca722ec2e6871f0ca62a3265cc59b197210245384cb98b362a342c0859b1546168450985cd0e4a0f8c17b840114e1122601c80370911297e73b8d628823166c52f8913082214ac6dd441194be001c2cd8aa305f6284c55284b9094616042b9856b082232e40d58285055d36ee2cd82fb14be001c0dacc9f0a0a092c0da854b0a9e0ddc25f4a5f9b760bec52f8a131b3e398a6e2c5fd1ca1297e2cf8a130b3616046e28e110b9a1c7c6648dd114bd37162cd8c8d05da25d26ddca130b36167c70889069b730bb46d1cd331b3f34bc7284d9b9426363e2c085cc882313d41b686b50b9510062c0856b0d6e1b6420084110b6d29be29185e6846f) (ReplayFast.packedGroup 6 0x3c845e7480d88b2117431e480b800e297237acc4508b61bd20b1c163055d1f1e7998b4a8deb1bd4254849b15611bd622c845b0dea2aa214bc535170509d62be856f052e116422d8bd716be2e6458682750ccd1f0e0bb80828e2b15d42be845b08be06f40b646ff9df62d0211ac6eb1abe058627284ed05f63cfc0b082348dd715d42be86ea8de32d2c7bb8b3c8cf71bc43708459154a116c33d8aac8de3116422d84b88dd70abc0b182b28dc3001c52b469d96b611945d6469789d6116426f845d06de0ece1d983368d1b035c7bd467b891612745eb467195de2e9c10d8b6c812314ac048466d8cf61dda335c3770671199e4b0895b093a257232bc8cd11761274461460d92c6233c0748a5c8bcb230c46684a31191176637383608b5b35ac387459b87ca385a2ccc5231ad915c6029805708350fde1c28646864313d42c183f71f2d0b3629681bb059a0c82048c5050496361c2a78091187d15b628785e48ad30e143708da7057d05ae73c81f70a5a06ec380816b0471122e24588c4863f149418f448b891626b454a813f156e15a433785ff08a229ea2b4c2ed05a20b3c26985670ac234cc5f487308917122c48b8ab705de2a5450d8a7b0a7f0f942d3882e891739e409b82f7156e2a5429f848b156914fe29f86f314f515662ca8e7082db0abc0b682b28a7f17fc3948e2f0b9912be1f28c8a892f358c6a58360892b198433542bf8b520afa249c091078911be1f085a70ad1114617685a707ca04fc2118c9b17bd104609f8e1a8807114c611440188a613e46ae8dc08783199c16943458ac6155c2ae85650e290ce622d8459097d0cbe27e853e863f347c18f855b1d510c7e69985551a3d0c6e2ad82d2862f13ec70a42f588a613ec1bf860c85c317fc39b86cf1afe2472166c497092a0c5c23742c599921b141f282e11a850afe28f8d2a84f71654074827a857b0b7c648826119ea2eac6ed42ab80f6007a142c4f91d0102de6bf80b684bb159c2af82f10ce23362111c5670abe1564108c2ed0422319c15585ca844301dc016802b052d08761ff8d6f068a18d407f400d8a3e00320cfc037175d063e24e837a8127168c1a0851f080101de04980770b3229740cf8dc10e3e1b1451f818f13f507ee28c82228337141415e410d8b821baa049c0770b32043454f859900ee04345418077021a16645128d1d0d921b6404982d5065d04360cd832f00ee024c08685810b9a1c9438f86d90d8a0b54502865b1a36284c4cc419b865e01dc04985810b9a1c9436c82be821b01dc45880770cda221a080c31f19bd033628d828500660882049c0770b02067c197809303360434066821d0aee16040cf832f00ee024c0cd810d019a08746d581371922263409f8896819b12bc24e84ad04da279c409880f14a20c8c1f184f91bee29c439387250dfe1b6c34c86af0b5a0404733853107e60334054811b1b2d066e0cf832f093a01dc549819b0126043410e807704ba283a0cdc077147d063e68e8a32821b04340cf809309f216ec19784a900ee114c0c78a5715323704393871f0d8a066c2968a1f1236346c2ee8137192226c20cdc19f065e024c254807714ae2a646e0871f0d8a13e42b785d91236066c4d88411027e23220cdcc91134e34e20c7c10d00ee12642948835000e28fc2cd856b09260d341ec85030a9a024c0cf84f90b76114c6e087270e3e1b145198e8d03360df44fd8b81031d066e2b7856d03f613c20c7cc91131a177476988fa821b024c0cf832f093a01dc5498a5107c637f467c8a188213168c6f9409380ee1664197819f09522ae424e8ab30a52126452e8007106a27bc04982f51449024e03b8599065e067c2548ab907b227bc5128a5d09f60f1c2b58499093a2acc6d78529104220942828cb30a9608ec0eb83db0d0a04342cc80771242149c1bf856b065e067c2548ab9093212745598daf03560b3419d8a5d103e208c25784ad04da15cc34b86950d1a195c34e8d150782024c303864d0336063c10f8109058a0ba415842f5833e0cbc24e84a9093201dc2cc825d15722acc29485050a910b3624e84a915722acc29486f084bb067c27c8dc10e4e1a6434283c7064601dc2cc80070722166c2b8842919860d345ff83370672331418d83bd08a205a4609421d80ee27441978cd712da1f0c3e3859913de067c2b58dc10e4e1c9438f872b0cb21adc36c8ceb0c020bd417482fb11ca07ac14282cd13d6159c2b0825d0a52275c20482d50d7a126425684af0582125424981ab0676100c07f86311ae208fc18480a104390bd60cf832f00ee27442cc89ef1b8215ac4eb83e10b46102439387250db61adc36c8c6905aa1af44f58499057214a424982f51a251f76769897688af102422b45d385da0f7222bc3231bee37fc22b4401893a174a1fbc5170b3e1c9c392871f0dd21b6466485390b6a0bf478e431f9b5237da17ac0fd18dd088e2548dac83733b4c4474077865e167c0cf858100ee13e40dc8dc11c1a1c9428e85230a4a1b6447387dd13e906e6197859f00ee06e42f582e90bce148c708819f184a10044fe41b9833e317c03bc1b9065e167c0cf85990ad60bd41768e630e661b6440587dd044614940f580770812236453340778ad616640cf832f03720bd41768e630e66167c36c87dd0446149435787350cb216042b985b30b6e12b425782b90582))))) (q (q (q (ReplayFast.packedGroup 6 0x9d20b1c00502c6116422e822f0c7a06845dc845908b621fc0b2887c8453116422d822884eb3db45a242298a8e12f20b1c00502c608bc22c845d0c7a116c43f845910fa2d2c0b2c49d1105058e002843110f2059421b8033978e0ff458e4005845e09d400280331d0e2d22019c03308b21174562802102c6027c7978b4916822d1c0be81a102da31945a28b43066e18f459f83bd07222d2c09085b1050d00160028228852f2f5c14b8bc2845308bc2188228834311641a64005845e116c1a1822f053209d41178437053a2da41c882af01460d5c0b283d10d4e1a8c317861903420f545978b0f000a0ea2155c0691e950a76061829d05550abe06183ab177d0aae21e8bc2853b116c1a183bd05332da41d58bb68187116422e836f018508a634b8f4a80f7116422e807b0756389415240d7807a035c114427582be09d45a4428788b2116c50a8a11093612846c64275885e2d32127c44f17a103460688f4b00d203d2126c61b010d08be1178bac846b09b467641e38076078a117c42f176108a622f845d00520aaa0ebc1d70452357a113c7110b65083e2be856f03fa0a54752420d814202ac57241e7893a126c2454145828a00fc27284ed05f2362c0a2c57d0289079611087a483c700ac22f845d00fe034400f41e1829e2b1a0eecb15163e120c58b417782ee2d0a0d1c1a306ca0d8c5de41a39d262f220bec45908ba3d0a0bbcb3b09062d2a0a2c14505b905b61418f38828b050c0a28d4682cf3b64158416382c6053c0a58af281c3079419c404f81e6013a041c2bb064d013e070880b0106013c5eb408381c2020c33d845908b6079c25f816706f205b47ad8177046a29720bbce99174905b60f3866b09ca137c405854e81c3020c33d804f01c20ae422c845b02ee079c3358e9902fa139426f816d0a9d05de27284df02ee078c2a684390a9505de74c8ba082cf116422d81e702ed03860b3820f01c2020c15c867b0402139426f816d0a95059e04181e701c20ae433d84e509be059c335816d0402153a0b6c45908b6001c0b6416781060384027867b03ce0ae4272857d08b2137c22d856f1ed219ac14c819703fe153c0038a4914a2068c52d40e1810613b426f845b03ba078416180e1050e0a041068227033a059a113c08303ba07840708281041f013c5d0416788b2116c25f866b1eb60de40b3417d9eb62e920bbc373097d05b65248a5114b605dc6e0416789d6137c1d88bc315b62ec411a816c81c3020c0ee81e10586013c33d84eb09da116426f845b041e082c141824b02ce12fc1b985450a8e015c02f83b1044e08bc1758ba9053a15d42bd857d0af215bc0be817501c108d67a68b0c845f248448988e5020223ea113c9b7135225b4080898c82cf19ec27684df03ba078410780830506204c136804f15b22d745b6822d16160e940c686450c56193c0d68227053a19c45d382eb10ce059c0a78b4a844f3dac58f41e1810613b426f8f451b49077604184ed09be1e8c016805b041e082c16f8d728347131c29041779bd20c3a0b6c39713a105867a282810419048e27684df0415020e09180831e5210bc7964129800e28fa041c04f0cf60584041867b0aea15f41008813055e0bdc09441639b7a2bd2094c57d0cf6020c159822105cd048e33d845b08be048c09481d7049606f20b0cba10a8a2e92094c123056215d42be8162824719ec22d845f0dd604a40ed812280c7019403183388107013c33d80831d4a3d440b64083805a19ec2ba857d02c207741258d5f01060aba0b0c161009e2e840f082350dfd05b67998129169505860fe804f0cf6068c11a87c703460a340fe84e50afa116426f856f06720ddc2a7800714ba1c74524412989ca137c2a5844f0a99048e0b081bc81870e9c199408388b6117c11382b11b2a15d42be856f1d4a07f40ff8295019e05dc0b6808280df2d3c2328b64809f126433d806f009e137c27288d880df01bc22c804f0cf623144018aa9024616c40618b84824719ec5ce80c383fa0aca037c459009e19ec24c88c5056204a403780c3049e2012061c45909ca137c1ba88250a9101be126867a809f19ec47c824d08b6013c558867b0932231440888f91b2a0ac403784e509be208c2a482751eaa030c091822e80df07f422d881f1749013e46288f90562116c40887150b1613e46ca867b0a5e15f42b7849f0cce245475281fd03fe077414a80cf0246351c1ed806f159e2e6c6e08e5d072e013a48ac66716aa231447c845b10220acc33d4667832e231447c845b0562204433d8667056736542ba857d049609341008d5f05660aba333c19708b615f422c856f05262e143338ced15fd23e647c867a9023204424e881c91f3126426f84e51046152a462c4990cf6139426f845b118a152c40f849909be19ec27288c511b3152c22c8824918b231446c867b0932137c2728549174a07f45af84651eda2ec246cc67b0932137c27288c50a92078c22c845b08be2a8c1b48bbb09062dbc65981bc86d315d42be857908b615bc1b4834e918b11644118825800e2922411c45b103f001c528849d14b51f0e6db8dc08e2b116422d8aab1566127455d42b18aea15f422d845f0562089c75842b38aea13b42be84df0416204c125824d05661c5408587c2902713b426f820b049609346af46f58a2a146450c467b8cf61bd407985f2901f) (q (ReplayFast.packedGroup 6 0xc03d81c700ae0024002804d000a015c001807b039a00240df81d100fe022402482a100c102262f081fd03c22bda03fc4ed09be05845a8406188b6117c0de821303ae018457b8ac716262b8c1b88ce11ed501860fe819b0d150136026804915f22b24116814f1e8a09b4030407b80ae000c0048033161601ec7a282811741018657d806080f70124002822f045a05a45ae821303920a845bf8b1f03ae3dac5778631087e187c59a837100f62b6202bc003001208bc019817d000a116422e8a2b149a04b41a6822d1d860a8402b807f15b203440b1407f949a08b41508049039a2b1c0618b131646052c2214057979207345ac4003801208bc019817d0346001422c845d00062ef402b8a2b025a2b547618b2f01de3b6458d4057800604645da8005045e00cc0be8bbd015a2f2422c845d1e9e2c140118ed70c820cdc1d5805715a9000e117845908ba0a64117803302fa001407d8033045e05f40d18009011a04640018125000a047c15c80b102ce01fc044860500a23664355816502ee2c045d58b2a82ef05f40bb8a4d025a3d2c1418ec300ca01ac1eb83bd16462b7c2978535164e075c1288b25042612920bbcb0315e60ef40b98adc82cf3a1c11740b1806608bc0be81a3001204640928005023e116422e80230c12190402b8a2b011310bc56d4057800a053c0c34003824a001408f82b9045e05f4017845908ba3d2c19b805700d20eac5b0807f0c0a01446cc86ab07a22ecc569816505062cb40a780890162000c57483fd0d1a2c620b2c14b1ce901fe0118025004201fc55f412583aa0a847ae40c98292032207dc09d02ca2d8403c82a4811b08bc22c834d000a08bc019817d178202b408f81a3177200e40468ad900420344459408d845e3a1c0194009845e00cc22c845d01f602340048a2b15b103260648f40801308bc01980fb011a00140bb817d0346116422e8337069a0e441d58ad115aa2b4c56680390b6202b421380091db22afc011828680132b4401c8ad515820ff43f1800881f715d4276857d09be116c22f80fb03a2074c0e681c716e22d4c5b181fd041e3b6468640fb972a073c0e58b7f16ba059c107408d800a05dc117803302fa068c07d80d1000a0294117845908ba0cdc1a68391177200e404640d1800a08bc0a7814b1616034459a40fb800a08bc07d8125029e052c57e80d116510496117803302fa03ec00280a502ee068c0d08125170d03ee00280a5004205dc117803302fa068c22c845d033e078c5828f4b066e0d340348391176a3b0c76b8b2f0c2a052c07d41e3800a0294010822f08b216c40f1814b069a05f422c845d1e960cdc0348391084e0a0c14380391eba3b64580428788b2116c02884190d561b441eb83d10a660a1c2598a8f155e133c13f4287954e126c2c6827f15110a0e5818ec31659078e2d8822f000a116422d845d03c5067e0028177045e00cc0be81a308b2116c22e814f0342067c2d881e3866e109c45f88b71196013c17f8284833f2ed40e98005029e029411781258072116422e83370722023208cc1a1045d00ce1178f6d006503ee04480b100e62bac0f18b2e818729341168b5707fa0a84589407f958e29345664033845e116422e84df006613ac1d94033800a08bc0618033015a2efa019c119179e01fc22c822f01f60d340028f4f018604640d18bc716122edc0118039024a2cc406b8033033d049622c822f01f60d345db80391612008c5e380c3177e01fc0028f4f05063bac76b8125038e2e441508b6a833f116422d889d033e226a141cb1d0066110a03fc22f01f611641a68119018600145e7807f04eb2cc40a48b0880ff035c7ae818b00fd067e250849d001101fe3318bbf178e3d3c0d184e508b2137c22d8bd11612008c0748b9f040608045ad854d00fe203c0e6819f057229b453980091286001a07dc27501f60a1c1418b9e850f0a1c08c822f018613942be84df0ade0a742a681ff04020a4a14ec22f018604645df8bcf173e080403f428781f609d6155822e846b02ac0528aca83ab00e401b8b66831700cc5db4177823e04745c54169837e357c1164165815a3de20b1cb3517822c7c0c5812397923df45dc407f9eb2203c245400580fe05a4002816300fe11245764119901a08ba08ac0cb0d7501fe002822f08b21174570863d1eda2d2c0b28b39039a00945a2836300fe3cbc5a38115167a09d405781190c9204cc58882a1167608d41d2411983c62c8430a8b4908b211745158337158a0e440398412822b11745a2811501522b1422c8a2b169104560b281d700fe2cec01b8b4b168a0d8c59c81cd004a0454303865516762d2c0e68459069a05dc74841159e5e2d1c08a8f7280ff2d2c5a2836315ea0a1c56280a9024601fc08c811b167e07545a3407f82ca2ce40eb8b3b006e2d2c0e68025005e116422e86051b3201fc59082991f1d01fe0eb8b3b0076117c22e807f0d1a007c58880c51a1d048e143816502450a661c8833682e305c415b42879f560eac5a44275967e2d2c2d8827482cb2d2c0b28b3f1eda3cbc5a385b104ea07f45a0427589ca137c378854d091505967a282811681058e0028b4d02d22bc2070c4e508b2137c22d84b901c2153a002c22f09ca116422d845d000a058c1a181651e960cdc31e836f04ea10f441a868a84eb2f041de8bb882cb116c1a18b43077a) (ReplayFast.packedGroup 6 0x2f5411d82bb1b1100ae2cf80cb0a4a030c0158029005a00bc17881eb188617a47598e730ab6094c12a870f0e621e84334834b04420b44400876f05720c1418385b5047e052c08380fa81a30b942f882e30196034411d80b702331edc3c8859f05760bbc6c48e72816f032c29282f1023202dc37e4119819607ac292812681a3140403080cb0a4a00a4016820b17c207a4274849901a20464093c7410f3e167c14587968233032c29282f1005600a4016802f04aa310c2cf87690ffe046460e8be31872119c7578d07072a1f0208cc0e90fb1034606580c30f6e02343c8859f0b0a0aec2d685b48197030c026878d01a2032a080c04d00b201741728251040d032e02681010f121df4061878d0056032c3c285f1025a30c2065c04d01861e341718785009a032a080c04d0f0a013402c805d0a5e0944061878d005a3544065c1010f15030e061852f0232049c065412d81d21cf2065c1610195049e0268059005200b402e851103e60944105411982320bbc0618127025a1f64058c0b11e3904b60968127018613d428b81410f8104b60618df70e3e332478e8d350b4e1f92093c5830b1a1f6208cc0c3009a1e043c28df70e3e3324093811905d23234026878b0b3e1df43c087851bee1c9436c8ccf08121e1a08cc04d02321e0468180c3009a1e146fb871f1992049a08cc0c309ea049409682ef0231058e074815a8233030c3d88df70e3e332408c8d3482c3030c27a8517009a04943d887b70b1a340c0a0c59f07b904b606184f50f5604961788124824f3c743c541198b3e1eda065c0cb009a1e12061c0cb024e0464061804d05de1e12061c505005a00bc09684f90f2a163c3e9847d01861f6424c87d50b3e3d92096c7c91ab21f42093c0cb023200b401785051dbe015c16f812709f21f4a093c04d0f0a1f4c6e187b0824b07ac18f411981961f5a085c58d04fd0406026877f07da1df207dc49917ba2f6a06bc2df00ad032e06582ef1ca21c7c6648e730b3e1f2c6e887e4819701343c18d9f009a37443c340c3805a00bc67740b19a5e316204fc2b90f850226016802f0a1211fa03fcd890bd901ee28b8538809b0224026807f00ba017c6d980c300f6144428587bf0162130c080849d1da6201a03dcdb30186027c02685c70be6022403f85830b3e16f402e805f00f602c42618dc10e3e33247698d77100d01ee02d802b005a00bc02e847d06961264163879d057630a42da8b97195231ac139807a8187027c026807f0a2e029627a8014811301fc026809f005a00bc6d987d70642126425483290fa501fe02687d90b1a36cc24584f50b9601346d9848b09ea027c28b81f10e4e1c7c3748cc91aee0f3c40482e90919013604f8029005a0224065807f0fb21f040f8883b009a1fcc17287690f6e0f8c3cf813f05da0954052407f8196013406580610112035c061807f0576017402d82c70056017c3d987b11b661ed42618745095203a4613407f813e0fb403f87d28187018404f8029005a1e643c981f11b661444105804d0f3a08ec061879081af034406540c385da12da044c0cb0186035c3ec407f8b0a027c2cf807f05da17ac39986d90b6a0c3c24c808881af035c3d880ef85c62e3a06bc7d10e9a0e0404f813f084217fc39b8c4f1b661f5a061c061013e16f406880d70b3e161c077805d00be034406b8061005600bc07d87970fde03a41918db30186130c61b40fb80c21c8c36486af01f61e64074815b0fc103ee39186c90d5e1b2c36d8587064613ec62884690a6212640748ed30f3503be02d805900ba017c3ae87571e8e114c19183e30e46364c36486af0e0a09cc1fc40d780c21ffc3cf87f30b220c8c1f187230d921abc1fc80e90ed103461728056819720643ed80cb0fb620642c3809f0b3e00b40178db3102a313c53f873310021b642858d270b65032e20487e6818b0e0432340c38fe212a43f740bd88a63682058cdb30ff502b61f28f0a814b3c9420f40a198c608c460d409f8fbe207404d807904da027415c82a91042394439286d90d7a1faa04ec7a504be079204dc0070fbd02363d980610f71022676987d480ff0ae415d879504be0882026c2e3009901ee38783ef0c1d01e640e87df00b600ac02e805f0f4a0b1c33682bb0fd6106c376407180e2027c126837080c3165c0d3405780ee097c60c404d83e2143c79e404b828609ac16e404980ee2104431886710b2216c2cf82bb0d7a1c3c66486a917aa35dc6f9855316f225da023c2011a0d010e227844717a100ce0258003014a0284019804316c22af402481d715b22b241b48ad1061a120c0238ac102e62b0c065804d068e18d47b0404d86d22b441fe843315a9011e02180a5014205e455e4043806602b402182011735010e0218033014208045734043808615d406b80330afa075c0b84043807600a403c8d470066075c02481ff008602742be80470136084c112805706d2042c062800308b62c3c5898b15162e07740c6830d035e25dc026865080af00cc024820117410136001802708b2116c0c684650bee0504542404986ee08a2023c03300f200ec0148d4703fe031405e803303ae011c024809d16b62dac0c6809b0426167407f4033815602b4106823516ee01e405e8b7a80130d6c6b84003845e3cbc117845908ba18f4117803308b211745158002800b049c0ff822c8007))) (q (ReplayFast.packedGroup 6 0xd8c27a8517002a38342c6898886c725e44c38d9f1ba1018617685a706c601844f18a391412148c6d143638b4e04fc67f435792a6020c486434d8e3e1b1439285bb07ca323a1a5c3e5027e0c9c18f42d3992e1ad47cb40d58946168422a85c10b120aec12a899106961a2438883e707d219a432f82d304ee07bc0f680d48697162478943479b060d1a0c4c18917c90d1e09f8347099610821a2c3e5068a33e21a3c5cb0e3e1b1409f8421083e13642b383c0864b0c9421143458bfe30ba1a1c7311aaa19cc21143398a4a19cc62640fd81fa39fa19bc2550b2a0bb4237427f87c209fa199c1ab0572328a0bcc49902f10ca61f283250de5079e09f81e709a63132193c2550b120c962e084d6863f04fc257431587ca3172187c4f50b06145c706430385e2311c0e843018b0613d428b85d285ff160c2e942fd87c23b3216fc5bb0b1a0f847168e5085a30d142e842cf8b0620a473742cd85d6109213fc59504fd09d613a8b48858714ac1258628856f09540a88e6a85670b8c2b642af85da3cdc2f6429d853a345a155c2ed105d0a962c685d2854739cc14eccdb03a10896001831d04490a6628085e2852b0e1438d40458a2a0112149cb8f0aa509a62cf8268850f16142da42838a2e312c211427f84aa184a139c94107da29920e0c5c10381032e1778ccb17a9023e065808f18a9038627284df01c21522135c59f05da09546508cce826b04d46b9408f8196023c34942358a0608d212ec4410e16134439885ec84a30f8c20e424d827e061a124cd371aed08de1758cdc846b0edc2a742199aae19f42e6421598f2085410c8bfc82cf16fc41840b98172059a10ec567043906d627b8674816f14ac0da4071982a2fb405b807080b7013402d8c9484633b546f48cce82cf3d8c77740fb8b1a059a02dcc5305fe320202cc05b00b203ec649422f89be13ac1d640fb843631c2035c25f01f5019e03580670835023e1808ca480b7016c02c407d80fa023a116c4e11c5108a626e8c40844f16243818226830314bc0c08f3a8327145c37a411789c216e2064c117019103c6788819308be15fa011c02301e100e627a85831a7d002601c8008844b137c27583b084430f946f08d1c843f1cd410bc4f70dd21a641cc8ce70a6d08462ca8e64841f01dc22d85ab1d9108360b88d38840f047c35f41ff8b120aec413409f84aa163c04f41fb80ee38720cfc9cf0e3e067a0fac2e108a1002e00580fe83cf04fc1698d810de5079601e803f0559078e2c8859512b5078609f8c4c83bb167c4c841d7893226420eac5870c6d074e2c68c3283a307ac17882d0839f17c441b41c98b461b9436c8717090a0fec2d9404583ce1b4c02241c78a3a05f20e0c255017906fe25a8478837b0bb46998cdb1cd506de49e89590b2a29120d7c021014e35c20d3cd3b0281068e1c08d7a834316942d3859f14e905462ac80e902a1067e2e785cd098a1554301419b85e239ca0c4c567059d061e0c48d1a82ab04fc61640a385d6028a083cd010511035601b8249020d028e1a281eb0b7613d428d82410b9e1c9c38f872b0cb21ba43778ceb0c02035410f81b105460a24184830501460eec0e3815482fb0bb469987310cd217f42e6855b0e2505e61bd8d4b1ba10516177853e805300a40a24177805206da0b8c0290719007e014801e825f1494097408181020e3a0b4c2bf1a96345a066c2eb0199059e2dd83ae82cb16ac16641618b7610020a5c4fb0d09050627981fa81271614049412f8b4e08da096c5bf0bb9049e292825c823b161c34341198b2214c2087c5950c7d030e08780c2820f070409741018a2e290a07dc077052903ae281838a81af146465640d18b7e135200bc5bf002d032e18a8486818f167c2a140c3818e03aa04fc5a70421027608f811d0b6d022639186dd19bd01e645c88cf118e07d441e40618b06163451d405f8b06163c6b0405d824202bc305405b8432085c63b405998022fec10a8c08809b013463082fd18ad01361818ca6805f0d7c192402d8cde35fc2ff872b0846132c2e7402b8b1a35d435c402980c200a427e802b009a1e3c06187bb05d601e402d8059005e017402f834b100a162c3bb8d19027e1fda014c02b009a1e3c03c807700b60164014802d005e017402f87c50112201404e823b0482205c282820b09de0f641d8409d805601343c780c30f760bac030807904da027c04e40c381ae01e2030c0610056208205bcc151982086c63d409b84ca0ada030c061055201e60158078811b16fc26d40618056026a02bc2f103d619e2015c02b00ae0344030808d020202da046c04d00b2017402b8251005600b46a8406181a2013402c805d00ae094401580cb018600b40fa80611aa20232030c0cb01a207d4015806100ae09f4080879881a3015c065848b05de0f3c015804d00b2017402b8251005a03446a887b681a3015c065802b0e6219a47cc81010f3d02de2cf805701961ed4041879c8057030c02b88150196090405b80d10186206402d805d040e00ac3dc82df0f420b1c15d8c8081a3015c026805900ba094205bc0570be5020e12a8c4280af032c06180d10106140402b80b7040e3cf411d81f3023102de0688057016d020e40c82070a0a08ec79e805703e61e8404187b881a3030c06888190a0a032c0618029005a167c01587b903e60b7c10587a105de) (q (ReplayFast.packedGroup 6 0xdfc323408d8202028c046412d855224e2051c2f103d604041208eb30bd20c2435686f7014613dc5f58f0d025e14f450589f3025a27f2051c0a301be27744e98193060504be09f8381028a11d206fc13f06060bc40f5812f030e2802051c9cd138e04fc181408d83da13dc12082890792028c37b853b0932028c34a81eb01be0c746ea808d0306052c546408d947e02345244289941e060c4fd423791c2078446f41d991d21b34475419f856a015a01cc1eb033e255401c8948817f07ac5118a81153a02fc0ec410385da167c12a85890576040c0de41c7856a071a046c453011907b60f589c313be275c09f81d987ca0e1416641d58b460d2a0e4c8ed1202066c48541c785e20f3c6728731027e19a47cc8950833f09f449b415583d60bc475740578b3e015c47f85ef14c5015e2cf8155031204fc1f28381062a015c19388d283132424041894e82ab26f4494834b13b505162ab81c8825b0e4c08e4061827e04ba017c59f0b4e2652016c5a707ca067a00ac015005e00b40308a83144a2a7c4db831f0d961b9c17d810681fb12ec07e8700820f07c41258c9f0e1a06ac15f8ab280c30184083897d070a148c3238996820f018409f81f51406148c056c38501270b8423982ae80c3268c5338a0d05da345c39a86e705f607c41258c9f0e1a06ac15f8a90805b00b40aa810703da166c51a402d81260184016834d150100b617d802d015a0e1468e86cb0bfe1a843948dc11cde2aa404887a90a3e2ac2056c34d144500b61f2813f005a02dc05684cd06360d1a05bc00713f5024e0308a69141e14ac17d8129153a024c05b824b1a0d02de4b38a930a3e11542958dcd13be13f41bf8e5b0e4e1bbc21481e9016e2f4c1e940938b462554173825517460b7c51f406180c204fc11182ed005a1c1c690818880c304b4291806114ca167c049406180c204b64fe85a705f6259c0e38a06805f00bc09689b7132e25f44d1814511b506ce2d382ef105d04b6017812d12422a0c5128a9f02c30c7c3678d7f05e504b600a812d027e05845018903070a049c02b41618b4e05840cdc31f0bfe1cdc1768d1682c317bc477412d94ce283448685a706ae2a6c2d3819b0e661cd437381611c66126425a812c82c32a2c0c78a910b56316c51e412d86f62a42017c015005e04b40aac9a5133225fc0d989b4825b041c0f688d70b360fdc4bd410792e604b44d0402f82aa00bc09f8161020e24120e4c5630aba15941924161827e058468e85ff1a021ca473782f3123d058608388f0805f055454e8a0f121e160c17582d113be0f64094802f1ca228fa017ca0f0b060bac16881eb14d21c9c392871f0db6196437386d919d60a2411b8f99027a04e412d8955005e2a341b581c9152500be4ef85030a4e160c2d187f90fea13e40c7816115260e0c2d586250bea126434182d508d200bc2d9415583aa08640ec8a0111d2160c0f582f102a907662d3859b0bde23b20eac1d900c207520ecca0b13fa23ac2d181d883db08644b841d591fa1cb451341c386460bd4358811c835b170412a85951d3d064e20483e103a904362cf810c825b16646978e6e82430bc414e40618b4e043201cc3e5027e0cc200ac061002a04b453e8a8313321fa43f68a0514f2064c54084550b7613d42c184a30b42316401c87270e4a1b9c37486d906da121429b81a90b66070c19e83cd0772048430386ef0caa07ac0f681ac825b0054030812d140629dc4cb8d7706d2299a096c01500c204b20b3c21905a62992096c12d132625dc1698994825b059c4ff8a730a4616940964167832613d40b385a505a60a9451742d38b06175462c416789ea29d42cf82fe8127024c10c8db9144d04b66dc8a2c812736e44f8401580c200540498ab3144a2ae455d801914b9035e1a0851f0b5211541f28385063e1b2c36486a10dce1adc1e283bf01ae0dec1ff84050a660f2c2538133025a059c30e81ef012906ce68e85ff0e5239ba049c061002a06cc2458a1f155a16a422a85bb14ae0f8472884090e4e1c9404982710dce2a944af81c99a520dea0d9c1b312fe25dc4da8019131906ce0d981c909ea02b41698a9c839313d40568a92836713d40c985bb14321f3c3e68a230b52160c25180390b961c9c39286e70dd21b640e4836d0a6e06a42d9825b038a10340d9864f048206b2187cce9189d089e12a822682fb169c1878a0a821b148c0be406180c204344cc8a69027e28141c28a8314fa13d40158a32821b04341b18a6686d31cc46aa865b14610d8e4cb8a03146208e61708dbe821b0434531821913fd043627a810d131e35644b8410d89ea04940868ed3093208e410c832114c908e627a8125021a3b4c24c83211401043627a88e91ab223f2030c01500c228944db8ab90a322a7c1c2831f0d961b3c3508d7f05e6248429682fb097606ec0f8833b092608e2051cceb05d61b04086406180c226c427a89b50b463e5c39286d9131a102416a8681199e12644d48e3312490186030836309ea02b451f8a9d0fea1fe423d80a30e4a243c36c85fa86c72a64245834d8b060d1a030ca1f1446283c27a85a30b0604fc08385cf069a23c439282530ca5005600a806112fa26bc4d98c4f0e6235544d18dbf131501862f985a705da17ac170873308a21b6454d8a9700c228f416a84990952331a030c2e718420d5a00ac5a700c2) (ReplayFast.packedGroup 6 0x23ac033c2f902ee327a030c5a70b1e0a9a017c1f31a8a00bc094405b810a053c72b820a805f00bc2f9805705f205cc6c3405780ae3744398805f0521015e4a08a6511fa163c46e402f93fa24c44dd8e5b0e4a1abc0178a0a806b258c2c4860d14ba1024128402f82c627ca00dc6d903ad00560038a32801b1abc071400b8016005401a800d12fe26c44cc898d011a26946df86c90d5e1adc4da815b023a0424074831d068224944bb807719e206fc4b68deb1351003601a800b002a0034017801b12e22654023cdbf0bfe1cdc2cc401b802a002c01a800d005e294c2de89790f5e1eb44bd85f10b0e1024023842719e237c449180eb01d20214128815b020a0e241c386ad0d66095c12c85f70d5218ec316801b02ae044407f40478a020f8c4b28deb19f625d405f86c8805f00344c08a5312dd00364c78973005e260c1f0899f0be2015c2138d411be22684075899b081200344bb8529008d015e1f089a112d2161c2048dd10e661abc36c83f30b660c7419184991baa266a01ac00b002a00d44bf89b5133226341f089a519f21b2435786d9023a0c7420485a305aa1a0424c8dd5135100d6005803500ae25c44c08995061e36fa02bc3e5005e145c6a187311aaa33e428b8d430e62355439986d90d6e1abc1f2896f12f6161c20486bd02120b54379811d16fa36141ad830d094604ec10e40358016005401a898f12e614346e887330d5e1b644c189a1081229fc051899a806b00540058973131e145c6e887350db625a41bf89831342130401a899a8017002c00a40398be20aa2005c00b00330ad421782a88017002c00c8e8b007228145198a8114d2252428380d10cb603a436486af0cc20fd42d7810e807300e40308057027e196c36486cf0cc21adc31d8d7f056e2584084833b068212ec4ae405792aa2a7412a80e68033006402b805b04e604fc32d85ff0e6e019c2cc894480cf1b3c6bf863b0d92198415b405b8a46024a00cc00b0032169c06a80ad07c2016c155810080b702b44a8894f08120bb42f882fb197e019c69284370496016a056c92d1272148c05640d58016006412a80d50b2a040c09080d78b4e0bb406b8d1682430fb4505410588120fac5838e7d1789040e2d3813f0651035612a810301aa079c2918a3914760aec2c48cb504d1040e0f389f2820307d449840d58a4617c46e8848b0e661ce4330860102050066005801901aa28cc5408a69129203442d0816514f1039e15d86650ab100e649f8a5b147e07544fd40198016145c01c8019012602b41394093815a289a00cc51701ce0784080801907da024a080c33712a1039e2d3851701ce0c7c2ff873705da34ca073c517147624e41768255187a197433b81028073002c01c805793e224bc500805713f9035e13f873081ab0354073831f0d961b9c06b85a3192e0d2c0b2895c81af206c06b81651561039e54e89550b120aec0b28a93192e37b40d440d58426283c3e68937144604fc0b280d5143102b609f80ac81bf12ec23b8319041d024e0b2894c8073145c01c81e11262162417682bb02ca031c2518a06807307d450540358792085a005c039001600d4478890f11f6023432d813f0d921b3c330863b1afe0adc15488d4806b00d4049823905da0762049c90911fa23ac17685f10b4e345c398827f0552234201ac8e711ea066c479400b807207ac0058035011a037c2138d0500c20bac126809312a901865028061141d037e046803503da060c669809381d216545b9810480c3288c49b85a301a100d64fd8a33147e0c7c3678d7f05e628fa005c1eb00720bc401a842700c2002c6fd8d051be215ac049824d05e209cc2d38d170312020c39a873312a2252c373818f18b62532049c64b01be04fc04189388017149417881eb0be2122c2cf8e730e623554049865b0016298a049c28b1471018621382f100c217c41ec8f0f053237c42b5857301d6080468385510a52302c1b98fa1097e076c651406193fe1b3450440578b3e034201ac03900ae0bc40f5803500c209340498a6507da0aa44a0409380160bc42d386cd01060aa44a84061806a0bc40f581010d9a024c1f682a9126100d617881eb00c200d44e28a2706fe04fc0938424806b0bc42d386cd010604b2005c5870b3e0bc41f081210812345c09e81390e661cc435786b70c26056c1888109003600d412d80e7067e002a080c9fd034a26e206fc2f103a235fc39c8c8880c30bc44f9806113e1024e50589f7034a26fa02bc5f10916067c2ed82f10b3e39cc39986af0a4a07ac2e080570546310c09f84910ace156c1298a0914c6276c0e180e3150d02362f886e08073040404680390126241448f890f11f6168c06888d500ee1c62049c50d01be04fc08081c90b3e0a2c26c809281bf23d448588fd11d610246e88a7f0e66241c05fc6af0db2028e2cb86f88073028c06f812f017e0bac38c827d00ee00e2097c9fb02c228ca06fca3f153a1c6413e807712a9028e05180df084e0bc40f58eb30bd21ab40e3859f0606020c12083090292056c15a89408147109c32585ef01060ad449c408d811a028c48288e5123e243c47d85a30b0e10240688deb082a23541cf89128147040411b80a3025e0e0434d86cb0bfe1a6439b81450792052c62782171221051662488e8825f242c4758d9d06fe0f242cc821f120d028e47388f511e6)))) (q (q (ReplayFast.packedGroup 6 0x5b41468b9103962d6a032c005178e000c584809307e2046c0324043808600da032c45b08ba036c0028bc7006e000c5db830d01da05640c54063800a00dc27284df173e0804688403781e600dc028c005086a2f42027c45908b6213a01bc0370872013c028806300ca01a40028003063a08bc5a48bc7023e01bc761807d015d01be002800316120fc405040638aea15f42bc845b0ade0d3a028c063000a000c18e822f178e0d7c22c8ed9163a062c037801500a101be08a89c5145228c42bb8a2680c7000c0028bc700de013c27284df16120fc4031854d000a2edc5df8003063a08bc05080b501762bb404783bd10ed018e0028bc700062c241f8831d045e018c050c45b014221ac44588950492223a050c00504ea3af4047406f8be600da019c45b08b212e40028003178e2f3c58483f10065014644d832310d900de5e88005885a10ac002403388b2116c2388032800b03cc2188005085e2e92019c45908b622f2002c42f000a08942144005800a05b476c82b109ca116426f845b0a9e12e414b8f57091500162148201072202840518003063a139422c84df08b6153c25c829709163d5c05680b30542001401980370ffa01bc5b6403388b6116427284df0a9e12e414b80330006009c02886ab07ae2f0a059c45b08b212e422e801506a21a2c091889e815f000c5a48bbf16622b5c1cb80b2815b000c18e85750af615e422c856f03be0a04078403380662d140578b3c80fb000c18e84eb14d601f2051c00306ba0d7c5de40a19e9e3dc204ccd890bd5024e5988ad7029a2c22048c01100a603d2047cf35169102362cf8f170b6d019e0ae82ac80c3085464a8c730436300a02bcd0707b214a402b84e31b61015e2a88505046a0674105404b81e607cc2878229045a13c201ac2bb0b3e032a017c59f057609541768c3d1b2100b602a8053058e0792014c2d702ea0d9a00ec3e50505002e005828f002b002c00a804b003a00b40148a2515060be40178ab9016e0f944f78cfb0d961b9c083402f9506289417c8abb0b460e141f28e79026e108c36586c90dce1adc64b8035156500a6016800b0096007401485c5005e0284501402f84c20b7409b83e5052a098416e81370b8a024a014c01d0096002c01682f9005200542e2802f00ae280c1c28523016e327c659824b1b0e120404881ab09323eac08b869f05361b9427f836114ed015e1f282f900ae0e142918d1d0d961a84048405785f200a42e2852f016e327c659824b1b0e12044e081ab09323eac08b8cfb05361b2c2ec8cae805f0074025802f1406251c051800a805f012c00e800b005e00b201ac26501f900be5298a1d0a2e3534626402d8016335c00e804b005a28945418385006a2aea016c01d009600b450180ad120500b6025801d001632141fb81f3067223ba00ec00b00ae320c00580150096015c01681f7003a252450287ed0fd2163c1c28a811cde1c9438f87290e56198436c86c50c7218043d38d4d0119007617c80290b8a00bc1c28d1d0d9617fc350872900c214ac05b8091193e32cc1258d870902131428f80991f560e3c71c895d022e007425a848f1c110186718895f12c2160c62c402f926e163c51185a3057639bc39286d9132212646598a1f03523b4c50c402d80ae012c10c800b005a24bc718871f0d8a00bc73c40578016335c02b405b91c63c8a02bc04b0016015c02d8949140a0e142c787e90fda07cc5408e6f0e4a1c7c394872b0cc21b6436286390c021e9c047405b80b624dc68e85ff0e5239bc4b0405b868a288c15d8e310e4a1b6435e89fa80af012c0168219125e23a42c7805b054d012e00a800b0096335c5338a0d00ae254c54f852315360aec2c48dd104d21cd424c86e719663b4c54b8c971521015e54f8a670b4e24345ea87330db2015c4a9404b8016335c025895514d228fc72880e90e4a1abc0ad8a9c8097005400582f70096019c03089411c6207cc6a281431282148c39386e9144e03e40748c3505de23f405b8a6309ea12340b38a6080c3012c6e887310bfa0184728893880cf07cc0258067128235142148f751256289a033cdd10e6217f40308e5b124d01860338dd0809724c44fe804b00c223ac05b817d141102de125852b1a0d012e2d389310b1e0a9c475804b13e610a407c892a8143028453780df1b9502b629182ef0bda02863988d551b7e28c2049ca03189a147406f8a1680b7167c5004015802a335c005402f826e352200ac00b002a202c01781f30126251c02d8934812700bc04980a10147148c0f98d45026e28c46df86c90d9e17fc330863b0e6e29bc2f6856102a102861c281f307ca0d0c6e84093805e280c51082bb03e6351409b82c50e1e1af44fc405b87ca37441c28342802b002c017805b000e24fc718871f0d8a02dc68e8014811f19cc046c2bb0846157c2b38991199e09dc13c8365039a0394305818502a6029c185405b801600bc10c805b125e166c499405b801600bc10c81f30b1e38c441987270e4a1c7c34c86610db233242f98a010a0a167c15d8991199e2f5424c840711d200a417c852b0496361c397854d1ad2026466a83c7088a113c4dc832f011e016c79c80a113e1019e39885fd1c6100be0178953153e28345338dd10e661b6402bca9b05761af451e402f805e023409485f300ce015a046c02f141e24c44fe85f300c2) (q (ReplayFast.packedGroup 6 0x9040018417066601fa02ec39107da00f202dc3350722210442d8ccf081200f2007c391007a145c2f387311aaa1ccc39a85bd00b621444568883116e22841f18385017a100c06b842304a607a44318137001d016e02d8843008e212202dc5170bce1ccc36c826f03fe226a02ac849057622b2029c00b112e016c17188670b820b94429825500a614bc02a405b8066350202ac8cd0b0e221c0b288a5118617940394053907e219c466827d10a501062c284a909e6167c39a87330db61ba436c81c1074611ac658807b0d020a1c1f2835f0332017201fc499094606e201ec03d084e010401f82b50016211201fc03f00a6002c78e87310cd20aec2c480c7094612644478ed30aa61bf442c405385da002c42c404180a600fc00584270a1a07ec42282bb01460bbc02040538482002c020c2e3052500fe0058892806316142cf82ed04aa0aec017826b010630f4018811f0cee1c3c0cc8305132202ac2568246807b002c435403b8b06325c37185fd18b100c612a82ed092a36d2016c00b1115008e24c801f9da6154a004c01f00f900060048000803f00240b84011803e00260058008801f0b8c16d40098012003c17b8746801f1dec3b5800f00120ba401f87730b861cec0298031007600f402a859f00220ae414f82c7014209b41ef802d0aa614940f58bd51886032c75985e90e62156c182870f1aaa02742da808d047a08fc1b2840f0126008c2fc875b182e2fbc67c8096805b0bec00440118012004417d873e8023167c00780530022020c3a180f500d5003e004803f0ee6003c3a382fb0ef6154c3b5859f01060b943a1400f85ee00260168011001e00240a3817e801300b43a38041007610ec21e877b0e920bb465d8cbd077a0022016c05b086200b202dc17f026e1d6c3b5877b0b3e016c3a4402d807e1dcc060802c807f1d6c01f876709ea1d240858750807f1d4c3a4875b007e1d843b58341070a11b43a8403f808200fc2948e948043002c42840138a5217c40564009980e014c02a80130012301401f8bfd007a2fcc0088ddf040608045f88bf9016a063400580210186189c36b401397b20024602805300aa004c010c26d058d004e009809117e1004e009803d17e6030c310862b0082303c76880be8027053c0a68bf702be2fd2004c03f007a2fcc15c80c5001202445f883590c5a188c061801317b2053c0a68bf700ce2fd2009c00901222fc401e8bf3018a00fc1ac8bfd0c6619341d2801317f1002605d8bf90012004e1018c06801309b400980bb17f2031401f803d17fa07145f981130082303c1a98bd90042033c5f883590c62301c0fe80b5014e06bc0048355182a04c460640bb84da02ea067c26d01ed031601e8bf30082303c1fe80bf8ae2304205dc05300223c6205cc00b0aa502de00588c8816b02d464c842b193902d664e8407001901be44b888900de222a059c8a30aa6233c44288af1d4206ca04ec09d05820c1a00bc381002e07a463e40b1801621b2057c583016102b67878d41084e341c2cb820101d501ce22a85a905fa0dea036c5890576023200ec3850039019601b88a50b462332028c42b0019013e464889f112212ac45540298a0a01ca00ac365040d00360068015005217c400588b11116013c42e88ad07da0aa4424404f8b7a17c443d888b039e212444c83e10b4e22b42048bcb04e22cca014c00d002a109c2e1800b1162222c147885d115a0fb4176884905ca01b2006c00b002a109c014800d009e019402880ad006e0f8c39185ff0e6e0aac52f888280a3216c5298856809f21d444b88cd0b0e221c45285a31bd6102445d84150442165c18e8341037e230a006c02900160054213804f015e0034438848b10c2167c1768bcc801b0054213800b015e02b428b8015084e002c05783e30702191c01b805111420bb42c383ed1a6a2e34423873311360b9400640af912221ac0d18888809f00a40058015119a00cc44b83e310ce23242df82a910a609f416588a502ca10242d1804f118500a60058015084e00a42ed803305b22e3c01b8137059614946268bd510da099c444402980520052056c873008e21a2006c25f001901b643788ab10ba222c45683ed171a212403688a68147362478e400180020832050c00117cd024e000817a811f00042a0407d80023b6a039c0011a1501a627a8cb0802b005403488af111622c4728871f199221ec6e8889880d300540348895119e232c023888480d30054034807307c6385c25588a080e7086443b406f9066163c2c58845057a2232034c015112e2334737871f0d8a36fc443406590ee294c44440638bce35dc2d3889c80a3218428b885d10aa031442d404f88aa128c11340439a7a0d2201bc59f14b100ce0038896804f14940aa40038a36000a002cd37133a1c82001c2eb1a45000601b800500060c740008bcf00a2009c21d822e804f000c01b8005004e2b5c0218033000a00dc4e48003063a11645cf816d051a3d6434e89e0808700145e3803700062c241f8804f00670e5c1278bbe804f00dc05c806300650006000845b08b212e401b844d08960de4070400188b6116425c852f006e00140018bc706be018c56b8043177e0e5c05483d70d4e1a9433f8d99004e00047d88b0900e604ac5984027800a116c22c84b900c6000c5e3835f006e009c0328eef1392033c58e8133173e) (ReplayFast.packedGroup 6 0x126463f86568007000c01140498006014a023c0030165011600180788087000c3b640418006232a01fc003115d00c600188a2805b000c43240278006221200fc003118d00660018770802f000c467401380060b9a007c0030a5e17ca001c00f00060032007c0130032007c00b82e3001e002c0108859111a224c3a5874f0062010401e400f80320b8c00b800f0026002c010802710c60bb412a886308de0092013c0190042007c009859f07da25ac42b40138032005c0058012803f007c00588b0803f0a3c00c800b003e22b401683ed005d007e005885c802f000c0288df08007000c00580328007002c00b85f1003e122c001802710e5005e2f8801f0916000c287842f01a6002c01e88ad116e224c43980170e69007e02185f1085e007c069803f1aa6002c43088b50eca1d8c018403f807e0bb4217801f01a60ad4287804703e2190c022849909463b4c4ab83ed1481011e217801f007e034c2cf80470952010c1f6808311ed011e01f804580ba010a01fc42f003e15b46a9800b0091007e2cf85f10016007c02183ed010622442a9803f00b9007e00585d70be210bc00f82b310c1007e00585d7085e0114001801f10a901162eb882c8087006401740398b0617042648cf31f2d00de06c80610aa50076437887510d20074438402f80160082011c06f11290086424884310a600840238844801f003c0db400d801a10ac65b400d801a32da002c02f000a146403584f70046233c465803d0e6a1ba429b89ab0aa612642518036804700140358023007200f439a87310dd217f40a080691bee12644468e3300ea211201cc0230086224a011c8970a5e001428c806b09ee37dc01c872700461792021c0671bed00e627b80431bed00be013800500d600bc449805101a622dc22988cd0b7a0dfc28c84f7064600e41cd8085007a1cd428786e90dde14f40f486908073016c34a402f804e00140358051005e034c01c8045007a069c03940458b860dfc27b8049007a1cd434c86e9073a1b1c042823b009500e6069856d00ee00e2017c03319ee01ea013c027000a01ac0178597008a01ee45d8d9d112d01162cb807700720b8c024403985da2cdc44683ed109500be01385970b02001428c806b09ee14bc45b8893119a0c8c01e80450e6a008c45f402780a2007e002806b004e23341bf851909ee00f439a850f05661a6435086e910c626ac36385371e1a091424c81ef003e06040da80870c22186404a83c2804f00141bf851900d613dc03d807d007a009c39a87330aa61b9c37486610d8e14dc12182450932128c2588039003200bc769884c805f167c2c482bb04aa00bc1f681bd019209e203dc00500d601ec03ec0330a1e177a03dc51909ee00f439a86e9135614dc2a9849909460acc3ee40738566217a002c883000a2214443801900f6210a011c6e90045001643d8005110d01ae03583c910f60f2443c871f0d8a33f2035c073079201aa03ac0671da901ce1e4888307922214039884300ea01ee2cf803d0e66198436c8991093212a443e85971dda065c195885700a20aca03ac3c9110d01ce1e48019110901ae6fb887680cf1c7c02dccc90079014e44282bf118100f601e82650a2e26141e785e70aa60ba40b581a0804714dc0d88022807b145c6a1802480731224769875e806f3b4c46040139176004c4584025914a009444f885b0072228c015c03700b62262012c025108e216c0158553006e020a015c8a1007a216c0158053108e01762c482ed0576031a029c03d004900e601c8053108d016e708888880a722241f688a0807b228407788a3114a0c84015c49909463b4c44e40258032228c27a885b024a154c0f882ed0a2e22242c6847b0b921c9c44e86e90dbd004e005805310ce214c015803d07c6009422988cd00b60f642f880130586230c2a985a105d606b202dc86710a6233c12a806501f5014e005828f119e13e401e846103c6233c1f1882b110d00ae015805b00a602dc0338ed50e4e1ba4005855301ba2332029c0250016000c464402b805603bc029805c8057014c02e803d00ce13e4015800b110d00ae1c28e79026e00aa033c00b119d014e005803d08c2078c01288c909e6000c46785cb0e4e1b6c37480530a42065c28888cf09e61dd416480cd05ce154c0f88209110e08ec0454053919212a44664025807a0094029805d8016219a029c05d06460e0402d81f300d61b2c36485ff0d5e1ca4029831700ce233a035c1f30e120172033c2e30a1e31f2012c06700b601ac23280730d5a00944e8887500a70f8c108402580e61ab434a806700d6119402d819908c6009412a8593070200f41f18e670422014c1f9839901520d943bc86051b323cc4043807504c501ce01e805b0f7a33ac36289d110ea104426c86c280d701ac26c80730d8a01ec4e886c310e901ee6c9803c80e7016c36a80731a2a00f2035c06b07c600f2035c06b00b61b540398d15112e31746c0841080e7197412a89d104f621d2035c05b19d6104443a805b19d610446c9889680cf00f4044805d801621d202dc00b10a5014e1f183230232046c1f9403d8016225a007c5870b12161449d4003884e00641c880530016019400783350006214444188a110c6035c01e40038a2e002c2f387310cd21ccc36c87350dce196402d805d1086211c1768c97109a16ac0b2855303d6))) (q (ReplayFast.packedGroup 5 0x90402588748007149401084cb0006017c70640038a4a179c39c86010e661b64021804100320bbc2c482bb006a077404e8ccf003e01fa000ccd7001601940f98d45026e00bc00181ab000202e400680150026146c00e85e700421cc41be85fd1a623b5402280408027335c009837d004200cc46688b1002e35e441c88750d92006c01c40218a4a179c39987310e721b646aa8601107200fc45687550eb20154177805f006a077404e8ccf0132007e20586fa802b016c01888a511320bbc2c482bb006a149412e807f00da09a40558014801b0194289800d0042007c018802b1149007e00f88b1110e15a4461401f8bce1cd439886e71aaa17f4024805f0b96132c41c887b11520bbc0b4400d8a260194006801d0bce1cc42fe8ed500820bbc12082bb0131007646680170462102444b4001800606ac0f98d45028604dc66b800b05ee00bc0ca81bb000200742898023001a007c03188cd002e221c01d88c2803f1cd439886e70bfa3b54024400d80b600c405288a4800b0014006401d82e63922000c01f04560014000800d803a02c2001c1f319ae002c17b8d4519c605bc0b9809b055a15ac2d589cb0006003c01380371dda08040c080708007335c6848173001607cc2e2803d017201440148135008e371c016800d1712000a023c0330a4a018c39880031b8a011a014c05100b10076297801c802700a4009404b80ae004a022c52f008900f664f8012807320d4009402d811e004a013c52f1bc900966c38012804714ac00940218a52004a00fc24b002500361d0800c8027004c005804e8027002c00f400d86260202003c02d000e0094020803f002e0bb473187311aaa34740134007805a00f4003859f05da088c01c8255004202bc02982fb001a07c4440824b193e1c340d5887f092e0a1424c8e3310f90036016803d021a001e01e858300a600b4019800d0026221c12f82fb004a0194003804b11761c9c39280230dce1b644648c970c2e017201ec8cd00c2122c01e87310bfa11ec4494061805a2334441802505da027c68b80210e6217f46e088b71c6612d403340538aa6014c46680611176370439386e901ba009401188c880c3001c0124053805a154c029871f1cde154c030802c80cf05e445f406180a61c7c7288892805b00b4431886710ba167c708885880bb230c2cf830080b7002c450405383d60bc429285e88097005c6e088bb000f23342d18017112e102400380211c6612641674007912e001c136800d00262294466801703e60af401082bb112e1af43888d451aaa17f4458813703a5008e00b88cd0b06019423084f91f2e225c019872508ae102436c88750b66) (q (ReplayFast.packedGroup 2 0x2c17b81f319c600040fe8d45026e050c10182050006154c0fc800d001e001405a800909ce004c008815f00a201341da832d1e55004e0b9868e801307cc2e2823303220022006c00b05ee07cc671800103fa351409b82030006154c0b980248007335c0058065005e00540018033119a22c400b80b51af2) (ReplayFast.packedGroup 0 0x5800719ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23423 : (runProg 6 (evenMask 217) (s23423,get4 s23423 0) p23423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h86 h91 h96 h106 h111 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u79 Z2431 79) 111) 112)
  have u107 := (R u112 (R u111 (R u79 Z2434 79) 111) 112)
  have u103 := (R u112 (R u111 (R u79 Z2436 79) 111) 112)
  have u127 := (R u112 (R u111 (R u79 Z2437 79) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23423 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4686,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1116 86),(R (R (R Z5722 u103 103) u107 107) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2212 u47 47),(R Z6978 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3339⟩,⟨⟨(R u65 Z219 65),(R (R Z4855 u78 78) u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1325,(R (R (R Z5815 u107 107) u124 124) u127 127),Z1325,Z1325⟩,⟨Z2613,(R Z7642 u64 64),Z2613,Z2613⟩,Z3625⟩,⟨⟨(R Z515 u15 15),(R (R Z5282 u107 107) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1614 32),Z6142,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u117 Z2781 117),Z3833⟩,⟨⟨Z758,(R (R Z5542 u106 106) u107 107),Z758,Z758⟩,⟨(R u53 Z1879 53),(R Z6489 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2946,Z4206⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4730 u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1153,(R (R Z5750 u103 103) u124 124),Z1153,Z1153⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7114 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3412⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4873 u78 78) u107 107) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1375 91),(R Z5854 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2670,(R Z7695 u30 30),Z2670,Z2670⟩,Z3684⟩,⟨⟨(R u4 Z566 4),(R Z5312 u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1726,Z6234,Z1726,Z1726⟩,(R u53 Z2819 53),Z3874⟩,⟨⟨(R Z890 u22 22),(R (R Z5563 u109 109) u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1951,(R Z6562 u30 30),Z1951,Z1951⟩,(R u57 Z3001 57),Z4306⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4785 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1191 32),(R Z5774 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 Z2492 112),(R Z7228 u30 30),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3471⟩,⟨⟨(R u68 Z378 68),(R Z4896 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1413 32),Z5962,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2717 u124 124),(R Z7796 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3729⟩,⟨⟨Z619,(R (R Z5382 u107 107) u109 109),Z619,Z619⟩,⟨Z1782,(R Z6310 u30 30),Z1782,Z1782⟩,Z2895,(R Z3986 u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z5661 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2000,Z6666,Z2000,Z2000⟩,(R u57 (R u53 Z3123 53) 57),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4822 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),(R (R Z5791 u107 107) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2560,(R Z7460 u64 64),Z2560,Z2560⟩,Z3566⟩,⟨⟨Z436,(R Z5250 u109 109),Z436,Z436⟩,⟨Z1533,Z6042,Z1533,Z1533⟩,(R u117 Z2740 117),Z3784⟩,⟨⟨(R u79 Z736 79),(R (R Z5416 u124 124) u127 127),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1836 4),Z6402,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2922 57),(R Z4032 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z5695 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2086 57),Z6746,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3206,(R Z4598 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4698 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z1124 86),(R (R Z5728 u103 103) u109 109),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2245,(R Z7005 u46 46),Z2245,Z2245⟩,Z3353⟩,⟨⟨Z250,(R (R (R Z4859 u78 78) u106 106) u107 107),Z250,Z250⟩,⟨Z1329,(R (R Z5825 u109 109) u124 124),Z1329,Z1329⟩,⟨Z2639,(R Z7646 u30 30),Z2639,Z2639⟩,Z3637⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z5288 u109 109),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6154 u46 46),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u117 Z2785 117),Z3840⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R Z5548 u106 106) u124 124),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u53 Z1891 53),Z6513,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2950 57),Z4238⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4770 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1161,(R (R Z5755 u106 106) u107 107),Z1161,Z1161⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z7127 u64 64),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3420⟩,⟨⟨(R u4 Z347 4),(R (R Z4878 u78 78) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1385 91),(R (R Z5861 u124 124) u127 127),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2677,(R Z7711 u64 64),Z2677,Z2677⟩,Z3692⟩,⟨⟨(R u68 Z581 68),Z5359,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1736,Z6250,Z1736,Z1736⟩,(R u117 Z2833 117),Z3878⟩,⟨⟨Z914,(R Z5576 u127 127),Z914,Z914⟩,⟨Z1965,(R Z6598 u64 64),Z1965,Z1965⟩,(R u57 Z3013 57),(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4791 u78 78) u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1209 86),(R (R Z5778 u106 106) u127 127),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u112 Z2496 112),(R Z7339 u46 46),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3491⟩,⟨⟨(R u1 Z392 1),(R (R Z4900 u78 78) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,(R u53 Z2723 53),Z3737⟩,⟨⟨Z653,(R (R Z5389 u107 107) u127 127),Z653,Z653⟩,⟨Z1790,(R Z6334 u46 46),Z1790,Z1790⟩,Z2906,(R (R Z4008 u78 78) u103 103)⟩,⟨⟨(R u4 Z982 4),(R Z5666 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2033,Z6682,Z2033,Z2033⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4514 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4838 u78 78) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2581,(R Z7502 u30 30),Z2581,Z2581⟩,Z3591⟩,⟨⟨Z459,(R (R Z5259 u103 103) u107 107),Z459,Z459⟩,⟨Z1553,Z6078,Z1553,Z1553⟩,(R u117 Z2745 117),Z3800⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z5524 u109 109),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u68 Z1851 68),Z6430,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2929 57),(R (R Z4038 u78 78) u124 124)⟩,⟨⟨Z1023,Z5703,Z1023,Z1023⟩,⟨(R u57 Z2102 57),(R Z6835 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3233 u64 64),(R (R Z4617 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4706 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1128 86),(R (R Z5740 u103 103) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2258,(R Z7030 u64 64),Z2258,Z2258⟩,Z3372⟩,⟨⟨Z281,(R (R Z4864 u78 78) u106 106),Z281,Z281⟩,⟨Z1335,(R Z5830 u109 109),Z1335,Z1335⟩,⟨Z2649,(R (R Z7651 u30 30) u64 64),Z2649,Z2649⟩,Z3647⟩,⟨⟨(R u4 Z551 4),(R Z5300 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1689 65),Z6174,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 (R u86 Z2789 86) 117),Z3859⟩,⟨⟨(R u65 Z840 65),(R Z5554 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z6518 u46 46),Z1924,Z1924⟩,(R u57 Z2954 57),Z4258⟩⟩,⟨⟨⟨Z88,(R (R Z4775 u78 78) u107 107),Z88,Z88⟩,⟨Z1176,(R (R Z5759 u106 106) u107 107),Z1176,Z1176⟩,⟨(R u112 (R u111 Z2484 111) 112),(R (R Z7136 u30 30) u64 64),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3427⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1390 91),(R (R Z5867 u124 124) u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2683,(R Z7757 u30 30),Z2683,Z2683⟩,Z3713⟩,⟨⟨(R u68 Z589 68),(R (R Z5365 u103 103) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1760 u106 106),(R Z6278 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2865,Z3882⟩,⟨⟨(R Z941 u27 27),(R Z5583 u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1973,(R Z6626 u64 64),Z1973,Z1973⟩,Z3072,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4796 u78 78) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1233 u96 96),(R (R Z5782 u106 106) u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2506 112),(R Z7430 u46 46),(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3500⟩,⟨⟨(R u65 Z418 65),(R Z5200 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),Z6002,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u53 Z2728 53),Z3756⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5394 u109 109) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6354,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z2910,(R (R Z4012 u78 78) u106 106)⟩,⟨⟨(R u4 Z989 4),(R (R Z5671 u106 106) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2052 u48 48),(R (R Z6698 u46 46) u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R (R Z3183 u30 30) u46 46),(R (R Z4558 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4845 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1291,(R (R Z5806 u107 107) u127 127),Z1291,Z1291⟩,⟨Z2600,(R Z7574 u46 46),Z2600,Z2600⟩,Z3596⟩,⟨⟨Z466,(R (R Z5267 u103 103) u127 127),Z466,Z466⟩,⟨Z1568,(R Z6098 u64 64),Z1568,Z1568⟩,(R u117 Z2752 117),Z3808⟩,⟨⟨(R u79 Z745 79),(R (R Z5533 u103 103) u107 107),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u68 Z1859 68),Z6450,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2933 121),(R Z4043 u78 78)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z5708 u103 103) u106 106) u107 107),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2151,(R Z6900 u64 64),Z2151,Z2151⟩,(R u112 Z3304 112),(R Z4634 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4722 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R (R Z5746 u103 103) u127 127),Z1137,Z1137⟩,⟨(R Z2268 u48 48),(R Z7049 u46 46),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3382⟩,⟨⟨(R u79 Z321 79),(R (R (R Z4868 u78 78) u107 107) u109 109),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1339,(R (R Z5834 u109 109) u127 127),Z1339,Z1339⟩,⟨Z2666,(R Z7681 u64 64),Z2666,Z2666⟩,Z3675⟩,⟨⟨(R u4 Z560 4),Z5308,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1700 65),Z6210,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2809 53),Z3864⟩,⟨⟨Z879,(R (R Z5558 u107 107) u127 127),Z879,Z879⟩,⟨(R Z1945 u46 46),(R Z6530 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2979 121),Z4290⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4780 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1181,(R (R Z5764 u106 106) u109 109),Z1181,Z1181⟩,⟨(R u112 (R u111 Z2488 111) 112),(R Z7151 u64 64),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,Z3456⟩,⟨⟨(R u68 Z371 68),(R Z4892 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,(R Z5871 u127 127),Z1394,Z1394⟩,⟨(R Z2713 u124 124),(R (R Z7768 u30 30) u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3721⟩,⟨⟨Z605,(R (R Z5374 u106 106) u109 109),Z605,Z605⟩,⟨(R Z1764 u106 106),Z6294,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R Z2881 u64 64),Z3886⟩,⟨⟨(R u91 Z958 91),(R (R Z5654 u103 103) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1978,Z6646,Z1978,Z1978⟩,(R Z3078 u64 64),Z4414⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4816 u78 78) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1245 57),(R (R Z5786 u106 106) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7445 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3540⟩,⟨⟨(R u65 Z427 65),(R Z5227 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1496,Z6022,Z1496,Z1496⟩,(R u53 Z2735 53),Z3778⟩,⟨⟨(R u79 Z732 79),(R Z5405 u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1827 4),Z6382,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2917 57),(R (R Z4019 u78 78) u109 109)⟩,⟨⟨(R u68 Z1004 68),(R Z5682 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u112 Z2070 112),(R Z6730 u64 64),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3198,(R (R Z4578 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4850 u78 78) u103 103) u107 107),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1311 u30 30),(R (R Z5810 u107 107) u127 127),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2607,(R Z7604 u64 64),Z2607,Z2607⟩,Z3615⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5275 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u79 Z1593 79),Z6118,(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u53 Z2758 53),Z3827⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z5538 u103 103),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u68 Z1864 68),(R Z6477 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2939 121),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨(R u117 Z1069 117),(R (R Z5715 u103 103) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2161 u46 46),(R Z6958 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3323,(R (R Z4647 u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4690 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1119 86),(R (R Z5723 u103 103) u107 107),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2213,(R Z6981 u64 64),Z2213,Z2213⟩,Z3341⟩,⟨⟨Z225,(R (R (R Z4856 u78 78) u103 103) u124 124),Z225,Z225⟩,⟨Z1326,(R (R Z5816 u107 107) u127 127),Z1326,Z1326⟩,⟨Z2623,(R Z7643 u30 30),Z2623,Z2623⟩,Z3632⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5283 u107 107),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u32 Z1623 32),Z6146,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 Z2782 117),Z3835⟩,⟨⟨(R u32 Z770 32),(R (R Z5543 u106 106) u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u53 Z1883 53),(R Z6490 u64 64),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u57 Z2947 57),(R Z4210 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4731 u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1155,(R (R (R Z5751 u103 103) u124 124) u127 127),Z1155,Z1155⟩,⟨(R Z2320 u46 46),Z7123,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3413⟩,⟨⟨(R u4 Z341 4),(R (R Z4874 u78 78) u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1376 91),(R Z5856 u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2671,(R (R Z7696 u30 30) u64 64),Z2671,Z2671⟩,Z3689⟩,⟨⟨(R u68 Z574 68),(R Z5329 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1729,Z6238,Z1729,Z1729⟩,(R u53 Z2820 53),Z3875⟩,⟨⟨(R u86 Z901 86),(R Z5564 u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1957,(R (R Z6565 u30 30) u64 64),Z1957,Z1957⟩,(R u57 Z3002 57),(R Z4309 u127 127)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4788 u78 78) u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u32 Z1200 32),(R Z5775 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2493 112),(R Z7234 u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3472⟩,⟨⟨(R u68 Z379 68),(R (R Z4897 u78 78) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1422 91),Z5966,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2718 u124 124),(R (R Z7814 u46 46) u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3732⟩,⟨⟨(R u79 Z637 79),(R Z5386 u107 107),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1787,Z6322,Z1787,Z1787⟩,Z2901,(R Z3988 u78 78)⟩,⟨⟨(R u4 Z976 4),(R (R Z5662 u103 103) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2001 u47 47),(R Z6670 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 (R u117 Z3136 117) 121),(R Z4509 u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4823 u78 78) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),(R (R Z5792 u107 107) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2573,(R Z7464 u46 46),Z2573,Z2573⟩,Z3568⟩,⟨⟨Z440,Z5256,Z440,Z440⟩,⟨(R u86 Z1535 86),Z6046,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u117 Z2741 117),Z3786⟩,⟨⟨(R u79 Z737 79),(R Z5417 u127 127),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u4 Z1837 4),Z6406,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2926 57),(R Z4033 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R Z5697 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2089 57),(R Z6747 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3208,(R (R Z4609 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4701,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1125 86),(R (R (R Z5729 u103 103) u109 109) u124 124),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2250,(R Z7008 u64 64),Z2250,Z2250⟩,Z3355⟩,⟨⟨(R Z251 u22 22),(R (R (R Z4860 u78 78) u106 106) u109 109),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1330,(R Z5826 u109 109),Z1330,Z1330⟩,⟨Z2646,(R Z7647 u30 30),Z2646,Z2646⟩,Z3639⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z5289 u109 109) u124 124),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6162,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,(R u117 (R u86 Z2786 86) 117),Z3841⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5549 u106 106),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u117 Z1903 117),Z6514,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2951 57),(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4772 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1162,(R (R Z5756 u106 106) u107 107),Z1162,Z1162⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z7129 u30 30),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3422⟩,⟨⟨(R u4 Z351 4),(R (R Z4879 u78 78) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1387 91),(R Z5862 u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2678,(R Z7728 u46 46),Z2678,Z2678⟩,Z3696⟩,⟨⟨(R u68 Z583 68),(R Z5362 u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1738,Z6266,Z1738,Z1738⟩,(R u117 Z2836 117),Z3879⟩,⟨⟨Z917,(R Z5580 u127 127),Z917,Z917⟩,⟨Z1968,Z6610,Z1968,Z1968⟩,(R u121 (R u91 Z3040 91) 121),Z4374⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4793 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1212 86),(R Z5779 u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u112 Z2498 112),(R Z7349 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3493⟩,⟨⟨(R u1 Z398 1),(R (R Z4901 u78 78) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,Z5982,Z1464,Z1464⟩,(R u53 Z2724 53),Z3738⟩,⟨⟨Z654,(R Z5391 u109 109),Z654,Z654⟩,⟨(R (R Z1813 u103 103) u107 107),Z6342,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,Z2907,(R (R Z4009 u78 78) u106 106)⟩,⟨⟨(R u4 Z984 4),(R Z5667 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2036,(R Z6685 u64 64),Z2036,Z2036⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4542 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4839 u78 78) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),(R Z5802 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2582,(R Z7521 u64 64),Z2582,Z2582⟩,Z3593⟩,⟨⟨Z461,(R (R Z5260 u103 103) u109 109),Z461,Z461⟩,⟨(R u32 Z1555 32),Z6082,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u117 Z2747 117),Z3801⟩,⟨⟨(R u79 Z742 79),Z5530,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1853 68),(R Z6434 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2930 121),(R (R Z4040 u78 78) u124 124)⟩,⟨⟨(R u53 Z1038 53),(R Z5704 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2138,(R Z6846 u30 30),Z2138,Z2138⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4618 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4707 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z5741 u103 103),Z1129,Z1129⟩,⟨(R Z2264 u48 48),(R (R Z7033 u46 46) u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3373⟩,⟨⟨Z291,(R (R (R Z4865 u78 78) u106 106) u124 124),Z291,Z291⟩,⟨Z1336,(R (R Z5831 u109 109) u127 127),Z1336,Z1336⟩,⟨Z2660,(R Z7656 u46 46),Z2660,Z2660⟩,Z3651⟩,⟨⟨(R u4 Z554 4),(R Z5302 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1692 65),Z6178,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2806,Z3860⟩,⟨⟨(R u65 Z845 65),(R Z5555 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z6519 u46 46),Z1925,Z1925⟩,(R u57 Z2955 57),Z4266⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4776 u78 78) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1177,(R (R (R Z5760 u106 106) u107 107) u127 127),Z1177,Z1177⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z7141 u46 46),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3428⟩,⟨⟨(R u68 Z365 68),(R Z4889 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1391 91),(R Z5868 u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2690,(R Z7761 u30 30),Z2690,Z2690⟩,Z3715⟩,⟨⟨(R u68 Z590 68),(R (R Z5370 u103 103) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1761,(R Z6280 u46 46),Z1761,Z1761⟩,Z2871,Z3883⟩,⟨⟨(R Z942 u27 27),(R Z5584 u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1974,Z6630,Z1974,Z1974⟩,(R Z3073 u64 64),Z4398⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4798 u78 78) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1235,(R (R Z5783 u106 106) u124 124),Z1235,Z1235⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7433 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3503⟩,⟨⟨(R u65 Z421 65),Z5204,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),Z6006,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u53 Z2729 53),Z3763⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5395 u109 109),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1818,Z6358,Z1818,Z1818⟩,Z2911,(R (R Z4016 u78 78) u107 107)⟩,⟨⟨(R u4 Z990 4),(R (R Z5672 u107 107) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2053,(R (R Z6700 u46 46) u64 64),Z2053,Z2053⟩,Z3195,(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4846 u78 78) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1296,(R Z5807 u107 107),Z1296,Z1296⟩,⟨Z2601,(R Z7577 u64 64),Z2601,Z2601⟩,Z3611⟩,⟨⟨(R Z487 u78 78),(R (R Z5268 u106 106) u107 107),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1579 u15 15) u27 27),Z6106,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,(R u53 Z2754 53),Z3809⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z5534 u103 103) u109 109),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u68 Z1860 68),(R Z6454 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2934 121),(R Z4044 u78 78)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z5709 u103 103) u106 106) u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z2157 u46 46),(R Z6916 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z4638 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4725 u124 124) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R (R Z5747 u103 103) u124 124),Z1146,Z1146⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z7078 u46 46),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3384⟩,⟨⟨(R Z330 u103 103),(R (R Z4870 u78 78) u107 107),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1340,(R (R Z5835 u109 109) u124 124),Z1340,Z1340⟩,⟨Z2667,(R Z7683 u46 46),Z2667,Z2667⟩,Z3677⟩,⟨⟨(R u4 Z561 4),(R Z5309 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1706,Z6214,Z1706,Z1706⟩,(R u53 Z2810 53),Z3866⟩,⟨⟨(R Z885 u22 22),(R Z5560 u109 109),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1947,(R Z6546 u30 30),Z1947,Z1947⟩,(R u121 Z2981 121),Z4294⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4781 u78 78) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1182,(R (R (R Z5765 u106 106) u109 109) u124 124),Z1182,Z1182⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z7163 u46 46),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3458⟩,⟨⟨(R u68 Z372 68),(R (R Z4893 u78 78) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1407 32),(R (R Z5872 u124 124) u127 127),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2714 u124 124),(R Z7781 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3725⟩,⟨⟨Z606,(R Z5376 u106 106),Z606,Z606⟩,⟨Z1765,Z6298,Z1765,Z1765⟩,Z2882,(R Z3894 u78 78)⟩,⟨⟨(R u91 Z961 91),(R (R Z5655 u103 103) u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1981,(R Z6650 u64 64),Z1981,Z1981⟩,(R u57 (R u53 Z3110 53) 57),(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4817 u78 78) u107 107),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1253 57),(R (R (R Z5787 u106 106) u124 124) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7451 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩,⟨⟨(R u65 Z428 65),Z5233,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1498,(R Z6026 u64 64),Z1498,Z1498⟩,(R u53 Z2736 53),Z3780⟩,⟨⟨(R u79 Z733 79),(R Z5407 u127 127),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1828 4),(R Z6386 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2918 57),(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R u68 Z1006 68),(R Z5683 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u112 Z2073 112),Z6734,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3200,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4851 u78 78) u103 103) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1313 u30 30),(R (R Z5811 u107 107) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2608,(R Z7632 u64 64),Z2608,Z2608⟩,Z3617⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5276 u106 106) u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z6122,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,(R u53 Z2759 53),Z3828⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z5539 u103 103) u124 124),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1865,(R Z6478 u46 46),Z1865,Z1865⟩,(R u121 Z2942 121),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u86 Z1105 86),(R (R (R Z5716 u103 103) u106 106) u127 127),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2191,(R Z6967 u46 46),Z2191,Z2191⟩,Z3325,Z4678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4692 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1120 86),(R (R (R Z5724 u103 103) u107 107) u127 127),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2215 u47 47),(R Z6991 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3351⟩,⟨⟨Z228,(R (R Z4857 u78 78) u103 103),Z228,Z228⟩,⟨Z1327,(R Z5823 u109 109),Z1327,Z1327⟩,⟨Z2634,(R Z7644 u30 30),Z2634,Z2634⟩,Z3633⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z5284 u107 107) u127 127),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6150,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u117 (R u86 Z2783 86) 117),Z3837⟩,⟨⟨(R u32 Z772 32),(R Z5545 u106 106),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u53 Z1885 53),(R Z6494 u30 30),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2948 57),(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4732 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1158,(R (R Z5752 u103 103) u127 127),Z1158,Z1158⟩,⟨(R Z2321 u47 47),(R Z7124 u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3417⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1377 91),(R Z5859 u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2672,(R Z7701 u46 46),Z2672,Z2672⟩,Z3690⟩,⟨⟨(R u68 Z577 68),(R Z5339 u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1734,Z6242,Z1734,Z1734⟩,(R u53 Z2821 53),Z3876⟩,⟨⟨(R u86 Z903 86),(R (R Z5565 u109 109) u127 127),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1961,(R (R Z6566 u30 30) u64 64),Z1961,Z1961⟩,(R u57 Z3010 57),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4789 u78 78) u106 106),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u32 Z1202 32),(R (R Z5776 u106 106) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2494 112),(R Z7255 u30 30),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3488⟩,⟨⟨Z387,(R (R Z4898 u78 78) u124 124),Z387,Z387⟩,⟨(R u91 Z1423 91),Z5970,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u53 Z2721 53),(R (R Z7829 u46 46) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3733⟩,⟨⟨(R u79 Z639 79),(R (R Z5387 u107 107) u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1788,Z6326,Z1788,Z1788⟩,Z2903,(R Z3994 u78 78)⟩,⟨⟨(R u4 Z978 4),(R (R Z5663 u106 106) u107 107),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2003 u47 47),(R Z6673 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4824 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5793 u107 107) u109 109) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2576,Z7468,Z2576,Z2576⟩,Z3570⟩,⟨⟨Z452,(R Z5257 u127 127),Z452,Z452⟩,⟨(R u86 Z1544 86),Z6054,(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R u117 Z2742 117),Z3787⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z5521 u103 103),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u4 Z1838 4),Z6418,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2927 57),(R Z4035 u78 78)⟩,⟨⟨(R u68 Z1015 68),Z5700,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2095 57),(R Z6819 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3209,(R (R Z4610 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1126 86),(R (R Z5730 u103 103) u109 109),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2252,(R Z7015 u64 64),Z2252,Z2252⟩,Z3357⟩,⟨⟨(R Z254 u22 22),(R (R Z4862 u78 78) u106 106),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1331,(R (R Z5827 u109 109) u127 127),Z1331,Z1331⟩,⟨Z2647,(R (R Z7648 u30 30) u46 46),Z2647,Z2647⟩,Z3641⟩,⟨⟨Z546,(R Z5290 u109 109),Z546,Z546⟩,⟨(R u1 Z1663 1),(R Z6166 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2787 117),Z3854⟩,⟨⟨(R u1 Z814 1),(R (R Z5550 u106 106) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),Z6515,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2952 57),Z4246⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4773 u78 78) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1163,(R (R Z5757 u106 106) u107 107),Z1163,Z1163⟩,⟨(R u112 (R u111 Z2482 111) 112),(R (R Z7133 u30 30) u46 46),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3424⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1388 91),(R Z5865 u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2680,(R (R Z7740 u30 30) u64 64),Z2680,Z2680⟩,Z3707⟩,⟨⟨(R u68 Z586 68),(R (R Z5363 u103 103) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1744,Z6270,Z1744,Z1744⟩,(R u117 Z2845 117),Z3880⟩,⟨⟨(R Z938 u27 27),(R Z5581 u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1971,(R Z6614 u46 46),Z1971,Z1971⟩,Z3060,(R Z4377 u103 103)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4794 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1221 86),(R (R Z5780 u106 106) u124 124),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u112 Z2499 112),(R Z7360 u30 30),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3495⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1469 u30 30),Z5986,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u53 Z2725 53),Z3739⟩,⟨⟨Z657,(R Z5392 u109 109),Z657,Z657⟩,⟨(R Z1814 u103 103),(R Z6346 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2908,(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R u4 Z986 4),(R (R Z5669 u106 106) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2040,(R Z6686 u64 64),Z2040,Z2040⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z4549 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4840 u78 78) u107 107),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1288,(R Z5803 u107 107),Z1288,Z1288⟩,⟨Z2585,(R Z7522 u30 30),Z2585,Z2585⟩,Z3594⟩,⟨⟨Z462,(R (R Z5265 u103 103) u124 124),Z462,Z462⟩,⟨(R u32 Z1557 32),(R Z6086 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u117 Z2748 117),Z3803⟩,⟨⟨(R u79 Z743 79),(R Z5531 u127 127),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u68 Z1854 68),Z6442,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2931 121),(R Z4041 u78 78)⟩,⟨⟨(R u53 Z1041 53),(R (R Z5706 u124 124) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2140,(R Z6883 u64 64),Z2140,Z2140⟩,(R (R Z3235 u47 47) u64 64),(R (R Z4619 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4714,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,(R (R Z5744 u103 103) u124 124),Z1134,Z1134⟩,⟨Z2266,(R Z7036 u64 64),Z2266,Z2266⟩,Z3375⟩,⟨⟨(R Z302 u15 15),(R (R Z4866 u78 78) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1337,(R (R Z5832 u109 109) u124 124),Z1337,Z1337⟩,⟨Z2661,(R Z7659 u64 64),Z2661,Z2661⟩,Z3671⟩,⟨⟨(R u4 Z555 4),Z5305,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1694 65),Z6182,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2807 53),Z3861⟩,⟨⟨Z859,(R (R Z5556 u107 107) u124 124),Z859,Z859⟩,⟨Z1931,Z6526,Z1931,Z1931⟩,(R u57 Z2956 57),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4778 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1179,(R (R Z5762 u106 106) u109 109),Z1179,Z1179⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z7144 u64 64),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,Z3430⟩,⟨⟨(R u68 Z366 68),(R Z4890 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1392 91),(R Z5869 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2693,(R (R Z7764 u30 30) u46 46),Z2693,Z2693⟩,Z3716⟩,⟨⟨(R u68 Z592 68),(R Z5371 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1762 u106 106),Z6286,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2878,Z3884⟩,⟨⟨(R u91 Z948 91),(R (R Z5585 u124 124) u127 127),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1975,Z6634,Z1975,Z1975⟩,(R Z3074 u64 64),Z4406⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4814 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),(R Z5784 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7440 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3505⟩,⟨⟨(R u65 Z422 65),(R Z5207 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1473,Z6010,Z1473,Z1473⟩,(R u53 Z2731 53),Z3775⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5396 u109 109) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u4 Z1822 4),(R Z6362 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2914 57),(R (R Z4017 u78 78) u109 109)⟩,⟨⟨(R u68 Z999 68),(R Z5678 u107 107),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2054 u48 48),(R Z6709 u64 64),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3196,(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4848 u78 78) u127 127),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1302,(R (R Z5808 u107 107) u124 124),Z1302,Z1302⟩,⟨Z2602,(R Z7588 u30 30),Z2602,Z2602⟩,Z3613⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5269 u106 106) u109 109),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1590 91),Z6110,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u53 Z2755 53),Z3823⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z5536 u103 103),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u68 Z1862 68),(R Z6456 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2936 121),(R (R Z4045 u78 78) u127 127)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5712 u103 103) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2159 u46 46),(R Z6931 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3317,(R (R Z4645 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4726 u124 124) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1150,(R Z5748 u103 103),Z1150,Z1150⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7094 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3385⟩,⟨⟨Z334,(R (R Z4871 u78 78) u107 107),Z334,Z334⟩,⟨(R u91 Z1373 91),(R (R (R Z5836 u109 109) u124 124) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2668,(R (R Z7684 u46 46) u64 64),Z2668,Z2668⟩,Z3680⟩,⟨⟨(R u4 Z563 4),(R Z5310 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1712,(R Z6218 u46 46),Z1712,Z1712⟩,(R u53 Z2817 53),Z3868⟩,⟨⟨(R Z887 u22 22),(R Z5561 u109 109),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1948 u46 46),(R Z6550 u30 30),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2999,Z4298⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4782 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1187 32),(R (R Z5766 u106 106) u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 (R u111 Z2490 111) 112),(R Z7168 u46 46),(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,Z3469⟩,⟨⟨(R u68 Z373 68),(R Z4894 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1409,Z5954,Z1409,Z1409⟩,⟨Z2715,(R Z7786 u64 64),Z2715,Z2715⟩,Z3726⟩,⟨⟨Z607,(R (R Z5379 u106 106) u124 124),Z607,Z607⟩,⟨Z1771,Z6302,Z1771,Z1771⟩,(R Z2883 u64 64),(R Z3982 u78 78)⟩,⟨⟨Z966,(R Z5659 u103 103),Z966,Z966⟩,⟨Z1984,Z6654,Z1984,Z1984⟩,(R u57 (R u53 Z3116 53) 57),(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4818 u78 78) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1254 57),(R (R Z5788 u106 106) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7452 u30 30) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3563⟩,⟨⟨(R u65 Z430 65),(R Z5234 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,Z6030,Z1499,Z1499⟩,(R u117 Z2737 117),Z3782⟩,⟨⟨(R u79 Z734 79),(R Z5411 u127 127),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u4 Z1831 4),Z6394,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2920 57),(R Z4026 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5684 u109 109) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u112 Z2076 112),Z6740,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3201,(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4853 u78 78) u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1314 u30 30),(R (R Z5813 u107 107) u127 127),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2609,(R Z7633 u30 30),Z2609,Z2609⟩,Z3619⟩,⟨⟨Z493,(R (R Z5277 u107 107) u109 109),Z493,Z493⟩,⟨(R u32 Z1611 32),Z6126,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2761 53),Z3829⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z5540 u103 103),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1871,(R Z6480 u46 46),Z1871,Z1871⟩,(R u121 Z2943 121),Z4190⟩,⟨⟨(R u86 Z1113 86),(R (R (R Z5717 u103 103) u107 107) u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2198,(R Z6970 u64 64),Z2198,Z2198⟩,Z3331,Z4679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4694,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1123 86),(R (R Z5727 u103 103) u109 109),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2242,(R (R Z7000 u30 30) u64 64),Z2242,Z2242⟩,Z3352⟩,⟨⟨(R Z249 u22 22),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1328,(R Z5824 u109 109),Z1328,Z1328⟩,⟨Z2635,(R Z7645 u30 30),Z2635,Z2635⟩,Z3635⟩,⟨⟨(R u91 Z522 91),(R Z5286 u109 109),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6153 u46 46),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u117 Z2784 117),Z3839⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z5547 u106 106),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u53 Z1888 53),Z6506,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2949 57),(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4768 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1160,(R (R (R Z5753 u106 106) u107 107) u109 109),Z1160,Z1160⟩,⟨(R u112 Z2388 112),Z7126,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3418⟩,⟨⟨(R u4 Z346 4),(R (R Z4877 u78 78) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1384 91),(R Z5860 u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2673,(R Z7704 u64 64),Z2673,Z2673⟩,Z3691⟩,⟨⟨(R u68 Z580 68),(R Z5355 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1735,Z6246,Z1735,Z1735⟩,(R u53 Z2822 53),Z3877⟩,⟨⟨(R u86 Z908 86),(R Z5574 u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1963,Z6594,Z1963,Z1963⟩,(R u57 Z3011 57),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4790 u78 78) u107 107),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1205 u22 22),(R Z5777 u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u112 Z2495 112),(R Z7333 u30 30),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3489⟩,⟨⟨(R u1 Z389 1),(R Z4899 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5974,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u53 Z2722 53),(R (R Z7845 u46 46) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3735⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5388 u107 107),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1789,Z6330,Z1789,Z1789⟩,Z2904,(R Z3996 u78 78)⟩,⟨⟨(R u4 Z980 4),(R (R Z5664 u106 106) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2030,(R Z6674 u46 46),Z2030,Z2030⟩,Z3158,(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4825 u78 78) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5794 u107 107) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2579,(R Z7479 u46 46),Z2579,Z2579⟩,Z3589⟩,⟨⟨Z453,(R (R Z5258 u103 103) u106 106),Z453,Z453⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6062 u30 30),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u117 Z2744 117),Z3789⟩,⟨⟨(R u79 Z739 79),(R Z5522 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u68 Z1848 68),Z6422,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2928 57),(R Z4036 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R Z5701 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2100 57),(R Z6825 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3232 u47 47) u64 64),(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4705 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1127 86),(R (R (R Z5731 u103 103) u109 109) u127 127),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2256,(R Z7021 u64 64),Z2256,Z2256⟩,Z3359⟩,⟨⟨(R Z276 u78 78),(R (R Z4863 u78 78) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1334,(R (R Z5829 u109 109) u124 124),Z1334,Z1334⟩,⟨Z2648,(R Z7650 u30 30),Z2648,Z2648⟩,Z3642⟩,⟨⟨(R u4 Z548 4),(R (R Z5291 u109 109) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1680,Z6170,Z1680,Z1680⟩,(R u117 (R u86 Z2788 86) 117),Z3858⟩,⟨⟨(R u1 Z817 1),(R (R Z5551 u107 107) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z6517 u46 46),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R u57 Z2953 57),(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4774 u78 78) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1167,(R (R (R Z5758 u106 106) u107 107) u124 124),Z1167,Z1167⟩,⟨(R u112 (R u111 Z2483 111) 112),(R Z7135 u30 30),(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,Z3425⟩,⟨⟨(R u4 Z353 4),(R (R Z4881 u78 78) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1389 91),(R Z5866 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2681,(R Z7746 u30 30),Z2681,Z2681⟩,Z3710⟩,⟨⟨(R u68 Z587 68),(R (R Z5364 u103 103) u107 107),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1750,Z6274,Z1750,Z1750⟩,Z2859,Z3881⟩,⟨⟨Z940,Z5582,Z940,Z940⟩,⟨Z1972,Z6622,Z1972,Z1972⟩,Z3062,(R Z4379 u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4795 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1224 86),(R Z5781 u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u112 Z2500 112),(R Z7424 u30 30),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3498⟩,⟨⟨(R u65 Z415 65),(R (R Z4903 u78 78) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),(R Z5990 u30 30),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u53 Z2726 53),Z3741⟩,⟨⟨Z663,(R Z5393 u109 109),Z663,Z663⟩,⟨(R Z1815 u107 107),Z6350,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2909,(R (R Z4011 u78 78) u106 106)⟩,⟨⟨(R u4 Z987 4),(R Z5670 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2051 u48 48),(R Z6694 u46 46),(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4551 u103 103) u127 127)⟩⟩,⟨⟨⟨Z175,(R (R Z4841 u78 78) u109 109),Z175,Z175⟩,⟨Z1290,(R Z5805 u107 107),Z1290,Z1290⟩,⟨Z2599,(R Z7568 u30 30),Z2599,Z2599⟩,Z3595⟩,⟨⟨Z464,(R Z5266 u103 103),Z464,Z464⟩,⟨(R u32 Z1562 32),Z6094,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u117 Z2751 117),Z3806⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z5532 u103 103) u106 106),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u68 Z1857 68),(R Z6446 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2932 121),(R Z4042 u78 78)⟩,⟨⟨(R u53 Z1043 53),(R Z5707 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2145,(R Z6891 u30 30),Z2145,Z2145⟩,(R Z3237 u47 47),(R Z4626 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4718 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R Z5745 u103 103),Z1135,Z1135⟩,⟨(R Z2267 u48 48),(R Z7043 u30 30),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3376⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4867 u78 78) u106 106) u127 127),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1338,(R Z5833 u109 109),Z1338,Z1338⟩,⟨Z2665,(R Z7674 u46 46),Z2665,Z2665⟩,Z3674⟩,⟨⟨(R u4 Z557 4),(R Z5307 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),Z6206,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2808 53),Z3862⟩,⟨⟨Z864,(R Z5557 u107 107),Z864,Z864⟩,⟨Z1937,(R Z6529 u64 64),Z1937,Z1937⟩,(R u121 Z2977 121),(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4779 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1180,(R (R Z5763 u106 106) u109 109),Z1180,Z1180⟩,⟨(R u112 (R u111 Z2487 111) 112),Z7150,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3451⟩,⟨⟨(R u68 Z367 68),(R (R Z4891 u78 78) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1393 91),(R (R Z5870 u124 124) u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2696,(R (R (R Z7765 u30 30) u46 46) u64 64),Z2696,Z2696⟩,Z3719⟩,⟨⟨Z599,(R (R Z5372 u103 103) u127 127),Z599,Z599⟩,⟨(R Z1763 u106 106),(R Z6290 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2880 u64 64),Z3885⟩,⟨⟨(R u91 Z954 91),(R Z5586 u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1976,(R Z6638 u46 46),Z1976,Z1976⟩,(R Z3075 u64 64),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4815 u78 78) u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1244 57),(R (R Z5785 u106 106) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7443 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3536⟩,⟨⟨(R u65 Z424 65),(R Z5224 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1495,(R Z6014 u46 46),Z1495,Z1495⟩,(R u53 Z2732 53),Z3776⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5403,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u4 Z1825 4),Z6374,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2916 57),(R (R Z4018 u78 78) u109 109)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5679 u107 107) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2056 u48 48),(R Z6710 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3197,(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4849 u78 78) u103 103) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1310 u30 30),(R Z5809 u107 107),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2606,(R Z7601 u46 46),Z2606,Z2606⟩,Z3614⟩,⟨⟨(R Z490 u106 106),(R Z5271 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z6114,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,(R u53 Z2756 53),Z3826⟩,⟨⟨(R u79 Z748 79),(R Z5537 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1863 68),Z6470,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2938 121),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2160,(R Z6945 u64 64),Z2160,Z2160⟩,Z3319,(R (R Z4646 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4729 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R (R Z5749 u103 103) u127 127),Z1151,Z1151⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7108 u30 30),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3386⟩,⟨⟨(R u4 Z335 4),(R (R Z4872 u78 78) u107 107),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1374 91),(R (R Z5837 u109 109) u127 127),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2669,(R (R Z7693 u30 30) u46 46),Z2669,Z2669⟩,Z3683⟩,⟨⟨(R u4 Z564 4),(R (R Z5311 u124 124) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1720,Z6226,Z1720,Z1720⟩,(R u53 Z2818 53),Z3873⟩,⟨⟨Z888,(R Z5562 u109 109),Z888,Z888⟩,⟨(R Z1949 u46 46),(R (R Z6554 u30 30) u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z3000 57),(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4783 u78 78) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1190 32),(R (R (R Z5767 u106 106) u109 109) u127 127),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 Z2491 112),(R (R Z7169 u46 46) u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3470⟩,⟨⟨(R u68 Z377 68),(R (R Z4895 u78 78) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1412 32),Z5958,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2716 u124 124),(R Z7790 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3727⟩,⟨⟨Z609,(R (R Z5381 u106 106) u127 127),Z609,Z609⟩,⟨Z1776,Z6306,Z1776,Z1776⟩,Z2894,(R Z3984 u78 78)⟩,⟨⟨Z970,(R (R Z5660 u103 103) u124 124),Z970,Z970⟩,⟨(R Z1998 u47 47),(R Z6658 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 (R u53 Z3122 53) 57),Z4498⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4820 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5790 u107 107) u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7457 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3564⟩,⟨⟨(R u65 Z431 65),(R Z5249 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u86 Z1531 86),Z6038,(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u117 Z2738 117),Z3783⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z5414 u127 127),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u4 Z1833 4),(R Z6398 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2921 57),(R Z4031 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5686 u109 109) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2083,(R Z6744 u46 46),Z2083,Z2083⟩,Z3205,(R (R Z4586 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4854 u78 78) u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1316,(R (R Z5814 u107 107) u124 124),Z1316,Z1316⟩,⟨Z2611,(R Z7639 u46 46),Z2611,Z2611⟩,Z3620⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5281 u107 107),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1612 32),(R Z6130 u30 30),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u117 Z2780 117),Z3830⟩,⟨⟨(R u79 Z752 79),(R (R Z5541 u103 103) u127 127),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u53 Z1874 53),Z6486,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2945 121),Z4198⟩,⟨⟨(R u86 Z1114 86),(R (R Z5721 u103 103) u107 107),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2210 u47 47),(R Z6972 u30 30),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3337,(R Z4682 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23423 ok23423)
