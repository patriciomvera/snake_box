import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s33556 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 6789194543922755797030) (lf 90117)) (node (lf 7046766629) (lf 1135032459349426276) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1144026463994478646) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 1022425976996937748) (lf 7315693645) (lf 7315693645))) (node (node (lf 1384601) (lf 3506559) (lf 127550328799294) (lf 1384601)) (node (lf 1071953480082833550) (lf 963872580610506780) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16443482329) (lf 9150548933142830039098) (lf 16443482329) (lf 16443482329)) (node (lf 2023651) (lf 16845766704) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 1035926877187244037) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 6862999539014284247086) (lf 34638307581975) (lf 34638307581975)) (node (lf 9150593986187843141784) (lf 1117005965339344974) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121530463204868280) (lf 103363488743436) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805797015) (lf 1026933973664432206) (lf 10805797015) (lf 10805797015)) (node (lf 103366442483872) (lf 927840484519755828) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076870068535266394278) (lf 1135043453861691482) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277083) (lf 8560181044298291658772) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3375461) (lf 1044926379995037734) (lf 1335431)) (node (lf 3959808043) (lf 1144046255673950320) (lf 3959808043) (lf 3959808043)) (node (lf 990904631520952460) (lf 1144031961552699446) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584210991) (lf 1022405086678351898) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 9060433948) (lf 14765572166) (lf 7453250302387237781643)) (node (lf 1974449) (lf 1135019264605519900) (lf 1974449) (lf 1974449)) (node (lf 48934106587159) (lf 9150611983537613340730) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 16845865020) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256777044238889312262) (lf 123154228576310) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 136901614280857) (lf 7600896323561772761134) (lf 136901614280857) (lf 136901614280857)) (node (lf 8523571287) (lf 9298194954321929224270) (lf 8523571287) (lf 8523571287)) (node (lf 1139548161054572732) (lf 738668409583337486) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1297089471455625232) (lf 1026938371845161046) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125907840344261) (lf 8265069185507607035956) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803303) (lf 9372063005305799114848) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260711) (lf 103364159832086) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3539307) (lf 11811815472) (lf 1613957)) (node (lf 12685025445) (lf 1008901980485435420) (lf 12685025445) (lf 12685025445)) (node (lf 1071970524325265550) (lf 1135032458745249846) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040714415) (lf 124809335013408) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 139646432673797) (lf 11745222795) (lf 11745222795)) (node (lf 837768498751226002) (lf 1117010363385823260) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068054) (lf 963882476483821644) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800679) (lf 811088) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393367) (lf 963872583764852794) (lf 12416393367) (lf 12416393367)) (node (lf 1126003273486385306) (lf 8486430111093989425198) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709823844512) (lf 8486511197877514797142) (lf 123709823844512) (lf 123709823844512)) (node (lf 3547567) (lf 1044913185855356942) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 126450683035653) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 8486511179185817124916) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052578913616040) (lf 9298276037806919712880) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227961) (lf 103364428267546) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335897) (lf 3449251) (lf 103359462228028) (lf 335897)) (node (lf 26941189349391) (lf 1135006070465789980) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461164236816) (lf 8855355991966666555450) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958563) (lf 1022413883576811558) (lf 958563) (lf 958563))) (node (node (lf 10805715087) (lf 1080959577006932014) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 1035953265466703900) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272279) (lf 8855473095452583051340) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543863466164312) (lf 990869992742436876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10404368996933625331722) (lf 112159112249420) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 2072765) (lf 8412724199592309817390) (lf 2072765) (lf 2072765)) (node (lf 9003074085041039229124) (lf 1026943867054456922) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326223) (lf 738671708118220820) (lf 3326223) (lf 3326223))) (node (node (lf 88859811084653856798556166) (lf 1035951068523839584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 9372062981116543303732) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 1022401787338113038) (lf 1941675) (lf 1941675)) (node (lf 3260741) (lf 127554087092256) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286727) (lf 3277145) (lf 6936804525309719674918) (lf 286727)) (node (lf 11342766245) (lf 1080990363332509798) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1026933971449659446) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 1044959918052671508) (lf 16175177933) (lf 16175177933))) (node (node (lf 1138699) (lf 136348368306183) (lf 1802302) (lf 1138699)) (node (lf 62125695688721) (lf 1035930175722176540) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443449493) (lf 1035930175722438714) (lf 16443449493) (lf 16443449493)) (node (lf 2056403) (lf 1022435875017654328) (lf 2056403) (lf 2056403))) (node (node (lf 29139004497941) (lf 1116991672560844852) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730988573316399126) (lf 9297969756748374245422) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305037) (lf 8486511193479468286030) (lf 15101305037) (lf 15101305037)) (node (lf 1007675) (lf 9395896332) (lf 1007675) (lf 1007675))) (node (node (lf 87971266216078) (lf 1080977169327194190) (lf 87971266216078) (lf 87971266216078)) (node (lf 13356277955) (lf 1144013269854765108) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 8855464099248444571744) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178785) (lf 990879889018322966) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3506533) (lf 828759093828583472) (lf 1335443)) (node (lf 1400995) (lf 1144050653250650117) (lf 1400995) (lf 1400995)) (node (lf 1062970472097415308) (lf 136347495645238) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523735119) (lf 124804905173018) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000833945388945089052676) (lf 125353251864604) (lf 1802320) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1008919572671741980) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 9298194943326812946490) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 2056254) (lf 16712114357) (lf 16712114357))) (node (node (lf 1677910037) (lf 126452763508790) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 8486340039101441851438) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 9372026966613175435342) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 990883187016384526) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1319057) (lf 1117010363385823237) (lf 1319057) (lf 1319057)) (node (lf 56630151028807) (lf 9298086853637220974644) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915945) (lf 9150666049822886068324) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522863) (lf 108861718052886) (lf 3522863) (lf 3522863)))) (node (node (node (lf 581639) (lf 3441009) (lf 846777889176649784) (lf 581639)) (node (lf 12684927117) (lf 1116988373152940060) (lf 12684927117) (lf 12684927117)) (node (lf 53331750412365) (lf 1117024657037197366) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 16845635616) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187857) (lf 810743599364210734) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 125351037190172) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 9150548943038434689100) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 1044959922616074328) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877013) (lf 1035930177802911802) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504349) (lf 9371873826633658515502) (lf 33539064504349) (lf 33539064504349)) (node (lf 811043) (lf 9371954913417183887446) (lf 811043) (lf 811043)) (node (lf 3227913) (lf 107761669537806) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 136348368306266) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 9371954894725486215220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 1022398488668962828) (lf 892971) (lf 892971)) (node (lf 3440955) (lf 14765211674) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1106053) (lf 3375485) (lf 107764756545596) (lf 1106053)) (node (lf 34637770743823) (lf 113254932594716) (lf 34637770743823) (lf 34637770743823)) (node (lf 5839151123) (lf 7896134307331279798330) (lf 5839151123) (lf 5839151123)) (node (lf 974931) (lf 1022425978204897318) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 1135002772535476270) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 1144039658134208540) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 9372081008709192351820) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456473) (lf 990876589812301836) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888236565) (lf 1035940071326973957) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705583) (lf 9298167915131978907694) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 1135030259721961562) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277077) (lf 792714903646765076) (lf 3277077) (lf 3277077))) (node (node (lf 783718705347707014) (lf 1117015861950873696) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 963872580610506806) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 1022435872199081998) (lf 1958059) (lf 1958059)) (node (lf 3211591) (lf 8560081973902582349860) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 101166210285606) (lf 286739)) (node (lf 11879653541) (lf 1135033558256893957) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 1144027563506122806) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941733) (lf 1022408384944848918) (lf 1941733) (lf 1941733))) (node (node (lf 9597722763) (lf 98965106622492) (lf 1044942872669454404) (lf 9597722763)) (node (lf 16174686383) (lf 1144016568389681180) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854691524) (lf 1144016568389943354) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1728691) (lf 124807186726972) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931263069331460) (lf 1144013270325116980) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279136281) (lf 963865983540707374) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553499295948) (lf 9371954909019137376334) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 8559955861018387841038) (lf 2072701) (lf 2072701))) (node (node (lf 10335993998) (lf 1144027563506122757) (lf 10335993998) (lf 10335993998)) (node (lf 1613893) (lf 8486340042399976734772) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 8855473106447699329120) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326241) (lf 990883187553255446) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1089541) (lf 3424615) (lf 96762392461360) (lf 1089541)) (node (lf 12550791339) (lf 1144052852743716988) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 1035951066443415606) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114734831) (lf 15234973722) (lf 17114734831) (lf 17114734831))) (node (node (lf 918813498284261508) (lf 131950455947292) (lf 15571058792) (lf 918813498284261508)) (node (lf 3691405347) (lf 1117005965339246620) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748119) (lf 9372026955618059157562) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 1022435875957178438) (lf 2007269) (lf 2007269))) (node (node (lf 2214797333) (lf 136347495350279) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 9371783754641110941742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287299617) (lf 1008923970718351446) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114808558) (lf 990888684574605326) (lf 17114808558) (lf 17114808558))) (node (node (lf 15100813457) (lf 1135024762768031830) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 8855401024664405458996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 9372063007504822370404) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309873) (lf 127553416003606) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3391859) (lf 1044936275599540280) (lf 1630343)) (node (lf 1062952877965000868) (lf 837768490630152220) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62127843418185) (lf 1144050653250650166) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312604388730732592) (lf 1022424878559035428) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957263) (lf 927837189676056622) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 138546787336220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769417) (lf 1080976068271882316) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 1802339) (lf 16712130775) (lf 16712130775))) (node (node (lf 7969822190145161576596) (lf 1116994971095728186) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1423205656064065564) (lf 9150548926545760272430) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1859747) (lf 9298194958719975735382) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 9530114062) (lf 3195149) (lf 3195149))) (node (node (lf 15369314469) (lf 138546787336199) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 9371972909123995729972) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 1022418279878557708) (lf 811083) (lf 811083)) (node (lf 3244349) (lf 7969786161343779700768) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1646727) (lf 3473789) (lf 120958896177212) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 125351036895260) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728707) (lf 8855364999165921312826) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 1044959919260631078) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 98964972421172) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 1144040757645852700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043033) (lf 8486466157483194499150) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238713) (lf 87970325725196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025429) (lf 1117004866700378188) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685090977) (lf 9371981913024715604014) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563847118798886) (lf 1135032458745249882) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211543) (lf 990893083023835156) (lf 3211543) (lf 3211543))) (node (node (lf 1035923583015338118) (lf 1144037459580928096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 1035930175722176566) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 1022401787740766228) (lf 2056363) (lf 2056363)) (node (lf 3375437) (lf 846766895268331556) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 91264834322470) (lf 1335429)) (node (lf 15637815465) (lf 1117024657909678192) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849485) (lf 1035945568885194806) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 1022435872735952918) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 102258473926661) (lf 127556503011396) (lf 10403045515)) (node (lf 16174686383) (lf 1008918473160097820) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269451923604) (lf 9150593969139103825978) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121131109) (lf 1022435875286089788) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 113258623778870) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 1080959575597170734) (lf 12416622761) (lf 12416622761)) (node (lf 6510272591) (lf 9298185947122674466894) (lf 6510272591) (lf 6510272591)) (node (lf 1711436586065690684) (lf 84671925010446) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1297054836503805968) (lf 117656670388310) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 11953940561512800755716) (lf 7600977391653600460852) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642281) (lf 9150666047623862812768) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 828744800177422358) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3359083) (lf 8560181059691454447664) (lf 565253)) (node (lf 11879669901) (lf 918829986595848220) (lf 11879669901) (lf 11879669901)) (node (lf 113813078204559) (lf 1144037459110920246) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1022420480244023328) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593105863934074886) (lf 136348502523932) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12148170915) (lf 1008923970718318620) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 927853679464792140) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523817079) (lf 16845946950) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972959257) (lf 139646903238710) (lf 5972959257) (lf 5972959257)) (node (lf 103916399648939) (lf 7896134300734210031662) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709823844512) (lf 1117010363385856086) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260675) (lf 101164599672846) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 1144031962157006934) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 1080962874132348980) (lf 127007083520195) (lf 127007083520195)) (node (lf 9150666052579048063144) (lf 9372026979807314968678) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424567) (lf 96767358402586) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598023) (lf 3252619) (lf 990910677626060856) (lf 598023)) (node (lf 1062952877964951692) (lf 1008905279020367900) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 62128917192721) (lf 918836584605384762) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124990128) (lf 90168208523300) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288604689) (lf 1008901983103090734) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 1080987063388209180) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900407449987498008) (lf 9150593979034708475980) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1144050661371723990) (lf 16846225512) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 50031738724379) (lf 1144016568860000314) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 1080959575597465646) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280612) (lf 9372026971011221946454) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211535) (lf 82473304375316) (lf 3211535) (lf 3211535))) (node (node (lf 56628003282983) (lf 1026943867054456837) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028807) (lf 9371981916323250487348) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 1022435872064864268) (lf 1958125) (lf 1958125)) (node (lf 3547567) (lf 108862389141536) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3383707) (lf 14765490236) (lf 1646725)) (node (lf 792729753094504590) (lf 138546787041308) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832836819) (lf 963872580879171642) (lf 14832836819) (lf 14832836819)) (node (lf 2007267) (lf 1022425978875985968) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 963869285229969460) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 1135043453861691420) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885001) (lf 9371909873022863589454) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933496) (lf 96766418878476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537319477261) (lf 963883579015348302) (lf 33537319477261) (lf 33537319477261)) (node (lf 12617973936) (lf 9298276001523035996206) (lf 12617973936) (lf 12617973936)) (node (lf 128108608413863) (lf 1144040757645852762) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326231) (lf 103364025614356) (lf 3326231) (lf 3326231))) (node (node (lf 3825541159) (lf 1080989263820882020) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 1144016568389681206) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 1022408384810631188) (lf 7584194661) (lf 7584194661)) (node (lf 3178833) (lf 8560181053094384680996) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 990888686185218086) (lf 155653)) (node (lf 3825606697) (lf 1144039658604183652) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 963883575726948406) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 124804502519828) (lf 8389501005) (lf 8389501005))) (node (node (lf 1646745) (lf 3539327) (lf 655422) (lf 1646745)) (node (lf 1071952929991475342) (lf 102260621656092) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832836757) (lf 9298122885732774887482) (lf 14832836757) (lf 14832836757)) (node (lf 2023635) (lf 1022420481854636088) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1035926879268028468) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 7600869301964008489006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107586587) (lf 1135020364117262414) (lf 6107586587) (lf 6107586587)) (node (lf 1024123) (lf 120955674804236) (lf 1024123) (lf 1024123))) (node (node (lf 10805797007) (lf 1035941170838618117) (lf 10805797007) (lf 10805797007)) (node (lf 1597507) (lf 1008905279020384308) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 1144050653250650202) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375389) (lf 9932767252) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3391845) (lf 11140726822) (lf 1204363)) (node (lf 3959775267) (lf 1144046255204073479) (lf 3959775267) (lf 3959775267)) (node (lf 1062962225558880396) (lf 123151745499190) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 1022418280818081818) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 123151744991237) (lf 127556637229126) (lf 1155085)) (node (lf 16174686353) (lf 1144026463994478620) (lf 16174686353) (lf 16174686353)) (node (lf 5973401671) (lf 9371972912422530613306) (lf 5973401671) (lf 5973401671)) (node (lf 16980582645) (lf 15234367550) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 123151745204231) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 7896044228741662457902) (lf 16711622825) (lf 16711622825)) (node (lf 8523571279) (lf 9371981930616901648462) (lf 8523571279) (lf 8523571279)) (node (lf 1139548160517701820) (lf 8560027918612425900046) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10625756950164750401552) (lf 1035945568885194757) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15369609413) (lf 8412643138097551884340) (lf 15369609413) (lf 15369609413)) (node (lf 132506789404873) (lf 9372081019704308629600) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309863) (lf 82468741300246) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3285391) (lf 118759067680816) (lf 122887)) (node (lf 11879620749) (lf 1026916379263352860) (lf 11879620749) (lf 11879620749)) (node (lf 130855776895118) (lf 1144039658134208566) (lf 130855776895118) (lf 130855776895118)) (node (lf 9372026984762097385646) (lf 1044959918857977888) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13892706443) (lf 139646903238684) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 1135024762163740700) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 8265105227498765598796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 1859664) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877015) (lf 102263507599418) (lf 14563877015) (lf 14563877015)) (node (lf 9224218816401005428890) (lf 8855364992568851546158) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 8855446079352376918102) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 9529966606) (lf 3383707) (lf 3383707))) (node (node (lf 55528894308389) (lf 126452763508826) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 8855446060660679245876) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 9372063014101892137072) (lf 909421) (lf 909421)) (node (lf 3309881) (lf 120956614328346) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598041) (lf 3473785) (lf 120958896029756) (lf 598041)) (node (lf 34637904994343) (lf 1144013269854748700) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728595) (lf 9150503897146556252218) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 1022418281623388198) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 1116988373152940037) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 1080989262411497500) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384969) (lf 9150621000632472748108) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466164280) (lf 6051198665889813790732) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 1008918475643289676) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 8486511175887282241582) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229092) (lf 1035951066443415642) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178773) (lf 990882087907393556) (lf 3178773) (lf 3178773))) (node (node (lf 96218610196643) (lf 1035951068658057312) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047094345) (lf 9372080995515052818484) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 1022413881966198798) (lf 1958115) (lf 1958115)) (node (lf 3293509) (lf 91270471270436) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 828753596270444582) (lf 155659)) (node (lf 11879653543) (lf 1117019159478976517) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921925) (lf 1080977167783411766) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974509) (lf 15234924564) (lf 1974509) (lf 1974509))) (node (node (lf 1006739467) (lf 138547525812229) (lf 15570108478) (lf 1006739467)) (node (lf 1369121227842846736) (lf 1080966172666970140) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14832672917) (lf 1080966172667232314) (lf 14832672917) (lf 14832672917)) (node (lf 2056371) (lf 1044959920468590648) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 1116991671687872519) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 9371756733043346669614) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 8855446074954330406990) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 14765096972) (lf 2072827) (lf 2072827))) (node (node (lf 10738679958) (lf 1117005965339246597) (lf 10738679958) (lf 10738679958)) (node (lf 13624729795) (lf 7527109350565335220276) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 9150612004428334268512) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211553) (lf 6936723451720333836310) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3539301) (lf 8560118009296671146032) (lf 1597587)) (node (lf 1532075) (lf 1144050653720461432) (lf 1532075) (lf 1532075)) (node (lf 1695823) (lf 138546787336246) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 1022435873004388378) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797105876965343236) (lf 126450682527749) (lf 15570108496) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 1026933971449659420) (lf 3691421747) (lf 3691421747)) (node (lf 5839151175) (lf 9371981919621785370682) (lf 5839151175) (lf 5839151175)) (node (lf 16980549861) (lf 15235317828) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797335) (lf 131950321729590) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399019) (lf 8855274920576303972398) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288977) (lf 9298276019115222040654) (lf 6510288977) (lf 6510288977)) (node (lf 140204511772910) (lf 8560036925811680657422) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 15100813457) (lf 1117010364258517078) (lf 15100813457) (lf 15100813457)) (node (lf 56630687899719) (lf 9371873829932193398836) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803301) (lf 9298240002412830916708) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178801) (lf 10066984982) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1171591) (lf 3457393) (lf 846777890384609336) (lf 1171591)) (node (lf 15906349221) (lf 1135002771930857500) (lf 15906349221) (lf 15906349221)) (node (lf 62127843434573) (lf 1135039055815114806) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 1022408385884373028) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973581) (lf 95666437537838) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 126450683035676) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 9298122895628379537484) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 15235481688) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 1035930177937129530) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 963865983809404974) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 8486529212276024311894) (lf 1876195) (lf 1876195)) (node (lf 3260681) (lf 990900779202691086) (lf 3260681) (lf 3260681))) (node (node (lf 12148056227) (lf 136347495645191) (lf 12148056227) (lf 12148056227)) (node (lf 8486466154191170060422) (lf 8486529193584326639668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 1022405085738827788) (lf 909411) (lf 909411)) (node (lf 3473723) (lf 127553684439066) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187975) (lf 3391869) (lf 990900782289698876) (lf 1187975)) (node (lf 34637770711055) (lf 117653515976732) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586627) (lf 927843783860142138) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 91266109538342) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 1135002771930857479) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1080990361923141660) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930391) (lf 963883575995449422) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456441) (lf 84671790792716) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888236557) (lf 1035940073407561804) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672815) (lf 9371954891426951331886) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 1144037459110920282) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 990888684977258516) (lf 3293461) (lf 3293461))) (node (node (lf 8486285992611741450374) (lf 1135030259721961477) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 102260621656118) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 1044959917650018318) (lf 1859787) (lf 1859787)) (node (lf 3227975) (lf 96768029491236) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 846767993571999782) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1135033558861054054) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 117653784674358) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484301) (lf 1022418280549646358) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403029131) (lf 3624108037) (lf 13153992772) (lf 10403029131)) (node (lf 11879702697) (lf 927853678659469340) (lf 11879702697) (lf 11879702697)) (node (lf 990910679371776148) (lf 8412724206189379584058) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9224480056518695862450) (lf 1022425979681292348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925139) (lf 102258474139653) (lf 12147925139) (lf 12147925139)) (node (lf 11511025036863824265240) (lf 95663551856686) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510305367) (lf 8486529207877977800782) (lf 6510305367) (lf 6510305367)) (node (lf 1711436586065756268) (lf 81373390077966) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1318945) (lf 1144027563976278094) (lf 1318945) (lf 1318945)) (node (lf 11953832472922519257092) (lf 8855274923874838855732) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642341) (lf 9150621011627589025888) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 91269531746326) (lf 3178789) (lf 3178789)))) (node (node (node (lf 106501) (lf 3457383) (lf 120958090723376) (lf 106501)) (node (lf 11745452171) (lf 810743593928343580) (lf 11745452171) (lf 11745452171)) (node (lf 5436465167) (lf 1080987063388209206) (lf 5436465167) (lf 5436465167)) (node (lf 16175194319) (lf 16845586458) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 136347495137285) (lf 1171471) (lf 1171471)) (node (lf 3959840803) (lf 1135020364117164060) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415303) (lf 9372062984415078187066) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 124809335324742) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410069) (lf 138546787041285) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 7600977388355065577518) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401054597152) (lf 1026938369496268886) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204511772910) (lf 8560081961807954444302) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 2617548835) (lf 1144031961552699397) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 9150548929844295155764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803273) (lf 9372081021903331885156) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 87971265249306) (lf 3424565) (lf 3424565)))) (node (node (node (lf 139271) (lf 3424627) (lf 12348538936) (lf 139271)) (node (lf 1062946280492531852) (lf 927840484519739420) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62128917192781) (lf 1144052852273938486) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990184) (lf 1022425978070679588) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2214731789) (lf 963865986695086126) (lf 2214731789) (lf 2214731789)) (node (lf 93091568007182266614972436) (lf 139646433181724) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769369) (lf 1135019264605634636) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783975) (lf 1859804) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1116994970222804999) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 9298122879135705120814) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 9371981935014948159574) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 118756785979406) (lf 3244301) (lf 3244301))) (node (node (lf 15369412773) (lf 139646433181701) (lf 15369412773) (lf 15369412773)) (node (lf 4899528773) (lf 8855473082258443518004) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 1022420478901846028) (lf 811051) (lf 811051)) (node (lf 3309885) (lf 96767761055776) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1187973) (lf 3506557) (lf 12617121852) (lf 1187973)) (node (lf 97318524510375) (lf 126450682740764) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728659) (lf 9150512904345811009594) (lf 1728659) (lf 1728659)) (node (lf 111830139851395718072385586) (lf 15235072038) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 837768495663366196) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1117024657037197340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 8855401038958056620110) (lf 15101272265) (lf 15101272265)) (node (lf 136905641107641) (lf 91268860657676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025421) (lf 1135019264605519877) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685025441) (lf 9150666020136072118318) (lf 12685025441) (lf 12685025441)) (node (lf 108203214782563297027211302) (lf 1144039658134208602) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227927) (lf 101165002326036) (lf 3227927) (lf 3227927))) (node (node (lf 1384489) (lf 1144037459110920199) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1080966172666970166) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 1022405086275698708) (lf 1663147) (lf 1663147)) (node (lf 3457357) (lf 103365099356196) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 120957419634726) (lf 1597573)) (node (lf 15637881001) (lf 1117024658043895920) (lf 15637881001) (lf 15637881001)) (node (lf 121509793800333) (lf 1080981565829988406) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 124809334931478) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 102263641554972) (lf 120959567265862) (lf 13624270987)) (node (lf 1450153) (lf 1026932871938015260) (lf 1450153) (lf 1450153)) (node (lf 1098999269854576788) (lf 9298167921729048674362) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8121131061) (lf 120958896332860) (lf 8121131061) (lf 8121131061))) (node (node (lf 10256632912558071889926) (lf 117656670355510) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416622745) (lf 1116988373153005614) (lf 12416622745) (lf 12416622745)) (node (lf 8523620439) (lf 9371972923417646891086) (lf 8523620439) (lf 8523620439)) (node (lf 14020088513050675347516) (lf 6493974567954688507918) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10625756950164750401552) (lf 1008923973201428566) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758931139) (lf 8265060178308352278580) (lf 13758931139) (lf 13758931139)) (node (lf 108807751456828358694338600) (lf 9298240000213807661152) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309861) (lf 990893083158052886) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3391851) (lf 108863462883376) (lf 1155205)) (node (lf 12684976293) (lf 927837185984806940) (lf 12684976293) (lf 12684976293)) (node (lf 131405532684431) (lf 1035953265466703926) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 1022425977802244128) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961593105863866925062) (lf 138546786828293) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12148170899) (lf 1026938369496236060) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 8412643151291691417676) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 124809065988176) (lf 8121147495) (lf 8121147495))) (node (node (lf 5973155865) (lf 139647037456438) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 927837186790375470) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709823844512) (lf 1135024762163773526) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293443) (lf 8560136005003482988558) (lf 3293443) (lf 3293443))) (node (node (lf 11476983971) (lf 123154228576346) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 1135006070466101300) (lf 118211393167559) (lf 118211393167559)) (node (lf 8855486620552901755048) (lf 9298276032309361573990) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473719) (lf 990893083426488346) (lf 3473719) (lf 3473719)))) (node (node (node (lf 204817) (lf 3375481) (lf 118759604551736) (lf 204817)) (node (lf 1433647) (lf 1026919677798285340) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 8265060181606887161914) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124957360) (lf 1022435873675477028) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5436088337) (lf 1026916381478387758) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 1117015860944044060) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900403601495359512) (lf 9298167931624653324364) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2039929) (lf 5903597691702104670220) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 1144016568389681159) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091067) (lf 1116988373153300526) (lf 16980091067) (lf 16980091067)) (node (lf 107598382910851810972958756) (lf 9298276023513268551766) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244303) (lf 84672327663636) (lf 3244303) (lf 3244303))) (node (node (lf 56628540153895) (lf 1026943869269082208) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416069) (lf 9150666023434607001652) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 1044959917515800588) (lf 1941731) (lf 1941731)) (node (lf 3178821) (lf 10738073632) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253521) (lf 3408255) (lf 127555966140476) (lf 1253521)) (node (lf 1071953480082866342) (lf 139646432886812) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14564352197) (lf 8265105217603160948794) (lf 14564352197) (lf 14564352197)) (node (lf 2007251) (lf 124806381568048) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 98964972716084) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 1144050653250650140) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711884953) (lf 1008919572671840334) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521802424) (lf 990893082486964236) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 33537050976269) (lf 113258623877198) (lf 33537050976269) (lf 33537050976269)) (node (lf 12617973920) (lf 9372062977818008420398) (lf 12617973920) (lf 12617973920)) (node (lf 131407143297191) (lf 1117024657037197402) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162395) (lf 120956211675156) (lf 3162395) (lf 3162395))) (node (node (lf 7046766631) (lf 1117018059967332357) (lf 7046766631) (lf 7046766631)) (node (lf 6107521091) (lf 963882476215304246) (lf 6107521091) (lf 6107521091)) (node (lf 8389533805) (lf 1022418280415428628) (lf 8389533805) (lf 8389533805)) (node (lf 3211601) (lf 11006509092) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 8560081975002093977638) (lf 548869)) (node (lf 7046832169) (lf 1144039658738401380) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 113255738097718) (lf 13893198019) (lf 13893198019)) (node (lf 16175177957) (lf 1022435872601735188) (lf 16175177957) (lf 16175177957))) (node (node (lf 1646761) (lf 8925708295) (lf 120960775290942) (lf 1646761)) (node (lf 1450033) (lf 1008908577555300380) (lf 1450033) (lf 1450033)) (node (lf 16443449541) (lf 9371909862027747311674) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 1022425979412856888) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 1080962875541815348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 8264952088618760306734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 1144027563506221134) (lf 50033349713947) (lf 50033349713947)) (node (lf 1040507) (lf 9395748876) (lf 1040507) (lf 1040507))) (node (node (lf 10805764239) (lf 1035941172919189582) (lf 10805764239) (lf 10805764239)) (node (lf 4765294659) (lf 1080962874132054068) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1144052852273938522) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473693) (lf 14765162516) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3424613) (lf 14765309990) (lf 1335435)) (node (lf 3959775243) (lf 1135043453861691397) (lf 3959775243) (lf 3959775243)) (node (lf 1062970472097464460) (lf 125351037190198) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927759) (lf 1022420479841370138) (lf 7449927759) (lf 7449927759))) (node (node (lf 42333143965709) (lf 123151744991239) (lf 1044953867785797712) (lf 42333143965709)) (node (lf 16174686377) (lf 963883575726948380) (lf 16174686377) (lf 16174686377)) (node (lf 5973401623) (lf 8855473085556978401338) (lf 5973401623) (lf 5973401623)) (node (lf 16712114405) (lf 15235514430) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 125353251864630) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 837765194242801710) (lf 16711622809) (lf 16711622809)) (node (lf 8523538511) (lf 9150666037728258162766) (lf 8523538511) (lf 8523538511)) (node (lf 9335178535360133824700) (lf 90169483231246) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319065) (lf 1035945571099918422) (lf 1319065) (lf 1319065)) (node (lf 8412634141899923931268) (lf 8855364995867386429492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404841) (lf 9298194966416557129828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440943) (lf 120956345892886) (lf 3440943) (lf 3440943)))) (node (node (node (lf 188423) (lf 3375473) (lf 14765391920) (lf 188423)) (node (lf 12685025421) (lf 1035923578652311580) (lf 12685025421) (lf 12685025421)) (node (lf 130855776862350) (lf 1135033558256894006) (lf 130855776862350) (lf 130855776862350)) (node (lf 1974385) (lf 10738229280) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 139646432673799) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286629) (lf 1144031961552699420) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270018969750) (lf 8486466156383682871372) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800631) (lf 2056272) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780629) (lf 1008908577555300357) (lf 10805780629) (lf 10805780629)) (node (lf 1126002723126591642) (lf 9150512897748741242926) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843875) (lf 9150593984532266614870) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 7305793436785970806798) (lf 3178761) (lf 3178761))) (node (node (lf 10773132748219717271556) (lf 131950321729626) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023109831) (lf 9150593965840568942644) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 9372081028500401651824) (lf 893027) (lf 893027)) (node (lf 3359035) (lf 10335272986) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598057) (lf 3187075) (lf 12616974396) (lf 598057)) (node (lf 26941189316623) (lf 102258474139676) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 9298077849736501100602) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 1022420480646676518) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 1116988374025961518) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 1117018059967332380) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885015) (lf 9150666036628746534988) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466033208) (lf 81373255860236) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627467) (lf 1026932871938015237) (lf 12550627467) (lf 12550627467)) (node (lf 34638576148527) (lf 8855446057362144362542) (lf 34638576148527) (lf 34638576148527)) (node (lf 8707908163813707907236) (lf 1080987063388209242) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195157) (lf 90169885884436) (lf 3195157) (lf 3195157))) (node (node (lf 127005338443943) (lf 1080987064797626464) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 918836583665713206) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 78071970005006) (lf 2056431) (lf 2056431)) (node (lf 3342661) (lf 6789194542823244169252) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 990893084231794726) (lf 286731)) (node (lf 12416524455) (lf 1117019160351539302) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 1117005965339246646) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 16845537300) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812045835) (lf 95666437472284) (lf 891820483728162884) (lf 1812045835)) (node (lf 11216124826914795094032) (lf 1116994970222805020) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443482261) (lf 1116994970223067194) (lf 16443482261) (lf 16443482261)) (node (lf 1859795) (lf 15235219512) (lf 1859795) (lf 1859795))) (node (node (lf 10182728842672787832836) (lf 1135006070465789957) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 918829986595913774) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218701) (lf 9150593980134220103758) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089211) (lf 127552744914956) (lf 2089211) (lf 2089211))) (node (node (lf 10738679950) (lf 1117005966212005966) (lf 10738679950) (lf 10738679950)) (node (lf 14161600707) (lf 837768492777685044) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 9298185957018279116896) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244321) (lf 7305658333195195957270) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3359079) (lf 101166881374256) (lf 1597603)) (node (lf 1400971) (lf 1144050653250650119) (lf 1400971) (lf 1400971)) (node (lf 5436465227) (lf 139646433181750) (lf 5436465227) (lf 5436465227)) (node (lf 7449731119) (lf 124809334964250) (lf 7449731119) (lf 7449731119))) (node (node (lf 13758472331) (lf 126452897726492) (lf 14765719640) (lf 13758472331)) (node (lf 3959857203) (lf 1035941170838618140) (lf 3959857203) (lf 3959857203)) (node (lf 5839052823) (lf 9150666026733141884986) (lf 5839052823) (lf 5839052823)) (node (lf 2072821) (lf 16845930564) (lf 2072821) (lf 2072821))) (node (node (lf 3825410071) (lf 136347495350277) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 9150422825756193669166) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288929) (lf 9372062995410194464846) (lf 6510288929) (lf 6510288929)) (node (lf 140204511772910) (lf 91268994875406) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1843361) (lf 1117010364392734806) (lf 1843361) (lf 1843361)) (node (lf 56630687948871) (lf 963869282344288308) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388489) (lf 9372026978707803340900) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211569) (lf 118757322850326) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3482023) (lf 103366441533496) (lf 1237127)) (node (lf 15906349197) (lf 1144009971319816220) (lf 15906349197) (lf 15906349197)) (node (lf 62128917192783) (lf 1144046255204073526) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 1022418281489170468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 837765197128482862) (lf 2214731791) (lf 2214731791)) (node (lf 64325524299797) (lf 131948912263196) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882121) (lf 9371909871923351961676) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114800375) (lf 16846094424) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563942553) (lf 1080966174076698682) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860061) (lf 8265105211006091182126) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892579) (lf 9150611998930776129622) (lf 1892579) (lf 1892579)) (node (lf 3293449) (lf 108861181181966) (lf 3293449) (lf 3293449))) (node (node (lf 15369281699) (lf 138546787336197) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489772093574) (lf 8855464075059188760628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 1022407284762116108) (lf 909387) (lf 909387)) (node (lf 3506491) (lf 91270202834976) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253511) (lf 3416479) (lf 108864268189756) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 6040240156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586579) (lf 8265069188806141919290) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 124805710479398) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 1144009971790233646) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1117019159478976540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509721) (lf 8265105228598277226574) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775325369) (lf 6493974566855176880140) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537319477275) (lf 1080976069681348684) (lf 33537319477275) (lf 33537319477275)) (node (lf 1432213954964668462) (lf 9371972905825460846638) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 57731273252903) (lf 1035953265466703962) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326229) (lf 96766955749396) (lf 3326229) (lf 3326229))) (node (node (lf 1035920284480454790) (lf 1135030260326170720) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 1008908577555300406) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 15234875406) (lf 1859755) (lf 1859755)) (node (lf 3260743) (lf 828752496758816804) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 8560136018197622521894) (lf 1138821)) (node (lf 15637749925) (lf 1144040757645852677) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 1008923970718318646) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2072813) (lf 1022425977131155478) (lf 2072813) (lf 2072813))) (node (node (lf 11476770955) (lf 3624108039) (lf 8560262135479863541828) (lf 11476770955)) (node (lf 132503030849705) (lf 963882476215304220) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269854691476) (lf 8486511182484352008250) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007157) (lf 103360737443900) (lf 2007157) (lf 2007157))) (node (node (lf 12147957909) (lf 102263507337270) (lf 12147957909) (lf 12147957909)) (node (lf 11511308765289750265880) (lf 1008901980485500974) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510305359) (lf 8855464089352839921742) (lf 6510305359) (lf 6510305359)) (node (lf 14020088513050675347516) (lf 82472901722126) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 53328528777241) (lf 1144027563506122759) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 9150422829054728552500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227497) (lf 9298194964217533874272) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195173) (lf 96767089967126) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3539303) (lf 11811668016) (lf 172037)) (node (lf 12550758563) (lf 95661135872028) (lf 12550758563) (lf 12550758563)) (node (lf 5302181903) (lf 1117015860944044086) (lf 5302181903) (lf 5302181903)) (node (lf 16175194287) (lf 1022407286104293408) (lf 16175194287) (lf 16175194287))) (node (node (lf 9961448974183116652550) (lf 136348368306204) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959840787) (lf 1144027563506122780) (lf 3959840787) (lf 3959840787)) (node (lf 119311441649815) (lf 9372080998813587701818) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 1044959921408114758) (lf 2007221) (lf 2007221))) (node (node (lf 5972893717) (lf 138547391594550) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 8265060175009817395246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890961569) (lf 1035945568885227606) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 96766553096206) (lf 3162371) (lf 3162371))) (node (node (lf 2886000675) (lf 1144031962022789206) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 9371909858729212428340) (lf 113812943986883) (lf 113812943986883)) (node (lf 136905372803241) (lf 9150666050922397696102) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522869) (lf 91269800181786) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204807) (lf 3473779) (lf 107764488110136) (lf 204807)) (node (lf 1062952877965000844) (lf 963869282075574300) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62127843418129) (lf 7600977394952135344186) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587504) (lf 90166597910564) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473613) (lf 95666437832750) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 1026943867054456860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900407449987498056) (lf 1144026463994593356) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17114783959) (lf 2056412) (lf 17114783959) (lf 17114783959))) (node (node (lf 50029725442067) (lf 1135009369605242938) (lf 50029725442067) (lf 50029725442067)) (node (lf 1548475) (lf 9371909855430677545006) (lf 1548475) (lf 1548475)) (node (lf 57731139018789) (lf 9150666042126304673878) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 14765113358) (lf 3260685) (lf 3260685))) (node (node (lf 8412526037914533249156) (lf 139646903238746) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 9150620987438333214772) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 1022425976460066828) (lf 614443) (lf 614443)) (node (lf 3211583) (lf 103364830920736) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1253509) (lf 3539325) (lf 990910677894496316) (lf 1253509)) (node (lf 97318524477583) (lf 131948911968284) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 9298086856935755857978) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 16845684774) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 918833288956182580) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 1135039055815114780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711950553) (lf 9150548944137946316878) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 792710505600253964) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888187405) (lf 1135019265209892940) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416589985) (lf 9298239972726016966702) (lf 12416589985) (lf 12416589985)) (node (lf 131407277777095) (lf 1080990361923141722) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277079) (lf 846758099175309332) (lf 3277079) (lf 3277079))) (node (node (lf 2751782949) (lf 1035953265466703877) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 1116994970222805046) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 738671709393289236) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490125) (lf 90165322694692) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 11140579366) (lf 1138823)) (node (lf 8560118009301034123428) (lf 1135039055815114757) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629901) (lf 1117010363385823286) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 1044959918186889238) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 112159246352412) (lf 13288210502) (lf 11476885643)) (node (lf 16174686377) (lf 1080976068271767580) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 9371954898024021098554) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 1044959920737026108) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256777027746147745798) (lf 8926216246) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622837) (lf 1135002771930923054) (lf 16711622837) (lf 16711622837)) (node (lf 8523620431) (lf 8855473096552094679118) (lf 8523620431) (lf 8523620431)) (node (lf 1139548161054703836) (lf 720654011073822734) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1297089471455658008) (lf 1008923973335646294) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 15369543875) (lf 7896134304032744914996) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404901) (lf 9372026976508780085344) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162407) (lf 101165136543766) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3441003) (lf 120958090870832) (lf 1220741)) (node (lf 11476967565) (lf 963865983540641820) (lf 11476967565) (lf 11476967565)) (node (lf 130855776895174) (lf 1080989262411497526) (lf 130855776895174) (lf 130855776895174)) (node (lf 17114718415) (lf 124805307826208) (lf 17114718415) (lf 17114718415))) (node (node (lf 11745239183) (lf 138547391594524) (lf 11745239183) (lf 11745239183)) (node (lf 12550824099) (lf 1035945568885194780) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068102) (lf 9150512914241415659596) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147479) (lf 15235514448) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893333) (lf 918836587491065914) (lf 10268893333) (lf 10268893333)) (node (lf 1126003273486450858) (lf 8265069182209072152622) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101296800) (lf 1144031961552732246) (lf 15101296800) (lf 15101296800)) (node (lf 3416479) (lf 103363622961166) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 125353251864666) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 1144013269855060020) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150634525732254580904) (lf 9372063008604333998182) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522871) (lf 101165404979226) (lf 3522871) (lf 3522871)))) (node (node (node (lf 335889) (lf 3408249) (lf 14765457464) (lf 335889)) (node (lf 26941189349415) (lf 1080962874132037660) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901283135817486237712) (lf 8412634134196832010298) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506990739632) (lf 1044959919126413348) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 5436219409) (lf 1035923578652311557) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 1135030259721961500) (lf 103915996995733) (lf 103915996995733)) (node (lf 103972048137830297584074776) (lf 9371954907919625748556) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66528306077785) (lf 6493893502061884063756) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50031738707979) (lf 927853682350473292) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548469) (lf 1135002771931217966) (lf 1548469) (lf 1548469)) (node (lf 107598678076771388835266596) (lf 9372062999808240975958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260687) (lf 87970862596116) (lf 3260687) (lf 3260687))) (node (node (lf 56628540203047) (lf 1026943869403299936) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 9298239976024551850036) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 15234859020) (lf 2056429) (lf 2056429)) (node (lf 3195205) (lf 118757993938976) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384593) (lf 3441023) (lf 13288128574) (lf 1384593)) (node (lf 8781442908838841073806) (lf 918836583665713180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352149) (lf 8486466146488078221370) (lf 14564352149) (lf 14564352149)) (node (lf 2007219) (lf 1044959919931719728) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 1026919680013271092) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1144052852273938460) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 1026933971449757774) (lf 136904298930377) (lf 136904298930377)) (node (lf 9187586568371679461560) (lf 101164465455116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478020865789331144716) (lf 1008919575154917454) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12617908384) (lf 9372080992216517935150) (lf 12617908384) (lf 12617908384)) (node (lf 135805189808295) (lf 1135039055815114842) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195163) (lf 9932619796) (lf 3195163) (lf 3195163))) (node (node (lf 3288670245) (lf 1117018060839911524) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 1008918473160097846) (lf 6107521035) (lf 6107521035)) (node (lf 7584194637) (lf 1022420479438716948) (lf 7584194637) (lf 7584194637)) (node (lf 3244369) (lf 14765293604) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155655) (lf 3227993) (lf 96768163708966) (lf 155655)) (node (lf 7046897705) (lf 1080990361923141637) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 1008919572671742006) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 124809334915092) (lf 16980517101) (lf 16980517101))) (node (node (lf 7379454317793767374980) (lf 8926216199) (lf 14496235582) (lf 7379454317793767374980)) (node (lf 62125695688745) (lf 1026922976333217820) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564237461) (lf 1008908577555562554) (lf 14564237461) (lf 14564237461)) (node (lf 2056419) (lf 124806918438968) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 1116991671687872517) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 8855247898978539700270) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12765696388194831515674) (lf 8412724217184495861838) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007707) (lf 990899679556829196) (lf 1007707) (lf 1007707))) (node (node (lf 10403111055) (lf 1080977169192976462) (lf 10403111055) (lf 10403111055)) (node (lf 5570601027) (lf 1135006070465806388) (lf 5570601027) (lf 5570601027)) (node (lf 1908841) (lf 8486529217773582450784) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 127553281785876) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3457381) (lf 127554489745446) (lf 1597579)) (node (lf 1433771) (lf 1135043454465704056) (lf 1433771) (lf 1433771)) (node (lf 8707854107422429315212) (lf 131948912263222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 1022425977399590938) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 123154362794012) (lf 14496235600) (lf 9887580933094851559428)) (node (lf 16174686353) (lf 113255738097692) (lf 16174686353) (lf 16174686353)) (node (lf 65426915254343) (lf 9150620990736868098106) (lf 65426915254343) (lf 65426915254343)) (node (lf 2040053) (lf 1859646) (lf 2040053) (lf 2040053))) (node (node (lf 963853893275631750) (lf 126450682740741) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1116994424494424216) (lf 8264979110216524578862) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1576329145255379022) (lf 9298239990318203011150) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 2089087) (lf 747675608838094862) (lf 2089087) (lf 2089087))) (node (node (lf 15100813465) (lf 1080981567239487574) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 9150512901047276126260) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 9371981942711529554020) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 10066837526) (lf 3457327) (lf 3457327)))) (node (node (node (lf 319495) (lf 3408241) (lf 127555160834096) (lf 319495)) (node (lf 15906250893) (lf 1080959575597105180) (lf 15906250893) (lf 15906250893)) (node (lf 1071970524325265550) (lf 1144040757645852726) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129454063665) (lf 15235022880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842263877932630150) (lf 139647037456412) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 123151745499164) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108003719927611542) (lf 8855401037858544992332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798679) (lf 124809335472216) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 1026922978548154426) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 9298086850338686091310) (lf 1548349) (lf 1548349)) (node (lf 811075) (lf 9298167937122211463254) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 882783597659455502) (lf 3211529) (lf 3211529))) (node (node (lf 10773348921001831055364) (lf 136347495645189) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7896134315035445444742) (lf 9298167918430513791028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 9372081032898448162936) (lf 893003) (lf 893003)) (node (lf 3391803) (lf 10335420442) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869320014184452) (lf 3219847) (lf 882808886426894396) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 112155286749212) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151171) (lf 9371864826031473524794) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 124805710331942) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1135002771930857477) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025317) (lf 1135032458745249820) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384921) (lf 9298276018015710412876) (lf 14564384921) (lf 14564384921)) (node (lf 113643491687329514818043960) (lf 6493947545257412608012) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 102264984453258) (lf 1026932874152804428) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705591) (lf 9150593962542034059310) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003056068993060733092) (lf 1117015860944044122) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227925) (lf 91269397528596) (lf 3227925) (lf 3227925))) (node (node (lf 127005338427555) (lf 1117015861816655968) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 927843783054671926) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 124804099866638) (lf 1958091) (lf 1958091)) (node (lf 3162439) (lf 792723699739787300) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 8560118003799113007142) (lf 548875)) (node (lf 15637749927) (lf 1117019159478976519) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1135020364117164086) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 1022405086409916438) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812062219) (lf 95666571690012) (lf 972885277557784644) (lf 1812062219)) (node (lf 1450159) (lf 1135009369000722460) (lf 1450159) (lf 1450159)) (node (lf 16443285653) (lf 1135009369000984634) (lf 16443285653) (lf 16443285653)) (node (lf 1859763) (lf 16845832248) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 1135006071070359604) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136297) (lf 927837185984872494) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353229) (lf 9298167932724164952142) (lf 16980353229) (lf 16980353229)) (node (lf 2056379) (lf 990873291411587086) (lf 2056379) (lf 2056379))) (node (node (lf 10738647182) (lf 1117005965339246599) (lf 10738647182) (lf 10738647182)) (node (lf 8338874188302428700867) (lf 8264979113515059462196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 9371972933313251541088) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277089) (lf 747680006884605974) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 103365904662576) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1144052852273938437) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 1026943867054456886) (lf 5436465223) (lf 5436465223)) (node (lf 16175194343) (lf 1044959918455324698) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758505101) (lf 131950321729564) (lf 127557845188696) (lf 13758505101)) (node (lf 3959873587) (lf 1080977167783411740) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 9298239979323086733370) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 124807857963078) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893719) (lf 136348368306230) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 9297996778346138517550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510223393) (lf 9372081009808703979598) (lf 6510223393) (lf 6510223393)) (node (lf 17114808566) (lf 792711605111881742) (lf 17114808566) (lf 17114808566))) (node (node (lf 15100813465) (lf 1135024762163740677) (lf 15100813465) (lf 15100813465)) (node (lf 98530627489893313900199942) (lf 8265105214304626065460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388457) (lf 9298276031209849946212) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244337) (lf 14765178902) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3359091) (lf 101160438972472) (lf 1368199)) (node (lf 846773498378748044) (lf 98959670804508) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62127843434513) (lf 1135043453861691446) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488242360368) (lf 1022420480512458788) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288473615) (lf 918829990421299246) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 136347495645212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426882073) (lf 1008918473160212556) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 127558584336488) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139161) (lf 1116994970222804997) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810909) (lf 8855401021365870575662) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859779) (lf 9371972927815693402198) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 120955809169422) (lf 3326217) (lf 3326217))) (node (node (lf 12148088997) (lf 138547391594586) (lf 12148088997) (lf 12148088997)) (node (lf 8486466157489704943750) (lf 9150611980239078457396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 1022408384273760268) (lf 909355) (lf 909355)) (node (lf 3522875) (lf 792721500716531744) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3441021) (lf 972880879511273532) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 123151745204252) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761491) (lf 8486430117691059191866) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 1022435873809694758) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 1144009971924451374) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 1135033558256893980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043081) (lf 8412679181188222074958) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641238745) (lf 720652911562194956) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15944730714125) (lf 1117004865827602437) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685090993) (lf 9298194936729743179822) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563847118798918) (lf 1080989262411497562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 828743700665794580) (lf 3162391) (lf 3162391))) (node (node (lf 1035923583082487942) (lf 1144037459110920197) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012101) (lf 1026922976333217846) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 16845488142) (lf 2056395) (lf 2056395)) (node (lf 3342663) (lf 8560118002699601379364) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 103365233573926) (lf 1204357)) (node (lf 12416589993) (lf 1144040758250029158) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531337228) (lf 1026938369496236086) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941709) (lf 124804636737558) (lf 1941709) (lf 1941709))) (node (node (lf 13624254603) (lf 9060139036) (lf 14765555780) (lf 13624254603)) (node (lf 11879702673) (lf 112156226453532) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070428668052) (lf 8855446063959214129210) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389599349) (lf 124807186874428) (lf 8389599349) (lf 8389599349))) (node (node (lf 810731505810817156) (lf 102258474139655) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 1026916379263418414) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523620443) (lf 9150611994532729618510) (lf 8523620443) (lf 8523620443)) (node (lf 1711436586065756220) (lf 990876589946519566) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 53328528777233) (lf 1144027564110495822) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953940559313576148996) (lf 9371783757939645825076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 9371981940512506298464) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 6936804516513626652694) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3260777) (lf 107763951239216) (lf 303109)) (node (lf 12550758539) (lf 837765192095219740) (lf 12550758539) (lf 12550758539)) (node (lf 100949364581849158054887438) (lf 1135030259721961526) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 1022408385615937568) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961593089371192508422) (lf 136347495137287) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550840499) (lf 117653784674332) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 7896134317226884448332) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 15235334214) (lf 2023543) (lf 2023543))) (node (node (lf 3825475609) (lf 138546787041287) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 9371864819434403758126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101296856) (lf 1080981565830021206) (lf 15101296856) (lf 15101296856)) (node (lf 3195139) (lf 8560117990604973473806) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 1144031961552699399) (lf 11208532131) (lf 11208532131)) (node (lf 118210990497987) (lf 1008905279020679220) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150666052579048063176) (lf 9298240003512342544486) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408183) (lf 990888685379911706) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335879) (lf 3539315) (lf 12348686392) (lf 335879)) (node (lf 1062952877562298508) (lf 98962086723612) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62128917192777) (lf 7896125300132025040954) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919587504) (lf 124805576261668) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435957261) (lf 1008901982968873006) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447603) (lf 1035951066443415580) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691792317210438467608) (lf 8412724216084984234060) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781975) (lf 15571116136) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029725442059) (lf 1144016568389681157) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091067) (lf 1008901980485795886) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280644) (lf 9298239994716249522262) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 127552879132686) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 139646433181703) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 9298194940028278063156) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 124803965648908) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3350935) (lf 10737926176) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384581) (lf 3359103) (lf 118759872987196) (lf 1384581)) (node (lf 131403384938639) (lf 136347495350300) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 9371873833230728282170) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 1022418282294476848) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 927840488210939956) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1144046255204073500) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272217) (lf 9298122896727891165262) (lf 15101272217) (lf 15101272217)) (node (lf 1121531563521933528) (lf 990888684440387596) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537319477269) (lf 1144026464464650316) (lf 33537319477269) (lf 33537319477269)) (node (lf 103366442483872) (lf 9372026949020989390894) (lf 103366442483872) (lf 103366442483872)) (node (lf 135805324288167) (lf 1135033558256894042) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293463) (lf 8560136008302017871892) (lf 3293463) (lf 3293463))) (node (node (lf 3288670247) (lf 1035953267547095140) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 1135009369000722486) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 1022407285298987028) (lf 1941613) (lf 1941613)) (node (lf 3457359) (lf 11006361636) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 108862791794726) (lf 1204359)) (node (lf 1400875) (lf 1135039056419192944) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 1135024762163740726) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211023) (lf 16845553686) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 113258757996572) (lf 118760544075846) (lf 13624369291)) (node (lf 1450129) (lf 1117004865827602460) (lf 1450129) (lf 1450129)) (node (lf 48934106587207) (lf 8486529196882861523002) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566517) (lf 15235252284) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546404981246148614) (lf 123151745204229) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614280873) (lf 1144009971319881774) (lf 136901614280873) (lf 136901614280873)) (node (lf 6107619407) (lf 9150621001731984375886) (lf 6107619407) (lf 6107619407)) (node (lf 1139548161054703804) (lf 87970459942926) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1297089471455658000) (lf 1026938371710943318) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 13758963909) (lf 927840485325258804) (lf 13758963909) (lf 13758963909)) (node (lf 136904835916005) (lf 9298276029010826690656) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227943) (lf 846759197478977558) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3457387) (lf 1044931877553176624) (lf 1351813)) (node (lf 12684976269) (lf 95663551791132) (lf 12684976269) (lf 12684976269)) (node (lf 113813011087502) (lf 1117018059967332406) (lf 113813011087502) (lf 113813011087502)) (node (lf 17114718383) (lf 1022435873407041568) (lf 17114718383) (lf 17114718383))) (node (node (lf 13892722831) (lf 138546786828295) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 1080981565829988380) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 9371873843126332932172) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147447) (lf 127558583386192) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780631) (lf 927843786745823290) (lf 10805780631) (lf 10805780631)) (node (lf 1126003273486450842) (lf 8412643134799017001006) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101264032) (lf 8412724221582542372950) (lf 15101264032) (lf 15101264032)) (node (lf 3514795) (lf 120955809021966) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 125353386082394) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 8412724202890844700724) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052579047833768) (lf 9372081023002843512934) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178809) (lf 846761396502233114) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598033) (lf 3424633) (lf 127555697705016) (lf 598033)) (node (lf 34637904994347) (lf 1116991671687872540) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553901350691461298454544) (lf 8486421110491804434490) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974965) (lf 15235055652) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 1035923580733145134) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 1144037459110920220) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900407449987383320) (lf 8486529206778466173004) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 66527500640313) (lf 7305550241306580729868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10404224881745549475850) (lf 963882479369502796) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 16980091061) (lf 1144009971320176686) (lf 16980091061) (lf 16980091061)) (node (lf 128108474179749) (lf 9372081014206750490710) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293455) (lf 7231862348601457147924) (lf 3293455) (lf 3293455))) (node (node (lf 88858040197222780681601030) (lf 1035951066443415557) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 9372026952319524274228) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 1022398488803180558) (lf 1941707) (lf 1941707)) (node (lf 3227973) (lf 14765260832) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646737) (lf 3473791) (lf 14764605502) (lf 1646737)) (node (lf 1071953480082866318) (lf 927843783054671900) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14832836805) (lf 8855401027962940342330) (lf 14832836805) (lf 14832836805)) (node (lf 2056439) (lf 15235153968) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 1026919677798285319) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 810743594062610478) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930329) (lf 1080977167783510094) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531562716496056) (lf 846753701128798220) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478020867438799912972) (lf 1026933971449659397) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12349472928) (lf 837768490630168628) (lf 12349472928) (lf 12349472928)) (node (lf 9076870068535266394310) (lf 1144046255204073562) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244315) (lf 107762072190996) (lf 3244315) (lf 3244315))) (node (node (lf 3825541157) (lf 1117018059967332359) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 1135019264605519926) (lf 13893214411) (lf 13893214411)) (node (lf 8389501029) (lf 1130511268542185492) (lf 8389501029) (lf 8389501029)) (node (lf 3260753) (lf 127554355527716) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p33556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487e7f98f790592413290ec4f50925486e01d804108511c5e3818716a183088486051fd8b421b3c8fe52199eba3bc40b78fb2a42f18cc32c52158b4244ae317865490ef1c5489588768fef21343fb50ed8bfe1a7c381895911da0884156832f0f8b43b43e25213895e1a4a908c2c10d25483e384822106ca0cba8ffd1ff241b00ec01f8291044e094a8ffc8e9007a00fc8ff890f24170c74904c35d05d547fe8ff85a11426189c2c380410ac228042a1803b007e0a841298259043e08ac1a389550e120ab449a86c903ba0d942b891bd065d481e3d387ca90a721842318852a40b07d473852038c66194a900c03b007e19542f48252a3ff46ac01d803f0bd20a8412951fd8c5e16028fdc9ed0a2e273a8fcc4eb0ded47de31a82990ca915862a586a50b5615828fac4e50979209e426882692c7258428b8962a3e713d424b40b7808602da8f8c78f034147be311856e8e9321643a480668f2320040cd87d70f2147b62f282a10cb1469e03391a7038947ae412886110dd47a60a08086a3cf12d40c751e58342471426e51e3a36646c437d51e190061dbe432876ea363052c8d8485190da214433951c3a3861dca8efc8050ecb219c3b251dd87ba137a8edc78d03451d7e3d8881b0ebd4766076811ca3af475c28985150a2e33e28ebd1d71a22147c6a451d78a42148c67651d599f6149469851d39a7a146468251b58a361474675511f9b4646d46b44751a23e1d428e8c36b165d46b65fb91ad18a52e1e15682af170d473e43e87b990c21ee28e6c6a123972184429c8530ce547263ad880790b2201a8e3c7890eaf21943ab51c5900e470e42c878ca38346646c28d2f0a3e357a8ccd1c1233234ea8e0c521237f149468151bda31e1f2a8ddc36518a546e63fd91b790ce1d428dac5211a8d46ce0a691b181d2021a8d7c367235b0da458e51ab854219528d4c5171a6526fe4df89bd010d27764ed89dd010d469e3ca87468f6f1f1c3db51a589be1d2e033874b1011468e1f081390a62137c23091a1900e21643fe519f86de19528cec04b05051e5e42c8796940b280c5028086a337053c04351998a4633da152c2a7054a021a8cbc291232b18d413f449b83fa0712249c4930cf6126a1c6c38d071212428c9c2bf057a454a396c70d0da618dc396512f8e1644ba874c70902b243a23e7c7d90f9d4646147827aa31f213441951338e120d9c899518d878a15fa43bc8770f8a1ca638287290cd60cba8c5d0df10d1436e38790da903b21b440e5189875a3ada89ac5452269461e1d6856ea1b7436c19e471f8c0e1c7a8c2c3ef010d1dee432877aa3071e3c8c0c74b00cd1f0642c87c0a2ff08542df47c390361f0a8bec6350cb120fe41f85d68e5718c4395517b8daa1caa39ec73d10d545e6225864ca2ef1c3c1188340a2eb08c42fa5173818a110a8b8c3a3083d45be33e8691092945b638782310c7e45ae19e86850e6545a62648494901b21e440647318c621cc28b3c30b050a0dda8b2c47108e600ba1a2c70f068913163878732897f131434184bea2c718ac38286c506d61ca28b0c1dd2035457e2038405005d457638287130f52456e38286c10c461ca22b9c5450ae545662a68639078a1b5c2c2515787fe45128aac20f0412158a41cc54d0aa207aa3a1c7431072175a38dc71b102b175c434887910711cfe39f8814901f21b44075153880610040175151906221f28a7c54f0aa200ba8a6c8710fe721343f9450d8a1a184c391514b8c964526435886d108d451e2dc8844a28b185c88851438c3a45063828728a27f3f5c7be81751e0944f60de81f0a2770314118827e8f5344ac43b47418e821ea23d2c7a5106321844185139844209b241dc83b0bad44de1b090e6a26b0eb42b95133855e0cba898c221055e0cda897c50b0d5a1c72896c80d225721e443447a7909a1e9a894c1e90c7607b2893c04f03d218ec879474b90861d2a892c38907910bd601f8209036e0752175c2eb0cfa0bd2891c13101de042c0ce91218eca447e433878aa23b034c0cc40f981f203dc349511b856e0cf288cc6850d2212f288bc03d028e021a88ac57907d6440a2bdc54d0af617d2889c20b04120942888c70f045617d2887c63907fe17d2881c04f22054436027820d010d442e07a8116a213080c1894001801a00040ff81c4a20f03d40a38116a20b07f40068001038a43d687a828aa20707b401683caa20301441f58086a1ff3f843238fdaa1fb00ec87dc0f505ca045a87cc0b10c2e094287bc375206943d63d6879590ce1e52879c209009e06dc0f650f1809e082c0f747e790ca1f9a877c70d0d9a43aa876c74310d21c6a875c63f0e5943a619a86710a0d439e385860d0d561c7a872c323064a021a871d0e30e3621a43a187c5109e0cbc2e98672a1c717142e48673065e214c43087c8a1a7434c6ba50e18c82111a86fc8790f89437638282af0d8a0cdc8618728a1b719f438f50d9877e00ba86bc70f04560d541a050d5818a09fa869c5171b71434638586150d5a0d8438f50cf856e0bca866c54b0ac1432e3b988590eb5432618e82ee8e431c2c39050c783a643162a583a30ad1430e43d87c790da1f1a860c2ad065d42fe385871ea17b0fbc2df50bb8b0e1b8a85cc75710ca1fe241dc86d107542de3868730a16b0abc19a50b3857a07b22dcc87910ed16de2db80850b71) (ReplayFast.packedGroup 6 0x51c08b527d84620cf2931c60f24c549ee2a583a3092e49e607c8116a4ef074c17645418a12150293ac7370eb1047e08f92738ede1ce28c3c6b1219913c6368808109e21bfc8c386faa4e314241d1846f09c21ac4248526f87fe45c6307850922e149b61ff843ca4d71b343994297852e0a4c04352698c7e42da933c6030e25499630786b124c70e8c86652618daa43aa917c221245d49461ab90e6a45f0d3438a922ba3160cca914c613217d488e31e917a8e3b184c287871c8e371c0c110834d0e3547be0c9837ea3b308642dd51b1853e0a6c04351a38c0645728c3c6a50b7545ae26586e0a26308642df51238d9a43ee31e8732887f179c21f50f987120f2a41dc83b105d43a62c586e0a1c748a428850dd8e06438a860c3f721d142d60b4912290f300ec87c486d81b6468a433c6c7230d2196386916a90c30d9c86e485f8a8a494242cc6832455215e38490c090ab01148ec484f8a8a47ba426c60b245d212e30592229087085c8d8449b806e126a420c365226120de0a390fa86671c2419945578a86155a085c035021515be2a2856e838f00dc0e341c9806e07220e2c03703890e5601c8394872700e41c9439780720e5a055c0330155029e01980a6815300cc054411f808a047a08ec0450239048602281208237011408d410f806a043a05ac043016902ee02180ba8173010c05c41e1808e07820efc04703bd044601a8110873300e41cc410d806a0432416c70921690ec602483b0875f01241d743b380920eca2b8c5450ae1208e43688228e9f21e43a7481f90f220b2009c84300251f8642187e08f43210c3d0479990861e623aac8430ea91ffe42188368ebb210c3ae47ed90861ffa3f5c8430fd91f7e42c87de8f3f21643cf477390b21dca3b3c8590ecd1f6642c87ea8f7b1f643de47b58fb21ed23c3c7d90f0d1fd640f87f4907f213441f4825909a212a40dc86110bd1ece43087b28fcb218441247d78fae1f92405c7d7101520063eb88008fdf1f5c3f747d390361f4a3d8c81b0f611e8e40d87a28f37206c3cd473790ce1cda3eec8670fb91df6433877c8e6b219439a481990ca20623cec8650f3919ce42b8672907b2154339474f909e19ca2ebc8410bad1d3641e85d680cf1d3c03347478e9a019a3a2c74700cd1ce63a2806680271ce4009473b8e76004a39bc73700250cbe384832e866f1c2419b43318e120cc219ac70906691c4e38187128e331c0c38c45078e0e141a2acc5430ab1156e2a1855a8abb150c2ae42a38c160a8a8fec54f23f9497e3049216a437182490d525d844e465a398c70d0e611c7e385871e8e571c34395517b8e1a45ea89ec04f2279449e1049126a253013c89451558a964552892c051224944ee320913a8a1b1c2c286511b8e1e446a883c03d220d44561079114a21700f488550fd828e43f2875c70d21d507a602781e883d7013c0f541ed809e07b20f8c04f03e10f2e02883ca879f01441e743c980a20f221e3c051078d0f3602883cc8e5f1c3439747338e1a1cca0f7c04f03dd42ce02790b2816300ec05841bf8aa206fa1c7c54f071d045e01e8116818f012c06345858a9a1612093c04d024d158e2a585628acf152c2b345838a9a160a2c0c54d0b0115fe2a6857e83ab00fc0ea43a580820e9219ec70f06790cfe387833e86831c3c1a043438e1e0d0a2b2c54b0ac915a62a585688e4b1c2c39247238e161c8a38ec70b0e39492e381924aa48b1c0c9224021807e00822b0c6050ac14836305920c9073013c41c47358e6a004a04dc09b0be9496e23f9044a4b307742c69026a4af411c82186df205949562f68237046a1a4c929c47508ee00ba928c6230ae1493e33c86810ded4936025804f04f9492e3838709191d492635292478b561bda922c7070e0a36128c6c6d10c6615342d0918ca487014425f52418d4e13ec37d42a38546485a91fcf4304ca407291ed23d0a3a146c67b523d9a1e14946a351f3a3fe47ca91dcfb902d63be291ac6d1098219ec37d52338da21a9c27286faa45b18ac3118b6ea453106c910c46f092d47fe28e85171a0547ce68785231ad11c0635391f28dff1bfc33a8700a3fb0fa41f6838ea1db18cc1ff8442804301bc01081d491971a9c27c86f680d3483403447c58e061f12435c15913a901a601e803f241601a2419c36906ca24e240ec5450c4e1b2491a4069a3da47fc91480410ac248c49108069119223f447989110bfe1a74110881c80d347b48ff923100d120761b4922c80d3488491487030082158403488db128e280c150920106d218ac90a8587218227dc3e585450d822134419857103ba2492034c69f244248a401d8069003200fc03b85ff103a07a48fe886b119a23b446f82a104a60d9c311821f10ed21ae914886b06ca0dac4ac486b80d201dc00c81e923fa48a401d803f2465207687688ca8a6714cc40e886aa1db488491490ed122a0da449c50ed8bfe1a7c9109229007600fc876862b0542094c10f88772452245291cc1ad06fd48de2c38654a46743b41508253043e18ac2ff869f10ee48ca91ac1dd0ae148ce8ae8948a46300ec01f8347245f0a8412c522d8c5621de3818876a43b00f4020921ca45719ec25886faa1db01042b090ed140548a601f803b24451e963d2826ca44f1a74912c5ff0e2b1c0c38a51fd8a9a47f2911c2a10456094a910c6cd0e55)) (q (ReplayFast.packedGroup 6 0x220c8a050c58d624312a01d4030ab150f6370943ba53215baa1cc361283550de8a085cf065d50d6371943390362122a18c6d70afd069e0d384ed0a7d50be318917aa85b213c522542b907e20f2a14d3512281448e290851f149a448c51d542585561d3aa10c615225d1c8634a942114825094521869d0d42292c519850b0e415096a128a4b0c1a50848978a40a84b509451f54278b3e1bf2a12d42114821a5c52484f50d3e28cc18e9233260a28f42908a4ca8470e442085421a842292c9fb8a4d0d2e292434f8a33063a48cc51e91230a3228eaa10d3f7149a50849868a48a8431a6c519835f0d32439c521472186be1c82a0fc613264950762c382850c9515861d18560a7cf187435c859327cd506e3568720a7cf4f9c8a05419835a14f2a0bc25104ae0a7c05854158a4628fa863c617218d504e1cd838ea52721fc43e88271036156437181c12525504634282eca81f17ec38c53f9a7f221faa06c2e90925502e3428342a813074c3088250a6d34da443e54078b261564a0186e2a80b164c2ab540390462172a00c5b922814ffe12c8255039608b401753fd869a1c629fdc5890aad4fe6412864aa7ef145c51f53f58d8a28d29f9c5fb0e254fc634f834b0e294fbe2fd869f0e254fb628b8b24a7d7146c9b353e987461262981c61126054c5e3879316a7cf451c32453e5a1a636429f1c81d03ba20d43de8308a7c316d40348086a7bf1bbc3748692a7bb03340cc46f382821bcc37693db824e03fe07f80fd0d254f661ff864127494f5e3f78760a7ab08bc9e9c1e727a318ec13d53cf81da043a214c5d90bce108a210c4290bbe10829e6c41d083217d23c8c0db0f22116a9e5c7c30ed54f263cd87e2a78f15b40f053c58c22158a9e1c1412783083419353bf8ede046a9dec5e10be610929ddc029004a059a9dcc17502194ede077816902194e7637a83f10b7a15a437a939d0c0a16f2222c6b30ad110fe21f8444a76b16fc9d9c0810a014ec603d8500a75f046c00881dea75b19d43418494a75717642f38424a753410c9d3c52b20814e9630b93189f5b12b47d653a3829a14029d0d3a10a26146459d53a19696145459c539f8b120e529cec6f50b7d452e2fd914aa73714bc820539987b21d229cbc5df0be60942392c6150d5e1c929cac1ff006e01140969180a727086c1f886f50b81121628086a70d9e1a4a23dc47b090a1a4a080c10101260cec0b35391a31e20f29c7c1010d254e36076810ca71706e40ea538985be045a9c3c20903d14e162af85c0a707042c9c0c00b014d4dfe25a8126a6fb1bd4193537b812602c29bcc08b016e02a49bbd1b70eb14dd6085934b02391ca62dc90df0e514dce333866f26e345049b7d0c3065d4db69299355097a436609290d8a6d708440ea514ba2961c4a9a4d15f2691461602091849bff00d401c8dfea6d3206c37153678a2e2d2a9b2c6b522ca125a6b0c51b0a4235829b1c5c322814d868f58556a6bf033c0668fcea6bb023c05b535b81b6034478d535987c23afa9abc6bb0d2e1b8c431885d231e1cf42b785c30e294d5692984c0a6a7041401750f987ce43e29a8c81b10f946a60d981c49a7f353c8d48d3ea69f08ac1a0534d8f521c629a5c7650ee14d2631c85f4a68f08048c053458d2e1c5a3aac7550ed14d0e1fb8414a68318ac5b2533fa4aa0cf28dcd1b901554cf63018718a6770aac18253398bd20d1299bc615217d4cd635a8692a6671854998c361217d4cbe31c86d7078a15fa996c3f10b814cae15591caa6530d2c42b52df86aa4b3a432c35725be219485f47d38fa61cea993c6bb23954c96357835f217d4c8e2e48334a6430d341a58a5ca63f172438a531d844e095298dc22704fd4c6611385f4a62f0adc92a911aa62b0cec34952778d6649da989d25506854c462759306a5bb1cbc85b868525b94c3e1ff92bf8c724afa955c6a525554c36366872ea61702440175309851e0df2983c6d10d514a7e34f929ea60b1b3435452eb855e4baa354c6a9063a1bea981c1d30ac54c068a8881ca5ff151436491caa5fb0adc19f52fb846e0d0297cc5870b01431e35890c6a5ef08c495e52f5869e1a7c38b52f38e9e21a28c1d18303314bc63a4875aa5df077480e52ed8d2e499a975c2ab1725432635490c8a5d317cc12a52e7855e0cc2972c0e508454b8e9718bdd069232ba971c34f069a2e4a970c20d03dd21962ec85e110c94b7e33a867d0e664b762f4833ca5b701fc1d252d988de125296bc2b705dd4b560e992d38c2215a2968c6410be94b3e115833ca59b0adc34952cb90f64b2639e8712a58f17fc34e8712a58b08ac95e52c3846a08dc8b252c183960942955c6cf25554afe1e2843ca57b0d4c88d52638b3e498a95dc59f0ded4ae610b8326a56f0c7437c52b58fb21ff2959c02505814aae2cf91558afe160c2ec863b22aa4aac0f452b189921b82957c7a90e294ab631d857ea55706dc2b152a987120f1a953c6370da60fa41f8857ea54b11bc24852a3841e07a2950c0f905b6045a94fc34f0e291f5e1c987d700cd4a761f483eb0ded4a6e3709299903e216a94bc31d0dfd0e8630783a121994a568c78866a5270c2c17652918e7a2172947c3f50e354a362848536a51700ac1e45289829e1402943c21b0b754a1634c858b0dc54a0e10d85bea50309fc140822f03d91ec63d88746a4ff) (ReplayFast.packedGroup 6 0x2bb65728af30b122bb2516c7c70661272e2a5854d00e201bc2dd47b18f620a2a4c7c2f504f5254e34086792539242e10981d491ff1c9c8eb91d48fff03d4049914e8edb152c2a68083010216ea3a5c87110d2209486f93230c911bce30e86b92281166e35993028afb148428b8c7a89b731e428d8c8680a701140298f14891f1d2c26b40598bb2178413f40578fd62022029cdef1bda01240238f4d1e5a1db42bc857d091e014c37b86f9096a1bca029cded1bde011c79680491e9a1db42be848f01fe014c4028f5280a723fc2a98053008e3cb49e18f391bda37bc0248f4d0eda15f424780ff0af23d5c2b5805900ae1b7c2cd87ff1012136ca3c812691ff014c0238f2d27863ce46f68def00923d343b6857d091e03fc2bc8f5705ea3c9447f8f530dbe242ca3582c9022e3c4a498c1bd058123fe0238f2d1bda37bc0248f4d0eda15f424780ff1009123e0248f4d008e3cb43b685791eae15f40298def1bda19f435386b127860bd479c8f25091e3d4c23d84891e9223fc789488985ea221630890cc8edb011c79680491e9a37bc6f6876d03da00a40de88850972440c093488580923d340238f2d0eda07b401488051ea643cc79280530d4e1ac49e18f39091e3d5c1f585bc891f1ac4353946d0dbe3d24485848f05923c4a402c14326fd1db60238f2d21e63c940248f4d010a02043b68f53096a0f2c01581268edb011c796820d1e72083c7ab808100a6132436f86ff12160b24789805581e6045a029c0471e5a01247a681191bde37b435a876d00aa12d425c8f53055206f415b805303da07c4107820d24c23d5c79c86df1262254c5168a0f0d8a0d9c18491cf22b5014e0248f4d00aa011c79684b51ea61db42bc83c50e5a3d5c029820d1e721b7c4c78a2d0a46272a029c0491e9a015435a8805096a014c78f88851e7206a44444805808e3cb46f68def00923d3435a8055097206f425a8081027e07b40298f1e80ab011c79680491e9a015478c81410286440c79c8f530af21b7c7ab40558586001c02a8f19022a51e478988050eca043a78cd1e50d6a011c79680491e9a37bc6f68f18a8f3015402c813f02863c7c7a9852d09bd1db68f286b50586011c79680491e9a001c02a8def1bda1b6ca3c8f13021e1db440584db222a3c640a081430dfd136e0248f4d00aa016424e84b509b63d4aa3cc0f3027a049c35a84b905b648ca8f2d1e500923d341f483e701061ad424b846f08e6049a8f2c0830d6a01247a68def1bda03cca3c8f3905b64792a3cc0491e9a0fa4042808300fe1ad4444547785923c92a36c6df0aaa27fa47fc2c90aaa23fa78cc127005603fc2be83ca910b011c796813f00923d346f78ded097206f40f6818128da0ef478c93c303520dc416d910d1e7a3c4c0b888849113011c79680491e9a37bc6f6888903da00a40de91e58972049a444cf53008e3cb40248f4d009a37bc6f685790afa51b47ab80ff0dbe049c44483bd010d12e625c84bb0d25014e0248f4d1bda37bc25d84b90d2612747a9852d008e3cb4003805300aa15e4a368f5723ca1b7c79c93c305860b5c16d8f3d1e2606840bb878b0eca042a8f2c05300aa01648f25475900e51ce3c681a0a207020c0409102a8e308340f6546f81e604f4093546d8af215f437b546b827a050478982c91e711c76356871ca2ab1a1433e90cd07124552a34c2bd046a0cf2a33c145022d4a8e2c292a30afd51962b4821521992cce229844d1665518e30b8256a8c3052488554058d325012318c04d0096064229dc53b148e18c451e8731149a517e2908a3ea8b714fc0d781b128b616cca2ec65b06ea1bfaa2dd0e5010e16d437f46318c622904a2cc1ad28af138429f54558d8a4502318c63127ee2932a29c6d7262d51462a686d724a94cd624b841b09294afe3ae87808c631b5429d8a47098b18c4262525588de4cd232ec2a50cb719742ec865aa25b18a451d48678a8a219a891d12d0a0d1c8631e84c48a7714ec52687210e5a2912390d2bf147a448c524861b24aa1c84525544f8d7a132ca25c713288b4a443705123947e4afc8918a3ca7eb15bc37083a7099212f295fc53b149a4a5636a872ea4ab14eca224a43874e10f2390c5fb0a762934390872d216e4b74522863d068e15142c68a3b14861c528fcc81f10d1290e94a8870947321c4412864894671324260453b947e434452585fb0e421c4c52193f7148221c44378869231e16e42908a3d0a76118c3418a33148a1b048ad944f0b0e16348fc8a4894671c3c4348521147a14ec341888f111a290c348925508c64fd440692bf07e6141c0a983448a774fdc52093f50c3a434452588690a4228f4437881b10e2463c52185fb0e0a1c84270942d148a1514360853b0a1228e41fb8a350e86087c95e8a3328961b44524858d061a1b8aa25c6c1097a0e9c42785870b1a1bdc524542d878a1b5c25e453b835a14ea8edc74923b550563088254a7eb505451d4a43a7ea19ec33a93f71482434452586a70d62292452185932896505451d8a3f0a4228f427084bd074e0f14a16544b8bf61c84417918f10461cf4431944b0e29513e38287210a8a217c8e582ff146951362c986e0a8971c8435386b50d6229245198a430b261b8c1628558a8931ab485f54478a1e1c8aa22c8651499443e2a6910ea8870e442ab544190fa206c370543f8f9e))) (q (q (ReplayFast.packedGroup 6 0x3c7e3058f1ea77304c49dc54d3825e4f3a9e3c1fb278d4c261aa9308a50b1aec94244d5828613522afc2150abd523e2019518a6cb044c9b2547b8426534a9c2c21527094df610d937ca88f083ca8354058bf25012741c5db1d05219e3128866a6bf03449af535b81ba4d6a931c6a524c5217e360885e90ab04a442a484f8d82213a420c709108120de01e8836851b033c14687aba8f61eaa51bc53b146d014e0218052a5ab037ca4746b38d664b52309c613288d4aa61f392a8a3db17748f65127836e449a892c3e72249558632080c5050550fe1b3943f2265557e9659454aa6b0aeca9a555da55e51528efc13523bd556e3e788750e2d5566366872aaaaf170c2e49370a337312c657836516e9136610b919a89ab12dc093406389aa018c26c555587c2037439c55538d62159a9e4c3df0aaa02c420483992792553a2afc3ef0abd015e251852b2aa6015c26b5553894610bc1d75551810a020c0f48029024d553e0fd85550366071aaa6c6a50ac5552e11982770135552621980b8aa8f18cc32b95458bbe110aaa1c52b0866116aaa0c60b0cad54fe09d86df09bd54f6065808b086614bca65953ba172116a88ec5e90be6111a3a8c751223954e6049937b228a059aa9bc5d90bd20942a9ac2b9005d4e1e0db9386aa6718cc1ff86090be91ede15783090f6e0cba966c70f259954c615c82bb22bd54be1fa8410aa5b4524326552ba53e0aac97955298cf61a0c37d4859897e1b4442c84bca8e70334a39552784260dc412750cba6ba03c486553b18eae1dbc05b800b02350a0603f93b084f30a042f4827884df18841375525856e0d4c86455238c2e107aa90d14f0d4e0e2434982bd005d547e43888270ab94fee2fc93faaa3b0d24198551b8bf64fc2a8cc0ad045a0282430c22110c148f691e8da28ef705843bd8762a94f03b4a5354e987b60e1421794e8a71b04a49c65517a8a2045a3fdd4dd085e1fea26ed181101213729c7c6050ac5040e081938eaa2b16dc862c60f218953e61c294f8aa2700e41ed9180a8f351e4054551187d2021aa87c08f29914c8e99193e4aa1b01248ed54fb8812116a12cc08d29f5093e12785e104b1542e1618312a6cb008c00f801700524d92865d0cb0235157e2af85bcaa1305d49c1c1a327061e2a9bec14f26f9541e2bc81ecaa0b470c0d05503910a0752a80c0e529ff106c05854fd81ca02c2a7dc0d7081e02a2a70c08d01511fee3fe87fb0fb246dca7094f987aa0ebaa7bc315296f1f0c3bb54a7825252dca5353798196103c2199378a9eb022c06580b6a9e716ac3028654a9e31e2c0d154ef81f6049aa76c78b034153ae04880df016153a625683aea9cf085488047f981e620121c9c45b0ffa1fe43ef87570726003c05b54e581e6049aa71c63d216d538600780a8a9bf024c43c539980924e62173c017003e021a160c1b90581007600a801d010d0b6617382d90d2553761ea842f08b54e0e8db9382a7974f2c08854db90a220bc2b954d9822e1a9c07c54d78da21b3c1e554d580920e143eb54d385b20752a68c21b0b794ede09893b6a99f040c0b3409785c6441a04ac095012e17d2a66c03503461e2c3c687650e92001c08654cb886602daa64c431016d528e01a94a294b72a1c52d834b15cd531e1c2856d07615316285941aa98711bc26354c18076039404351b987b60344207808b237211723f4c3d3070a0ebc1c987dd0fd11c9634b871486c70d8c39252038c0a480a21cc439087617d2a5fc0ef0592042aa5ec081010615e42df549b83f2526a9c2c3ef270947160cd91c509ad1d1e3a387c30625477e08691df09ad07260fa81b3039152ee10d82130ac552e623784e50d4e125aa5bd34b021952d63f59181000a0ebaa59c19b22420432998c6150cf24cc2a58c5ed0a96154474180b100fa039ca57c1d504a138762548e1c90471564411882ea95b38ac2988e289d0717b4a564dfd9bfa393474182cb1bf5379e0668de6a95b095ca4f8254a9570b1c099810aa95304a4a53c0ed0235526e17c8312a40b152c2a68bcf97962f3c2c68bcc9cbb526c9028e5ca3530b2c8d454a5827204c470254a3a3021da408654a1807e00ec12b549f8a9615449b5549d81ba033c6f3547d8a1e0e925ead47d17a937f6a4e8dfd058a37daa4ec2c70592393aa4dc20103f6392aa4cc039006e3942a4bc1b3234d3896712817702da37c2712cdfd02d23892a35c0d301b6375aa19d46b15b54e0e3b293829ba750cc6e981751bf950ce0bb9432a92b007403580b0a9270b94a3654919d7e14c4764548f8122031a889d11303d950ce0bc8dc89cfb50cc3254e619cc239f40fb8e709cc308140fd8e60a91b14bc2968ebaa91738142988e02a9131dd408e4d1d885e15b468e54879c7a05a47145485907e1f2c19a54839e2a3b5a9f3c5f927cd3c562a5854d1e29520609784a5239f04748f084d69e2b3c548e7947f8b1a164c570547d8b122f6a02ac13d00a951ee3ab80b4a8f31d440cd546d8a961544485546b8a96153456b858b15a94dfe9918d870b263642991c58b0b1a3622981c02301614a76095811ca3cb02c40118116a3ab3b5c76586df1d19473e2a5854d22072bac2c58ae29ea702fc2214f498baa141a79cc54b0aa208540ea4f259d963b0c2988e469e3f0a7410d86549e33119497f47ff807a1ffa78ac54b0a9a) (ReplayFast.packedGroup 6 0x5554370567f851e557a9c8c54527222072b3ec5870cb5069e0d3853f09d20a92b3dc6bf2cd62d74b32887d10361b8c150830b070159e631a957eacd70a64aaf5589851e562411383770bb209ec185966aacef1ebc14548618c5621823a7cc8b0a4231fa158c54905621d3ab3ac6e1099214e2a0ac22b2829459e30d9166a6770c3499d5673aaae4abab38c8690b9e437c899566f844250aaa18c63b286159b63d492c6ac5b555c95785cf285548de91b86e2a8571f1419754018c5e58b2428c5432855172e2a28d968b8b21442e285cb28021c4ab35c1d70605549e30e9526ab4718dc36995a2a5e7150c97992c6acd30efc1c7566790de4bd2b32c36b2bf559161479644acc71854ac4c28f2b113c7e10995371e3d59860ee87c90f720c0ab2fcbaf0a422edab2ec64126331c2c98c56578b1a1afc418881b2b960be4371419f818a595a0cec19d00b6067ab2dc5fb0e265956438886f231e206cb2a5659a3f22072b2bc3c5087d5956ad682f92b95594e2c69651908246f440e564fa3ee593613c820f2501592e964885cac5b1814b16553f8c3a54fab24c2212c55591e879827aac8b089ca044f4982b23d2419b5643841e07bab20c1dd2b9521463818851239621ec4379362ac7f16342b7563d8542497ab1dc54d0b6e3b5ab1cc09329f958de185837eac6b0da4379517d853245f2b19c2ad0d724dc61b4862b04424dc2b18c0c52c5f19048b985f304fd58b62ce8654ac5718b41fa8742ab9f0fe4ae7562985420df2b13d1c3024158962f48254ac47182c1295363a6c61c4ab10d2d50319587e43485b921be50dab0ec58b10bd586e3058254ac33188c2b9561789b63272915d22b0e2d585611083349b0f164c6c351678b1a56b48b3864aabe30d2caf85613855a4bcc9f85611889641c2b07c5f9107d2e6e5cd8bc308962e82b06c6d50d25582e01f803d05e528ce08c8a32ac130f1436b86392545581e3428732ac0b16749975603818a09e2b00c2b505661cd43c981c4abff18cc32b46738e0a19caafec0c521d957ee3159140abf318742fd92aea803500443455f7a58e2b529b9c7c92bed19ce9b9867323961f3cafbc87d286d4dce2e99372abeb02cc13855f3831e062c04c80c6abe3556c42b55ef8a4631b2af6c3eb097d57ae291897ca2eb1c3431f9174abd33f7c7c281751e15579e1ff8422a4e749cc08e54258d7e50922bfc6370afd4c6630a9331263157963068568abc7010401f8568abc31b5425e54238b0e508aaefc1b704a5577608382d0a64f151499340138216004c3b455db8f6a21d2aecc24305d5575e3078422abab0f8c3a455d38d9e15faae8c3f5107d4a3e301862d251d573e316883eab9b013c02885848f43077c3d087749b6f186c6db477d90de1c5a0afc77d02bd572e30d858d0d7615c22e6c45501a619342e68412ab93471c0cd5479811a034c0b59478ab8f03bc08555ad8b1a1aec37152118a8a56b239dc7a30e7500b6015802d24215716225952eab871aec2b755c18a0e175419955bf8c3e56d2adec09302cd56ee3fe94dcab73040c0b355b78bf2164c32455b588961922ad9c20d04f156c64068506ab5f141cac5c5d123955626113958b2b12449c12855ad8d8e472a73ec5f90b2639f4ab752f98f4e2094136864b03ae4be2ad5c79b0e7556a62c3859a837f0ae40df55a78c6e1b4c2c041bf845206faad2c03f0076093aad1c1d70b014cae35f932aab4308ac15b8359068545e657a8af90b1a2bba7dbc61f22f13dae0ee92989b6f16343254dab9b8236ac2c58db69b77164c6dd4ef79ed63edc0b78ef6a80f17e4a03559f87ee141aacec0950161505ea0b809304ad566e1ff9172ab3317642f3841eab2f1b3c2c05423a8464332acac0671002116a7ddc5870382158a77dcf711f7605bc77d559380a20f0c017543ba8761b8aac8c5891b7d563e40f8844ab1b16346d3558b84aa53ac13c558984aa53ac98d5587809a012c0c75585a8ca16fc86652998d76186c2c6857125321b8aac1c6110482158c2b483ef22615606062818ca2e719048b9481384620d122ebc3f70bae20fc3e7881321811abe3579332aaff0a8430586588f77088415781dd060609b43d387baa82319d4a0852c184524b02abec0bf087d55ee2e79140aaf317fc34e8558837f072c0df55778c1608ac12855758b264da69b486f28f4b07743d29562a90b1c24a425573843617029fcc61d0bf21bcc2c993f8aae3162c40e556f8d42164caa1536b8c2e518c9b58254aadb176433a8732aad71c14315822106d220fc3e58813066e19c42835435a86a192aab4c0250452505a86dc6150456436aab3c59326a1208e2fc85891046558a9a8c36b2a864d4437952afa55e4502ab2d3f123164ca2ab1c5891039557e0d6837caabb0c2c1bc5543861a1afc37154db8a8a536aa66c13129994f862d993e0890b153424253498a9a4d22989c70f26254cfe387933ea4f71ac493d553f8bf6557aa93c5fb2ab952ce09894b28ff7035c3fd54d587a65352a5ac049296950fe362943e8afb0f84aa144db8afa136aa58c5db29614f7609b93dca73b086c9ce53b587e24ed29f1c6c927c54dce2e5937289e3020c27850b5806a42d2a2ac61d28a954661f2953eaa1f085ca9354bf826652faa83c0d12a1d532606894c8a9970344a6554c787be531a8d4c1f52351)) (q (ReplayFast.packedGroup 6 0xe1c1b390bb0de621fc8688bd70d7e0abc40788bf1176126c0ae815b0fa229844758ae7218e59145508a4b0bfa0fdc9b896bf06a2151c2a487d291d70d9c379887d103621fc41386bf055e1c242a1869927f255d49f39405289a472c06e8311061e0f74232848e8fa3056c1b386f310fa206c3d986bf055e0c3434d956f2a861b9457385870b2e1ac4308856303820b4c29091de89370d9c379887b0f8e21fc41390d117ae0abc4308331066e292c2e4822311d629841a896450fa22b9c3cb869927f2164c24d855891d70abc1b386f310f61f1c19b85d310c2292c43e881b0f72191435f8709061a1a6caa1932b060645e42c3846503ae5a3456148538d6a124424a839f2d75203e1b38bd721a2056415786f310f61f1c8968861066e17544298223044a1724407887d103621fc412918f104e187435f85070a42118c331846d08d6148c475964513a24fe4aba859327ce156406e830f21ea126a475c6bf11d6239c5a38b530e6a1384a168b6f2b9656b42c681db06225a024e8d62f1a31214e58485232c5e2ea21c3c367217644cc8688ad1217645a435a83670de621f43dc887f104e43445eb86bf055e1c241c381ad13a22d74b228d712b12142442949d18de621fc35a88250fe61874384822126e205cc4e88d71218e166c0e986b319a6161c1c885fd0c92192c20a844b050a0fcc681824f2a6e53ac22149d18de621fc413887d0c3a150c2fc93e7280a214c41f85090816334a1c3d0bb22d20d9c379887b0f8e21f440d887f104e43445eb86bf055e1c2443083370ba6089411189d1139a2d74b228d710d324fe4aba93e7280a51348e580dd06220c3c1c383dd091e55542348734a2d343448b4869b06ce1bcc43e87b9055e1afc1868303060a206caa1859915a21e6e43e881b0dca1ecc1a49371059e19cc168879b09425a728b4d0d1177544ce34b953ea25b0564a8e50bba2665aa41a690bb15b242ec89996a9069a1a5c5eb83670d7e0abc45888af264244b45238227051e2b342818a9d0c2e094412a81cb015a459428486b5035a566cb49837710fa0c2c172881b22d144b61b382af159a140c54e90c715c6150c2ff912ca17744cc8f990bb055e1afc1b386970a065aa41a5834d14b22a648638ad50a8617fc8968a412c5e148c554512d855e1c24b32886110fe55ec43e50bb86ce1a5cb54834d17ae0a8430592170d7e06b4b358381225a0c2c85d51f3a26647ccb54834d158d47ce5eb966b23e548de30195d0a3e75aa41a6869717ae0a848f99682a25b4504b32912ca3e70c2c35f8a3f2cca42ee43e865b103642ea899d13321a235f457a815910c22dd4b1785231a4d44ce8689133246e2b74868815910c22da4b1791f2a97752ec1935237a26643445eb83670d7e0abc150860b242e59acb419673246e0c2c8a0887d0f720c0cb3d886103ba0564b5652378c160a8490b90d117ae0d9c35f82af2d0659cc185914110fa1ee440d8303246e59ee2918b46a46f1afc43081dd02b22bbc573862f0d3248daabdd1cb0a0a5afa8b4d1690dc944ce8688d690d7e0d9c868967b2af621ec3e38bd715a244cc1a48bbb03a65adab3dd0d117ae35c40d68699054259f4b3d557b8c0a45048ad86292af60a64a0092171a415ab657782a1280155eeb3996ad2459140e93385c50a0621a42dc90df2af55b1e15096c58c16485a429c81b10a55afe384862b044220fa429c5430d32214cb6054238bfa0fdc22994230c91105e34d9542882318741b382af0bfa114c3248587219a0e4420b84110baa50fc0b98336ad5721f440d87b90f660d9c35f82af061a1a6c1a496bf05a20c0c18293712d560b3ab61c51714ad5b06a02944d07221324248544d8d325132b5fc3670d7e0abc186869b06921b9440d9372997711342298cba9733114c5cc56bd87da1262b5dc115010d5ae61c88498a2670d9c973913302b20884b358b5cad6f0a84b5ad5372afd5ac61138250ad4b1904b524bd7868e2f5cb5483612d62145cb5a56b1868e0d9c15786bf17ae4dcc40d87b90f664dc4186869b2a860b44167830506061b940fd96ab89961e6cb4ec77710a958be062828f2c5d1e6e0d9879a97af0d841a3969d2d522f5c1ae8bc697af5aac1a396a92d3a1afc157937106c25ad45eb815302b2292cac0c1ad2b012f5e1b0969d068e5aa4b5596b50d7e0abc9b8836706621f3c29088830de645048ad86192d6211bc270942d06ba2f5ab5ac35d17755ac65a98d57018a0a6402c8658ad570d1c35f96a92d3a0d841a383672d6218a48a0887b0f8e4b9c1ae96aaad670a6491c56b186ba2ea2b57c2270c6a0a4413d56ad8b3a480ab55cbbb02b22982b54c6bf0d2e59c2b4ec69b2d395a9e2c68866ad4711bcb5156a5818a09f2b51c4e128591e6e3d1879b03c24a140e356a18dca041c8b4569f88a64f9ab4ec3470d7e0d9c157867326e6206c3dc87b3061a550c16886e5060a03b409483e50942473ab4dc1592b3d5a661e284c6ad2f182c8fb56958c0e47dab49c6f3159a148c55755af82b256bab48d6850a4214945535685956e148c55256738c565a12b38c2af06ce555c38a96712ce55a3e7bc8f5d02da05e47ad937b1dc95a3636b863b0b0145e636d8af522f24da2b45c07d00f60c9ab44c60922f95a1e36b83bd09795a163148b46aaf755ec19b5683835a0e02b40c64b0c92) (q (ReplayFast.packedGroup 6 0xdaca9f52478b12219a6d7c67521f532ae1e092a299531b14b384ca782a65682652c353067d327e35d85fb0b1a512a64ac5fb2b9647e43894c898c3e18845a44c7d8b1a16246d74c6f89ea1a9c37d4c5f887a2fc61f483ca97231b4437e4b298542586a544c4f5260925261d18420852b252465590b70c7a31bc14a8c7d0a3e32224a4cc89052a148463e453786c21c7a14ac295252a32aa14ac2950a46322214ac53712924a546558295275d2526637894917e231bc3198a8910f6458c59480c505325934aa34a898a6e32a439e8a89258e4bd464f8b91192a329c34b9267218e317a64ac6b10da21394923453799124a54655853719290a5614a8ca49297053404383e9087d0a5665485fb052925269118caa852b32a4abd8b29052a1a5c34f8ca726222e4214ad29519561c1414a894912961c4c434880d035a32242918c6f018a1904acd9581031e317c0a9812307ee141c3368743043e09fc14b9589877610faabdd295195632a4abd8ca726222e4434f871310d216e4ac4557ba52a32acabd9589a2c62fc2abdc6972595525e23f8428a1b311bc27284c0852b0a54652861d0c4232ac9308b28852b186414a8b290c5645ec6554295a1b24eec14a4c958a2e325214ac29503da4984655862918de031430c84430be60a64b524295a4c232ac3148c6f0c320a529d7cc950a2e322214ac295018a110caa385f3041e5a9286cd261195618a463786191292252c062829904fe09e40c881bb0466436488e4273841606ec13981e88a6f138428585368f3f07d4a4b47738ee61e7c9d75579828a442a41dc83b1039015e1eb8056a5a308c4968557585ee4c9a8f5d57923d64b1aaa4c1531025503686283a32819550e30486589e3f0fdc41f429d853a3c7aa95c54b2c7515f6068857caa430344aa453dd82da4f72a8ec35d2c8951ee3609618a8871824af350db86b6436aa11c607264906e60dc947aa83b4404043804b087d4a4e34c9292a8131a7ca9553f780a254829bac28f2d614d8e2ce9264a643162c6d6522dabe6038c0c7520f855e59845734fbf8e5e42dc33a85d9217d15fe369857e90230d747df45d39022205c8e587cf0ba60cd28f9c72d1a69173606c85cc979b16342c58bcca3bf144c6c251cf8a2635ca8bcc5131afd45a630695e2a2670a841ae90f583a65ad2871c59d0ac942ee06290e09f6f187c22686489ae3186c324450d86c2143266dc3651615334e28a8d2897af18349924b758b262ba2584c1a70cb52b9e157920e952f03b49ba49eb84420cba4e8c5fd1f6d22fe30f844d2b6d221636b96988ac7158c6cd480f8f724dca3e9c22903d117161c483a489431ac444244118c3a1922184c4a10612434435f82af0e12104445f87d30b8a203c43f887d0a861a648c7881b239655c423189d10dc2132426585171aee34eca1691fe93a31afc8688309094222fc2e28411101e1f4c43f918f2ae2145c6bb858723fe146c4f548bf89420c2486888be901f145c6b845638a2e35f2208d0d10612128440785c510c218ac573887b0f8e21fc412918f0fe618443588563152e166c8638587103a27440ac8cd31aee10442ce8d7c93a32b445508aef0b3a508c57a45638d6221f440d87b909420c2429490d106ce1afc157830d0d36550c18186e50b0e07ec26592650ac65aac28881c113a22b0a573c4a1061243441b386bf0de64504b328b752ce648b428d859d265e2d4a407c4a1061243445eb9645101e2a5e28b8bba901f18445eb8227051e09440e0825509420c2486883670d7e0abc186880f2c5e2a5a407c69b0a521ecc40d82d3059e1b9408383490992132c56186b108de438c4074a9790fa4dcc8a083490c522aca4f5d32f1a752746237880e917f58bc8ff480f8f66206cb5082d28fa759942e2c51716b9140e30185ff1535128615783670d7e1a5c28185c508c61f4c25096a9069a0c2429490d117ae144440790c711760a8445f93f72cca21ec39e92c70a2e2b2245fc6172582569435a8635044e49341288255039e02bc056841b0832195c2c386e109924d9424b802f022a44041c7480f86960d34b614503ad520d3434b830906ce1afc157880f0a06499c8d188690a3a146c2dc966515962a9c55b819f147d203e40796a9069a0c2445f8517152d22fe25096a9069a1a5c1848bd70d7e185c86388bb054222fc56485430bfe274451f966510fe209c8c796bf2ae20fcc565862f0cae107c2c3944293a3431c564861705420d9c31a822704a207044e888210b7245048ad86290a362b2c553819f156d27462ac88eb8b0e550245fc517061122ee28b8acc901f5aa41a5834d2d860c223e9c85d10b61cf42dc93628f371ac493283a30b0e4ac424844a18d2e0d461b3953e861343441b386bf055e1c2485d86f310fa21ec3d987b910361cf418483510fa60c3434d956f2a860c1418186e50b0e16642cb812f0f36546c6c686110d6249942b18cdb03820b4c07694a323be11542508ec126551f4e86883510fa635a486883510fa62f1c4f582af0d7e0d9c85d86f310fa1ee41848bd711d63634b228b6910c2056456e47d386a20d9c85d86972a4e0d34563869721760d9ca93834d06a20abc35f86f310fa1ee4184850314b2228c54c88eb218e2b523e8c12f239d126e01b95ab03910c26023804506110e1e2cd941d28110d461b390bb2266) (ReplayFast.packedGroup 6 0x145469292230a26355250ccdc30a2e0a4a440c35f298921de89284be84db189c1364293898a0a4c579450d8c5621da149c8811af60a4c65681590a1a33941fb8a191b820d343018a1b16e658bc64c4a1b86d22cb4ab54a199af60fdc1498cad06c2439cb3f8da916e6150c300956a8a1b28642868dc0943335ec1498cad02b20d3450c8367189128666bd8293195a148c692962f16e6088456d8332852722045ed82311af6286c50c835522ee49f4a34816302ca148c0178d25080a44ec32080c52ac2111c14983c1216532662918d2497b722045ed90db1b8122064408dc297b72bcc6bd8c990d3a1a7c2918da917b6349415b8a1b14320d4c95e8ca528d217cc11b92c302c614840178d55077e0e741c74c9996e631248b1887b0e7a499c96392f519ca36a48638bda95b7462c38c87170d3e2f6c34e8da90c06431c67248818e5a36d493490b70e5e2dcc30c863d0d0a1adc36a8c491a4a35540ee8625105e20d43e387410f7a219496f8cac90cb0d94157913915ce0c0c14283472ab91c7e8ad915110bd13162628d668c4b1b1c312471b8d92483a262c71b1b3e0d8438d8d9f0d5a184c38f8cd91b3217f456d83f7110236842628c9902b221925e2c4070186111a5b3c5432c1d22065b388811a192d9e38d8d9f1b5e4cca440c51f252a351240ac5430bfe2054913471b898a326438d8bc506961a7c1568adb02b2556c440873f098a326419a85c90baa0884432850716ce368423292611a8930d643487188f8b1f1419a4b2d8cda1984333866f21b92196440873f098a326428385230cda3434ab588648e371c6c5968cd88e371c8c56d871b218e362a38dc4c51932150c2ff869d186a45d46868d450e3649845b34b2d8e46131464c8b2d0c06131464c93190e2a21a48ba8d4524c2488c3968b671a1a364c2a29648a633131464c88810e7e198cb4d8adaa40f1f3c43a8718a2eb147ca718d0c986b1a742628c990e12488c87d8d45186a1adc23282af25e544f62a6854b0b790b7e16f84988e473684391860319b217fc6c590c7178a45d45b3913d1acd45d62628c9906960ab439185ff1b16180c66c91751b3236849b886c126c6364a391c4c519322cb43915135ace621a2391cda1098a3264ac091751b3236842628c99226a188cb6586291b26343461a82af0d8a19cc34e8d8b2c0a1c8a89acda1226a21a42dc96cd228121de43b92070cca4dba903d1410cbe21da8bacda1186a18742fd84c519320d9c362914110f61cf489acadb098a4ff464c512d86ce5152440c4c5193222046cf8b2d225a2d9c4408d9f226a366443984c51932489ca8d8d8b2a3a2f12896c7cd098a32645738c34910344b46d084c5193256048968da1226a366444096cd228544b656d912d0d5e2f12896d2070f9a131464c9175225a359a903c4c519320abc61a51938bf61c5289bc6c5286d44d643984c51932464c6b392071b1644dc6cf951d178a0ab41a5869f263e1f342628c99226a0cd2903d193240e177c8be5207a32618d443984c519324c646cf8adb0bfe1a74b58519396ce359c2628c99186a1f3489a884084db0d9457381dd240e09b28bac4c52d92326289ac15915b540562fd956493cf089c4f34f198d6a4e1c0f4820d05d927a615e82350689189631291348e4735142908d66898b1c8c6c584c524a2367a4f3c63f2321131656d8c351ace13146d092c5178a0d3c34f871710d216e429191631a1a2196b178b66898b4b145e282ab069e1a7c38187231b16359c38b887110de463c43287211a1a147c6a292610e5a2d9c6c98355103a13142c3926490cb1b543698d451e32364a391c35510ca368480a8cd90c024b145e2822b13d2279c61a8d6725be51a41a086850d220afc0b28adb005e45d45b391630a4221ec6a2873d253e148c6cf8d0d0c2a1c8c8af83bf26da11fc1c751759ace21946d0913dac5e5b3a432d015098b33644328d9f15b64b145e2834f25be1a142628d990e421444b088d0ca02b08ac19e90151b4230d43628adb258a2f143098d9f0bfe1c0c2a98543045627a44f38691057a464c15f936b015a00bc1cd8d67071e50242328d45077e5b3a80acadb258a2f143098d9f069e30d430b855313d2279c96f86850d1e464c262914522ea366431b8b67227a364c2db858903ba4052b68c093005d5b3e2918d0cad9b1b1461a56cb8ce2198c2e785c328555b269348b6706ca30d2b61c18b0132063ab5fc6b5007e00f417854538d6a0adcb059452a3a7475c8e9400983fa0a2c3d787970e9200240e256bb838247aab58c34d0e2945ae35e916aab6b187cada56ad908e1cf493356ab8542196ab54c6270add59263849648ad4b17fc9b092c6a7eb1aec9fa471b87f218b438d56a186a60deab4ec5f3083d5a662898d58ad2740dc2aa8feaad1b4a443925683874e5a062c5884eac3b21c4437918f1036587417c9284acfb30141848c6aacf7149460247bfa77e1efc884543d8b1650f2b39c5b922c559961b592aea2c30dac8b055b58b2656d2958c81b25615986647964d861230aab22ccaf0612312a5ffc30917fd58ee1df843cac330c2453c453ba5ee14eaaf1c6c315812cb61a68ada96372c6c1b38b2caba329248b18a76ab9f0884ae755b78b7a196aad5c67b0cea131aac0c36718694ad6a7c92b529b955ee14484550c99551e8b18c1ca75f))))) (q (q (q (ReplayFast.packedGroup 6 0x36cc2f6868f19ee0a4c1a68347067a31a22abc5570946129470a45579d6212b470c42938bc6152c2ed854d19de33c467b85ff0d3a1c5443888270aae161c2c4858b0ca6493c1494e4181663aac34085e30bd61a342a684431c7a44942198e3b1c8211fc71f8f25097a128c29f8ceca5b7152c2a7809308364b6ca7f52bf809a03ec739529b9d56122c76951d9886610d475740a7a6ee029a8d5d2bf02c1467e340868d009a0144261519d80964c2a8c8c3712a994626133828c9e73152c2a6937e9d4f03cc8a74e93865a0c045324e918bc617b42a68551030609fc0f84e738aa2153c01d96d09073082c13a8838838b1e2c3ca8765026607fc164810b00220712732c68f0cf20904177949e9b4f0a0c732827e932f162c2c48a188cab1a7441141db83b63a3432a8ea705f215342a88da7132d36e632591492325369e0ed8da71dae178c2f6854b0a9a36e413d82991cce16da32ace910a9a154432a81f116e22c7a32ac1db0d02178c2f685db0cf209ec6dc86f90caa39ca748c1db1d220a847334e91854239ce2a68c470a96310c94d8c509ccf1a042a5854d0cf2476437c4e658a9a154410581ec927724ec02785e30bda467449d4e5382b235fa49dc68f1275393eb5f89109c9717ec2ff8dac9b4f076c34085db0cf2161c8fb86f91b4d36e62a68551041e07b26b3cb6d17c62e5c1a68a6296db2db41a7834919692db657e834b1521265e0f88e7283b7076c76b8b6d03b6178c2f685db132e359a6d8c31d28da09424cbcdb1132e2db418585ed0d1e1534142833d054236e46268cb10d92189c1b287ba9b63265c6d88e4b051e2dda6d8c5db16da076c2f185ed1acf152c2a886551b4e0c8c18e94ae932f36c418e94e70a9619e42ed8b6d217e265c2f6868f0a9a0cf4727834b1ace328a727ce9f16db076c76b89cb1c9e0dbc0ed919f16da2dc673996b11d4d2db62a5854d16e22ddc2c48b6c9c9f178c2f6836f04f5392e0ed8e438bb6178c8d54db38bb644ba511ca231c75369e6d8854b0a9a28649908db899b7336c1f283e31d75336e9ac8ec896173afc2b68e6c944738dc2b68e42937326e476b4a178bfe1a74a8f92c6939715342a89470937339cc2b68eb692771db440948ef9276285c0ee88ee932f152c2a6951092a73b5c75585551cbd1db60b18165229d076e0ed960f0dea46441b8853e83b7076cb07831d1e7213762f685db04a1076e4cb89cb26c6086c3b691852c1e0c7479c94990a961534943895307a2464429486f50db615440f685870bda1a3c2ed867906ea0dbc19e90bf1372076c7378e6d1cd2392c7338e371cca012409c80db051e0bfc3cf84dd16fa0d9465a479f99b62e5a26ec34b069e328c0e191da85ff314c5c4834b17f1076e33c85db217e1a3c2f6833d0a96153402381db1886311c6298b8917f217e434e82ad0696393c74981f509b9076e33c85db217e152c2a6879f1b4e36cc5e881db0bf61a7c17f479f8cf2176c85f879f0d421a745f1479f8bf219e42ed90bf0f3e076c17f479f8d1e17b419e854d1b7e2f6414a834b1d220a3c1b28b7085ff011c33c85db217e14a430d81dd0d92288c17f856f1d5e3ac47298e3b105e04e406d873d23b64a7c3cf4a23851e2df217fc1dd0d1e17b419e82ff051e2cc41a58b0a85ff011c74882ff09b926e633c85db217e152c2a68db9144636b46268bdf25d6371465886a1069617fc7328e9303b613724cbd60f0dea176c33c955d132e0c94153958127c1265e34085e30bd61a342a6804d0096014450b84410986265c8c489b8a323178cb0885ed0a9a154410d81ed232158462a68551043607b4b08968cad63098c73f53e1a17e4f82b46c68f0a9a365c5b58c3903ba399c1b292df1939478e10d86810a96153433c928723c65572b08d60f063a3ce437a85ed0bb63c941b8837504a1583e2a6854b0b6e178cabf560587e2576e10c913c9ca3395c6e6840f1ca156462f5854b0bb6153ca3e958d884a0e92ac0c5e30bb60dbc32c519f8bc6176c8cf55698bda176c1508250aabb178c2ed8658aab75a34371554d8d0219e437d55458a120e92a88d5911b65539e2a5854d17a216245ec4e998c36187c69144dd9d2e3a6438185291c72036c09c871509ba21bc24f9210a6df0ab41a582cea6d7397c74682c91c154d8e2a5854d1b7b01fc03e85ba9b6315346d885930b1236f26d8c54b0a9a56346d8531f8c8e39fa98cc68d0cf24c5e1f68494a587002c9dc529b8b1654aa8ecc6fb07e247622b8c6bb0d32162c94d8570a4eb0fc42dd51b995f62ba42c58af0a2eb17842f48654a2a31ad4b059316a273034c098817503313c4e7be8f6d04ce3c4a874d0a92162411484b8f0b1eaa10cc32391b8a1673f7c29790a89b871764aa24dc19bba382c0ba8e469b6b18442cf954c9b53139437b4da18c061a5c2c68a3924cd367e2d985b5010d36667a88d93886a427264fc697193d362e319805100960ffc2204d7b8d7643a26b3c5890529355631b86d32b9935161f4843c9a4b0d3c8c94d0d8a26146c64842d5869e4bd4aed82d499cb00fca734cd987d2201425a802b078d32b6656851b0a423592656cd430a2e34da652c611039a55a264cc04d00a2131a4c4c989130e00ba624d275016d2f6e147825296e702c4305809495e70b6ca284adb80a2544250dd68b06ed28666bd8a190526) (ReplayFast.packedGroup 6 0x22de0318ed31d7e036ca48813919b63ad402488b71bb600cc75991da916f3ad402480631d563b4c75f80db292204e466d848b1c1200d44bc44a99d563b4c66d80630a96153c6fb8e4d116e12a47648ebf1bb6524406d848b083638241d2803507ce3ad40248979891e1d146708765257e4edc71744a99d563b4c72688b700c637dc66d854b0a9e122c4bc8e891d0e37446fd853101b6106c01a83a507ce3a14024848f0e8a12a43b28e13276e4afc71149799d563b4c24589ff1c9a22dc34086790dfa018c6fb8cdb12f23b4c755848b00c6282c75d8e051bb2036c96d8e630e8a52b43b293b694173b4c755848b00c6064c36f8a0b0a62522c6eb841b25b653aca4394ad1bce283e07794a294173b4c755848b00c6398c26280db1bce1424a758dd693ff1a0433c86fd0bc6152c2ed854d006a338c7028e650dbe195c50549799d563b4c72688b70d0219e437e85e30a96176c2a6804312f21b7c4ff8a0f0ca6265a4bccdd912f237a2731ced300c63aac3a280670eca202ca8c8e051bb24edc96d8e2a9c9b17b42ed854d0aa239c41028207040207ec73b8e4d1cc609048894e7183e615342a88e8b03f207b473848b7a342018c0698eab1da6336c45b8eb3091653347044eb380c63aac0ba848b1c1122de76980631d5622dc7598175091637ea759ceab1da622dc8d0806301a600cc34086790dfa37dc66d91e32a1a3a1245bd1a100c61a0433c86fd1bee3aac7698cdb116e3acc2458e049d67018c06980331d56152c2a786df098a3acc24591a50092380245bd1a100c6034c01986810cf21bf46fb8eab1da6336c0ba91e3222e1b7c45b91daa22f445c75851e38a96153c1f383a50a1250ca8d0d48d00c5445e103806302ea034c019804927321d143a9876527024ee2505ca0b132e27ea85cc21b230937366e694931ba13a9e0268ea69cd30f8422d91a109ad21b62a5854d227a16ec36d864510d9386609c812b1c31387602480471cd137de09c81371d11379e06d8de699c700d401b8df699c33b2470e8eb499bf152c2a68ce119c6164c66f4ecb83e208725eaca6b06122a025e9c54d240a2f544cb859317a5390e17d94a69c0f03c43e84979883653aa031c06312f2391a6d9c21b222d25e675586810bc6152c2ed854d0cf225e46d98e4307de381c37d928706ea1962721c9791c2936ce7558e431da625e42f18eab0d0217ac346854b0a9e14241d283e7097a10f475b8ec31d9610bc6d94ecf8a96153c1f795449cf315442a78e789c873aac721897988fe121c4bc80410bd6176c21285510a9e37b473cc04b012200bc346868f030a060c0824e439d56390c7678e788abf157c1294ecf8a96153c1f783a500821a042a686791c0e1bec94391e31b16227a5eac54d17aa481270ac5db0bc6194c9278ed71c2a3b1e79c84c49d670f9caa24e3186e638c2721c0410bd61a3434785db0aa2153c721848708fe25e42128ded009602440c2818326a5390e340854b0a9a19e47218e791c0e1bec94383752ab939e62f185db1d8d390e2a6842b224a0fbc7218ebf085e3ad2031ce7900c5390e34086791c861bdc78a4e798a9a3aac215912523b138ee7218f14952f04a454b4e318d1e19e41778e829c3737f4448428d81160a32149c9b91349018e0318eab1c620a4c71d854d224a02cc2bec5e30bd6110a149c0b31d56178c2f5854d052602cc2f185eb0a96110455585eb0bc602cc220854b1d5615f41f780410d02153444f8e1b0b7a478c9208eab07de227c2c394c12b223aca70dc0b30bc617b410c820f1cf239a413e8265147515f605985e30bd6386c2208eb50bc6152c2ed854d155a15f45554ec78ca6493ca414eb3a5d62aca718c5eb074e178c059844100c63aac76986810bc61a3423f84bd0e662a9c552852103b525e6346854b0a9e19e498b83a48afb16243298aae80c725e475580631da6122c2be4e2d9dae4c7c761457d9d5602cc7698e1b0afa38c42f585e3088238b4755847f1d8e05bc6ec8eb31bad3b1e755847f1c063814759c4311b6538c670d847f0d021a3425e4e2d9baa05bc7004e1b8bc617ac2a682928afb3b4c71480b31c4e10c42be4db3894614ac6d9457d9c4e17ac75585e3088238a423f8e2b0d021a3429584bd094636ca031c0b31d56178c2f5854d00c60a4e221912480c725e42f58eab0bc602cc2208e1b0d021a341498487091612f4716857d08123acc75e8eab0a96153c1d283ef2a0e1d6c4038ec70a961534251852b19de33c4031858b1d9d15f67188eaf1d623a9485c857c9c633af4a838761100215f476342939d5617ac2f180b30882386c76986810d1a3aac23f841b097a4cc428885291d6e3b2c7188e0b094605c41494ea581a24d7270dce1b1d85390637d8e069c371534215912508623ada703c5e30a96176c2a685b72bb619624bcc0b31d56178c2f5854d25363904221912523b21a0498592bf0d1a153475585e30bd602cc2219125098e4b6c02089791d6612b470d49798bc617ac05984430d0225e47038ebd1c3621543ba876d0eba1ccc7528c692a420da40ed530b9d5617ac2a585db0a9e4c2c98c958ca36b215404580cb0eea1d7405b48ffa36a23fa985c0b31d56178c2f5854d088644948ec8eab08fe1534892868d0d0212f40c085571c2a36ca975c69d2d493856761852b1d9536ce755847f19da)) (q (ReplayFast.packedGroup 6 0x25966ea926912220d7c4b24ddba4d221cc6ed8a2a9bab3754934920d144221cc5158a310d2e375c933886f103637646edc6bf1271376648886b5007a010437086e309920c2c24b86911c9d3756934920d144221cc5158a310d2e375c933886f103637526ebc07500e600fc020807700f2161c2c995531409375693488731456105c49c4dd188a642aa6e7c03f00821ac4302856890e749a44ea8041007a52e44da88730a2627c26e6c543239921ce9348041007a52e44da84650d4e487438085090a161a4446189771462180c6e6873f10e64a7c488960b068e4cf26e6d2692d36567caa489589b930d544ec4daf8cea1a0c24c4ce38d22125a670c03d007e482a66fc0c5223a558266dc9470d562552585c697289d282e34c943c92f7257c290896091f7282c4dd851d12f523de47b852311f5282e28b95ea93b30a3cad2497f85921b8a4bcc03d0082138424946ab8d5645a24b2c2270c2a528245bc09110f117161f385c49027058c15f881290db44a498d81e8907311f424486928ffb586457c47998f322a143fe875490030b247bb47fd8f322a145418daf0a2a29fa3d0c6c927211e6633a876b0e5e2a423b5d4590ed62a023c9c1ad0a7d1dae2908a828ec3148c53f475589522a4236eca7f0a2a2a0a26fc523150512a628b8a8288c310d4219908c88b712b408e4111895a1fa202dc05b0222116c23084df007639e2230c45b00b6044401d85e30d1e19e473c84a904860dcc1788dfd2afe12a42a5854d1cce16dc5e98deb01a23afa22dc05b022211842ed85eb000a0e44064845b004602c420f854b0a9a120c28486dd06f20a8473385b723aa131450c84591d851b7634085e30a96176c2a68679048a196437d85b71c29116e0a2868f0cf2116c08b84a904860dcc176446180b60444230845b09bf0dd4254d49d1bc6034473d4461a926016c08880c90bda008c1b8837510f1116e01d85510a9e46720e3c00507221a3433c8496822304446ee405b80b6391a088c0d71d85016ea35811101b6016c00283910a9a19e401d82431bce091472b804b012220e474b914f1cda03ac0e385551d7e116c26f8e2909523a9c2308e031d461dac16587c3216a526c743939d2919137e1218e570ffe46a470144a981b6385c0888de7107239b41228e970bda1a3c714834302da3a4c75144a7865a299222dc0db0222090c72b8de7107239b4025803b0122453c075824500b61e4c3cc876908c2385c22d8ea288c33a5c01d8460838f036c08882431cae379c41c8e6d009600ec048914f01d6091474b805b1d46071c3c987990ed2116c70b8461a57e3a9c7128e030596042a22dc05b06024efa0e3c1b300ba071a0cec05b00be067408e4441870a0eba1d2c7a1023506763ba87eb075d044606c8e7e81134edc3b2878b03390016755800508fe3b4a033d1b70eca4b0c054406381a64edc3aa89fe80c304443b294f0800b018c755854b0a9e3b4c00283ef074a122c204841b00c20864044806710da38140ba8dd881133aac769800507de152c03181931e4a153ca3e8ecf0b0e0222030ceab000a0fbc2a5854d00c25574943408995aa4bac56e40619d5600141f7806080cf375c0ba8e0280c31a0433c8e40800b12a400280611d9207ec4e58e6e80c300142548441000a019c0fd80890952018c22d8e6d0a62018222dc9cb09510186030805d139637e46e78e5d28da0b0ca84406781120014030805d0952018ca488e0900ce51b416182e11d3a05dc22d93831bb5116e25480050883019c12189cb1cc1022600284a92926019e4e58e5c800b3aac769848b000a381403194a50952019c4b28eab1da63aec06d8cdb141e38ac04492db1bb102260028063294a381475d80db00ce00d47648eb127321e348d08b0a80cf46840318eab1da6001475d80db09520c2c66d854b0a9a153c89283e708560e9424585090812106ca528e0508b637644ec81750ffa22943a44005a34212a47558ed319b625e44b288b700c604e418580050812122c033808913b2123c22084a31c0111064b28139061627648d2848f088205d42518dd488831b6c71d40899da63aac66d84a912f2153c2a580050812122c0338461074a01fc4b288b700c604e418585e30bd64b6ca7580b1088202242538035141e1d247138de10eb65322253c1390a9638046f88ddf0862541c3ad8761100e1d2440084d709be00dc4bf845f094e1b74a03446192ca018c09c8ce11c0600d4247406780c6379ca75946a800b3aac769806314163b4c7558cdb116e25e4002806708c2122c7004461891610bc70140679da63aac66d84a9116e25e44b28063027200d4033874910021e346718ddd0836123c8d28ce10db61184322858d19bd338e0318b0b82ea068a4ffc16b29c1276601a8037006637346e4496593963872002c0630272152c4ff8b0b19c2116c3fe880709be3adc3ec9399000a0ec42c589d90a122592670c4a31d5d283e0b48a0e96173aac0318a0b8192379ca35809129fd27fe09c84d710061f9c4ff80db01b2379c7578e7b076620e458549ff89ae202473494b51d5d25e67558ed300c6152c2a6854f224a0f9c87c842b074a12742458409083614248d0946b0272135c734880b1bae380c0198175114a019a45bc06302723aac2a5854d0a9e3afca4880db116e44941f390f908560e9424e84091cd1) (ReplayFast.packedGroup 6 0x458c4ae48cf90d216e400085210f5f234c8b1891a8e231ebc46789050d3e1c4493388690b72000447091631255233e3d786b511a2124c46748d18f5e234450c86b50e221c9c01f804113ca37542c395530a3a27e428d897f130d23463d7803d008252e4467c9a70a422712446c6910e011ebe4f6803b007e1ebc1a3884c8f5f233c446862b0f5e1c4430192af0d721b0c362891b125e00f402094b8919f1a7434f89ce911b1ebc388800111921a7c3058603007600fc42582a12462233412982ad043e50aa3d7c60b0e22180c000803b007e1ebc1b488c906964fc4150886904a6203486f821f111a430446a47af800200ec01f87af109623323d7c36b0f5e2452388c001007600fc4a18dd10e22233c47a88f706d2234247bcdcf12ce17fc00088cf007600fcab288d1909624f2388c03b0082510c38888d106d21ebc49f48d1800223423d7c03b007e212a388c7110bfe00ec020944300ea01cc03b80791b9e276c4c0851d13b91c4601d8041288623dc34f8711259626fa388c7110d721eba6e8c943007a00fc020896d120a431430b89f90bfe37646e886b90d862864a5c89a69bb30004470836b1255374634f800111c218acab292af129a0d1c6e4c22b29411ebe30580690f5d250e4a189ed86ba257a286c2210a19257e01d803f1099250e01e803f06ba24ac175831d12bd2346468852311a924fe49f852312851ebe01d804112e2510c3d749db8a12486a4ecc6970d3e24224e7cdcf11f9270e3058068937f000401d80412bf645044678629288623424ddc3692651266e01f80410c0a15944cd8587103a28324cfc03d007e1ad41a990ce933700fc02090e292bf1ad401e803b007e257c184835d219e21344a6495f807600fc50c835d109921ce01e92088f2f1874325450b885209ea000c00100ea01cc01e804100ee01e428594b912be1e5c355899f137e148443947978082000401e94b910e61e5c43986c50a16266c6e489d906ba251c1a388fd0d3e59c24cdc00112d71a9c431c041007e4b4a285c8630a1625aa4c6c6cf0b421bda285c00110e600f402094b9243a142c963879692c325844cd497d82d605a477249758d3a499a4b1c9631ba2266a4b5c96b0002010401e94b91336377c4cc496b90e6258e28d89618a4226ea4afc001008200f4a5c895f10e5218e0008041007a52e4439886312bf246c4aec5211239218e43490df0b7221cc362895d06ce0abc431943692bb21cc0208001007a52e46e489410a4a58bc49f4863868e276242fc2270c2e2f6a3cbc9cf0a4226c2249c03d008211bc2708496800300042498dc910e6250c184891c892721cc000852310e63724b1789da8003124c00088730e0a00f402087970a16272451383f70a46180c4c68521135611bc27096a3092e283433a86950a8a188c25e9267074e21c48c7883f28f6087c0eb95608f2f00044bc89ab10e614844e44493800200ec02084930f2e25c2249c00110e600fc020807700f2124c42f89672aa6373c2df89610a42148c4af96a312b9217e01d80410f2d124e000803b0082124c3cbc5090841124e43980ab09c225ec43940ab8d3200f402084930a1625844ba85210bfe1c4c4af852310e211bc4ae918f092e5a8c33a896b2d0612f2000c0ab0002258c43940ab81561e5c2a9885f12fa161c43196950f59218e3cb80ab12fa162c2c3885f10c6270c0008510938701d401e804100f2124c280932f1385278618682ab059d218e3cb80ab12fa218c2c988730a3a37624bec7970aa601dc03c920d0b8223ee01d80411e1a426420790aa90c726ec42fc87311f601d403c87970156377c4be850109921a6443986b90aa601dc4f686e110c6463c42f89e1265e48342e0485f90e6213c42f8ddb874e075c66f49ed8b0e162c99789e092fb1a64439852312fa27b4933852110d2266c2dc846f285a27848ad961d124127b6439803d008214844f68ddb1335377e28b88729bb71ab49104dd9a41a261a4edc93f06122462055c0ab10e51e5e01f80410f2e37644ed4797807e01043cb8dd98d624b4a6eac6b9007a010434b92ed10de206c370916b0992125c2378dd18a2e26623cbc797000248344b3807700f217046e889f88f2f00044398075007e010403b85872aa6259c4ed89fd0f2e27e422989250612251c97b88fd064e0c3482b4797808200fcaa989db13fa0a64439851d13022494184913b128d000643980010156161c01f90c51baa1e5c6ec803f218a1eb23cbc8730b0e005c00a801900361e5c2c985231312376630491f68f2f1e5c4394dd58156161c01f90c50e4e00ec02094430f5a14844bf899f13f24cbc501c58d13ed25fe2c385930b16269c99793e48f5b27142c989bc800321cc3d680008f5f263429189c88f5b00ec020944311f51e5e2918980800321cc00080ab898a145c4e44001807e01dc03c90c50b8221cc00089e50a2e2712000c03f1ffe00f47c3803b1e1a1c7443991fb10e6187435c840904b61a5c2fd896527e6452c43780d503fa0a2c40d87af0f5a1b8c3cb91b7000202aa4b2c69705960b24aad4873a4d221cc906896512ee376c515871d007e4314501869900ee01e42e08a21145628c46eb803d007e3e1c7ff93f310de206c4bf8dd892cb49a49068a2100ee21cc03c8dd50d5617045158dd712ca0b0c515807500ee24e4193830d20bd))) (q (q (ReplayFast.packedGroup 6 0x21a4933457f8b7a434450f86030da655944a688af069e0d54830426180e601a400a8001018e00fc22582610afe395472c8f211fea17f4133826913a258ac422457f807a3e0c36982c920ae1b4c165907321a200ec1b888bd1e1205d47ed42618bfa1b4c381869f0e26112c2fe862d07ea01cc034825f002a0004063801900ee21c443487f7104a1934324858704c210dc6f283a72c5615fc12e81eb1e4d098622585fd0002006403b826104ca58ac0f48e6a892717cc211425f80621b4c2de8a2100d2264c12f886f103643440188a310d3e00f402089d50a3e26d4a5c893914560c3435f8dd70dc5097e01885bd1442434451886d30d3e3494461406980620004a7188ed00d2256411090d114621b4c1a582ad0b7a28842fd88c30e464fc2034c0310b7a538c51090d1146217ec369869f000223b4310825f00d227c4249897724ce114ca964069806216f4a718a21000223b431086d300ea01cc03b807900d228ac1aa822b294224e43088e7d1409097e142803b007e097a400c5fb0f770d94ab247118d921eea369c6d300621cbc48846d38b7a241400088c90062244400c807700f21b4c36681eb120624242df925911e11aae23285068b7b1aac4af83550b7a1c444af83471002212c00088e512a227f457391bd1335212e018800100ea01cc03b8079061a1afc6e788db128e0d9490789f70e5a2812400cdcf12491c8e43490df10d60cd22dec5530062000403b80790e4616f447647ad8062000447685870b16569c46f47238e2243440188723146225642ff88332ac91c8e2a9807700f216f630582a124021cb42de471192be0d1c8688001007600fc48788c911e21aac4ec884b11e62b9c3e789cf10ea4892355d0d113851a8e000801900ee07a4ad3426d844209b2312c5551405175e0ee862488c311847a3842f1e8915562c9858b14110d5e38385d680d300f402087010d224b7a018c5550cbe00c43d6890906c21854a50822b12a201a41a488b480d31c8c2aa865f00620d8430a94a1045625441b486ab13fa01a450c85f90bd2087cad282850f5a242431587af10ae1adc36087cb25f22832018c55500620d5c30a8dc8806315543d686a300620a1438846a38d7201a4391894d120a1ebc1a488ae8063155435586b90f5a1c8c01883610d46336c47e87af069222a2351c07700d201e42aa86ab0db6170435c87230c5600f434c85f90b264fe4325943506d2212447987e50d4615623d6c6af0aab15543918031007e24d41b58ff68aab00c4391803d0082155414295a5068e0d541ae8955121e1eb43d78a270d8652e44d8472982de3ee22aac8010e4618ac018803d007e1554487899f063a24d44aa82eb04420d1ca1f4555900200c40348a1f0e46000400c807712d628042fc8555043e08844aa8355294207a449a85d922c621fc8c788252ac61e5c50985872b2d15560188069143e20044b58a010bf200f4020872910c621143cb85551efe0b2c164906906de4152394c03100d2287c400896b140217e4391862b007a00fc0208f6d2b4a5a4c16583550c96255442283690e5120060188a27006201a450f8723110e280440093f8910f01a40188a1f0e4600fc02086110d6615a42b2890f0d2a161c9a8893490c700c43919673126920061b589348f5f0ab49b84069807600fc426803106c2182c3d78069144d1ebe018803b007e1eb442589548f5b1ae41a3872300624dc4156835d121d1c8e018800121a223a2388c3612b491a8e16288008cbf1a8c999450d8696102a249c03b007e08ac1aa946288170da4286425f86aa093a018c25f10d216e401880010926102c46b44938926000428b88d48927097c43485b922c6145c48e425f808200f412f8711258e4fcc34b8493297200c44b14493807e25c486289fc84bf0104391825f10e24bb4933897513b21acc4fe425f8e2200ec24984530e463c240209093081a00fc7fd8ec10c3a197c2fd87050002209441f86490c9a161c2aa955313fa236c12f86f28e47124c388861d0cbe146c000803d008252e43d7465f88a617ec43f887b104a1cf43268719050a0d1cad2449380621c9c01e804109261c8ca5c8960892700c400088d70e221a5c9f988690b72102e8b189208157114c8544031806202ac249840b0156124c018850912f502ae01886a70d62197c284848112e202ac4b3465f806225e4205c03b008210844bd40318e2200c4205869527e5102e01887110bf6102c29093f30d2e1a744e4896b1379102e249803d0082499c38c86970d3e0d1c4d588f9111a582a018c71110d216e401886950cbe1a7c24991430f5a0da44688941133e23e2018c0310d62218a018c03110d216e420584930f5a458c468891a8f5b0004469852111a9102e43485b910e2209441387110bf6187438280010d6a1a9c46488fd1212164ca0286f30c961924205825f16cd00c629488f7119e1ac448c886f103621c441287110bf618743228001006223544e4888711ea1eb435c849d0c96192437086e3050e0a2422889298276123a48cc8f7119e1ac448c88690b7221bc40d87110002458c46d956f11c924662908523119e1ac433d867511ee21c48c7891b09c22464b5184bd074e24bc49296811251233e43485b90002124c46748f590d216e400088f491ef21a42dc8001007a0104a5c88cf919e23d646a899911a3) (ReplayFast.packedGroup 6 0x28548b1892692cb259c34e896513e9259e41383ff0bf600e400280370aba27d430788f311ba4444863863d12022854455834f124e0daca9349658d3e431c48049638c8a257c14a85fb006600e41fb84150fe21fcc406887124ce198c34f8507194e24024afca070bf6258c903895e92c70d34455495f92be58bc46e496187ee1c648a6841492bf2b9c493493b8016000c06892f1016d1efe09682fb0f7d0006000893a8edb00043b6495d8002367a4acc00115b525560008b088cbb000432e494b8002252a429c00110a52546000941c834f00040d3494d8002564a4a3c0012a61250e000953489b3000426c494180024fda49fc00128b524f600093fe927300049a4493580024db2497c001262524ae0009354924b000499f49218002494a14bc001052d247600091b09087000442142a580020a9248dc00122bd24660009152922b00048b249118002453a487c001221924260009100805f000401740878002021a482cb1b06d60da45fa48c38d1a5ae4002485b882e230c42d49038bfe1a64963961d22b923f6386960c823704b408d48d5806e23522e6c5fd0b9900ee1f0803a80cf034c03348fb856e454240ac703102923e62fc95b491ef14a48e948f58e0e573a24dc0470935234634e88d091e71c3c96848f18d3e4dba476c69f1a4923a634b8c948e370d9438d483381de20ca220c3d30881098615b826080370fa400d48e58c3a3222470c6b525ad237e35a92cc85db1ad417642f38d6a0bca177c6b505dd236e15083552aed235e35a929291ab0ab4b0048d38e06502224dc1b30935234638192f2919f0394a9c48cd8e0648da464c69f2be1230e34d9424917b1a6c99548b58d32501a457c6b926d122a634d9566911b00e4a6a48878bfa5712439c00107e208648d9486ba99614bcae44863825203b4256800f291100ee295803a909b0d34915432f8e7a1f1c15693f10b920cba425d13524cd109e00083a308e645948a980ad084d1fae09c81370dc9092e06c82630fd659da11dc24b047610e2419c17129551fae13181f70ee50bc635a82f08b4b1694895473b812253f21d7c00121c90786023873b03c1003e3ae87eb016e003c1d747ad82660b241894397870a0f4c1cb47a58066032c39c472388de1b448fa47118e1e0adca2846e780fe01f42df46d38002190436b83c50b0a42ec5e281e722be494c09284c68d47034c4ff462590361ee435f830d082e0c0c2c395a28b7b07e417e8315862a16eea5b81208aff099c132901a8acf3cc479482631e7d159636886a71b511556147931b04f2449ca9b44619ef205d47804269804e00ac0b342618d6a0d64176425f825e04b482c41eb8c2e08b4056825280f302640b3407780021a143488c992cd200ba039c037268d01a635a82bb05e50106097811c807f1f343e7873f10ea141c2e38718807b000404384d904321be201dc135094a135c8f088548063000402691e8803712d4402802b079500660b794be802b0beca544001802a000415486b506ba582a000c031002a000449c835d0035000601e806900e61a742ff8031000200644768833044250ac1a688c2803300641a3801b802a1ad4b058685007600fc39985d90bd2095a00cc03d00e601a4913886921be006c437881b00f20c2c03b8001003207a434e8ae70d7e1eb4371401b803600044728ae7125d00f601e8069258e01ca01ec01504be245400d89510d7e0004466803112b201e41858077003207a403480730d3a150c38186b5007a0104438886f231e206c8e5957108c60a54ad385870dce132424b4079802a00fc439407384be005402080730d66251a03ac697229501ce00a8031000201d4039803d0076006401f804100ee01e413086b3140a0d740f581e9124a0bac426828506ca0c2c18e957313f2569c310871113ed098600a800100821acc46d425f933e0052034c06903d707ac00a4069802a434402086b300d20a8450f4069802a01a414281eb86ba5692034d0d11402191403b807900361704868800111d218840188a31002a006403b899f12aa07a449a822106ca569c3d28a128037338400a401784c23d5a00ac25f0da64344000803d007e005c396826903d601a400a88e911be17ec00d88e50d763e1c4b28ffe83d700fc02085672ada159200ac269003201dc000825f0e5a07ac130801484d3097c39685bd00ee01e413485ba84c3422c135902680d3097c39680170b7a189400d8a0d0b1227f200dd30d04bd005600a8073000201a40638f41003201dc000825f0e5a07ac00a807300d2031c369803d007e3cac7918f1104c60b2c1648f331e760dbc79b40178b7a005c13089f904be161c3518555261a286200bc5bd21a2287c13089f90bfe006400a801700d2006c4c4825f00ee01e439683c90b7628242309295134d1186369869f007a00fc43383ad105e3e047fc873d05961c52130c2610b7a25b401f90c484c3097c39682610b7a097c3968269807e010403b807912d618442df856484c301a413089850b7a261c03c80770b7626042c488fa84c300042de826111c2112c03c806904be006c39683c91b26000400a807300d2031c7a8426184c210cc039807900d2097c00a8001018e00ec00d80410e5a0f24230840f085e3b7a130c07300d2005400080c71ea209842de90d1143e180c369869f0e0615fc1348ec12c56)) (q (ReplayFast.packedGroup 6 0x25ac5378a21ad660b5cb3549f58a2e262a369ca7b0da625b2479c6c314d51b4e53d8369146a225c342867d0da629dc18e86fb09fa13fa369ca2114f229ec1b48a3514da29ec15b86d313ea566c2918a688da71a5c44b86910d0a148c933852114d221c44378a6b0da6463c40d88f314e5288653d8369146a0d7c4b5967f14dd25ae4b58a7a943f1a148754a1d85b6441a479c61b0b1a4fd2000c00111e5285e48c91449423089c5084a15855e186c509c58d093d28462a586110be9283686f85b9055e0d9c89b4a09a602458a3efc0cb10c50ec61c287d90fbe4e7c1d84a0787c2381a04ec099013a09fa502c05107d636ca2d3c5a7010d280e20d937a940304e48e249ff8e06584a4fec51f18ed27ee2918c6889ff13fc14b923893f3148461349af8c8226ba4fbc1bd03d927d65338aa306ce29f24f8c36514f527b67e3852f1f65279615682af1711277e55c8521158d27765a6852116ad276e014811693b35a646bf49d5aa52125a4e7c6c50d821b0c60c49b5855a26d24e4c9c116a9271e2898c9082a306940a849c581c6021a4e1d6c302cd27062898b5e937f0384071837e937b18c40c8818b01c2021a4dac2ab17d926c6027820f010d26be06292809357040c34992b302cd26a6310861f0c362d024d3c18306f9268eb2f85170a362eb24cfc9791fad266e5b2844b167926662298449155d265e56c8a9908962aa24c9c36b146d262e5698a8306ce29b24c4c6850679261e36890d8930b3ee47e386471f95260e0628058930310f447b497f980e0d9c688497b98620d9c6cb49778da225da4bcc52f0a5a429a4bbd5ed0ded25d64ba8c9d18720d945b5497592ea2c9c1b58bec92eb0da41b38b1492e7316c28b8c5886071b1418149718a2633524b7cbc9176a23fe2898bbc91ef475c47b401d803a0b9c0b348f791fe23dc6b5496d94de25ae28b8a6c92cb2594648496997f20aac5cb49678da22fa24b2c5131909258e1d7837e92bf1a7c1a58ca8929f0d243d741b1834a06a44ae41af836206bc4a7895d09fa19724a7c1b1035e2574a2e493f84420da4199449f8d7a20c440d93270ade127c370492d82ee3bc2486c2bf02c60cfa2acc6990fca206c2ac86e303820c2c1764907861a1afc372490183d2083410786f88f6f1edc256857291f7085410d82f091cf17f42298d7091c70ab46e648ddad7a1252465c5131b0522ce27284e1098922ae17180548f3f1e7c1b3836b1601222e06781fd04ce1eae14591050f55216611387d28ee70bb415c81e8874b0bec0d091c302350cbe1a5832e812b177c2f38419012a53f2006c35311f5002e0fb87730eb602d4005800d0749213e26c95b2909b0bec090458582321302141c6cf06160c94191830303ae16142c0828304f6038c4844337855e056419b483d8d9e169c465482b8ce20cc23acc13b0e8d057e0af875890530564426482387ee448c93346078c0e1962410c52d208515de2bb90f28feb06a40d280868fe31c1c78f47b5873a044c0174743806600dc01c80351ec63b8c20d8f5e8c1b1b3437d46018b56166a2fbc4eb0a7d157614292388ab70a148a5417d82fa12ae0d6835b89ea14fa169c5ab240505f6169817d13f60d6c4d49295145226a48688a250a8a188c938896f0c0612ac3f887f30b7221c48ad89c7101a180c38183f724ce1d0c38c86630d3e0cac2838907194e253a1adc35b1316271c29094e314510d6e28f89c685a74344169860106b628944af88290fea12ae25589c686b70b4c0be85f706b512ae019803926850d6e868893306b61a844869311151226bc4558a2e86b713d43008039006e157441587b506b6208440f86ff0b0e207447390ef145e48cc255435b806e00d4185831d0c1a2432169c17d21a2156c2fb89731266208c8778a2f2d1228742c485f906b6208440f884f0d8220ac3da88270e0a1514169890d262212ae45589ae85a70e9c01b80350d420aac41e82d309560c2c4d784eb10b1208e411930d145d208e473888b006e22ac4d784eb262224343508933104624fc50e48ab8a422732306c2ab05a517de01b8039142d156e4b7817d21a228942ff895f0fca21bc410881f0ab6241c2fb88e3125a20742c396ab132d17deb4488b311da28622add0d1144a17fc4af87e510de489c8688a25258a253c1a688b286b700dc01c85890ab505f64e088ab11ba28440be835b21b60a521adc8dd14220d24357890082fb00cc01a860d0b92171c1ad829502b205f43c1880d21be141c338833486b718342fb88dd14220d6ca24460d92c6198c46e8a11006600e44b2896907ee10543f8880d0a0e5a6c0a982952b42240435089f50c1a44bc4ef85130a2e14544d18a152446260a4b2c8dd1422184c287896513ea1a841af890092cb00cc01c896492c723745088033006e00e401a896302fa1e1441387f30aba4d0c4fa89690c26143c4b2c3a3218a0924783496382a6056486b8294924f184411583592b42074c863941685ab1a7c15682d491bb23744c18927142a4a544d1851f1381258640d916a924f270446e8523130523760198039124e23744b4860312c2270246ec8dd2c7a281a493c9271155257e01b80390d3a1572493c34f069a2404962829491bb23744b489631381237632288dd12be0a5246ec039000a1c3c49393d911b9249e4b2887f07fe00e400291450c7a) (q (ReplayFast.packedGroup 6 0x37406a8eee80cf019c3c543cb887e0fa41e546258c4a1f22461c6791185099670a8e13089a2e8c6778cfd1a2e344c23282649c27384c8278fa305fa406270acc411876327c61f4e139c263e6417c8f8e9c270bec180900a9c1b0bec180900c805b00b41e44e098bc25a72703c105122100b62a7802c833b12b4078819c880b16fc2db82152bc90f2e31e8443087e10141e54df7808a37da6ebc0d91bad3816396863f2501373e6e78dd69c0704acb1381989c0303bca594dcf81ba373a6ffc20503fa080c4448fee9bfb22246fc4dfb8aa21a4a444c88903f537e60ff82071fd137de02480471f1937c6027820b010d37bea7a935d1dcd37ae099813520b516562ca83989bab19146ea8d879b0e13126f4ce811cfe1a4a4e2c04b1389379e0e7831905d537966f290ab07b242726f2c3e307aa428a6f1c211042e0baa6f0cde101a6036c77a4de19dda035c7e74ddf92364382328c6511e36032c7764dd98096037c0434dd7a6be4d6c7974d878b1a361a6eaca310b2632ea030c13100c1194606980cd1db9193e1f885008b8719442e1864e9b7317ec34b8db89ba317742f78424966b489c34e9360862f080c18b4b338c76573218bc13327960c5a04dc233013609f24cdc6451666266c59a4dcf819e3c726e6c05107ce021a6e4c0f1290136ce09881989b53033c06a8eda814f029ca7a4141828253ba6cfcf8719c23ec205ac2670169364e07887be9ae3184435290cc992b47dc14c8058802b005464a4d258a36268e2898ad292df268c4b74ce18a02127466dc85526964e3265ec3e9096a050c280411f80721f5a00acec51daa047c386867f0bde179433b85290a5623dc766843d088635140a6848308fe01440708185274638347568dff010e00f47548e1f07b607cc74080450252037439c876f002a0ebc747411f9d8a1c2c294811f1daa1444204849d0a563b3425a847f1d723ab421787e88d1359f4680445786ea090c176411f99b61a2433f8529098e130476a845712b20a6c2948ed50d1219fc2608457023e0d1c1bc8cdb0d1219fc26084c712b20d1c2f885dd0426094208fc6890cfe13042948ed508ae047c75444578bde1774385851108fe4b9208fcec50d1219fc26084c7197a336c24e870d0be217942ee870f12b207cc08f8ed51c3e3a840c18483008a0dcc6f7827f1c1a196474080d10866099c5908b43006a04a40768b4906ce115a65ecea91d8a17bc2f2843d07761a2433f8c990886038466d808722e606140c18cbd098207cc24e8ce1023f3b5470f8e331d42011407883731d020dc423f848301ba3a3c7568dff05f604b41ed811e99c31c343878e1f1c660cb45fc830105f639d41068e8e997b32f47544cdb8d1219fc09f814d098132f63878517194e2fac1b58b24994f0d9c1b48b12992b3b142978e489913176c2f58422886310c4a8393d708811d4e06b87390e921d5c3a994f5089202a25ebc52b215907ee5eb81fb040a07dc80741fb97ae40040fd902a97af07e4103820320092f1680881f7205902d60cc91c701691ff63fe8a8e9683081caea4b1b92b20fc49564b0984ea2c0610581e895b7037c1148878950f04a417d8015296e0c4a51dd2fb005d115e22b811e94632864229844d19790c4636b84c2860b0c44182812f0dc909962a2858d10b5002e132800a90c710d443145bd825a16f2517cd0918da2cf438d8c0694570f5421788628fbf10d43ef4a25a1523c2c207909694433cd4218903a928f10cc2178f4c913707fc1018fea8e531ca477c488186122bda3aacaad103a28ea16fc517156d0b6615b82d9151e0b7ca118a8a85bf0adc3aa8a8505be2a3416c8a8f013a1a14a0f8bd7264a29f454385d92d3e1ccc5484755856e0b644408a8e85bf0adc16c865f151d0b6615b8a6505b22a44362889b013a0b7c43485b92bf6450451b862914fe251c8b942df94420adc3aa8a850d2219f428492c7150e43141d182de94430adc53e82b70eaa2a143428a1f25da2a3250fc31d18dd27d61cd802e93170b6c1bd4755856e1d5416cca1f146e0adc532809d0572581c31b829503e24bba04ec2b705b2299404e8a3706d6289454844ff83ba23a204ec2d9056e027454086850e5e2a44290898a813b0adc16c8a2b05b20adc27f8a8d14422a3c34b89f5151617ec5178a6511360ae415d8685035a28c404e965b05292a2643793f2813b18ec956894d018202740c64a31850a2a2414a8a3125592a26b2b88491b6d28c60d6894d077a5b0c091829694430adc16c835f144253145424a21856e0b645104a2f856e0b6427f8a8d13ea2a2c44d8587145e0fc45188a8f06be28ac27682972abd28c62648a650d7e1a5c370885d0e7a4fca517c2b705b21e4c515ca85144349843aa44ff856e0b6418e889b0d0a19f437c86a907e213fc5428a2124820a5a510d0ef15220dfc0d281a91362580c28e8a7e93eb0b6415b868514ca1cac548836b146e28844fa8a84945316dc1f591252b09289e51e8513147d0b6616c8a258d0a1cba369ca3f1482144c51e42d98da60d9c16c8adf06ca293415b962f156a14544c542d98da60d9c0d6835d06ca29345128aa30d221a3c342868b044e185c147825105b20dda512c6d306ce0d9452681ad06ba1024348868f0d0a1a2c147837705b21554a75824e92d70c741bd46d394f60da451a86d314ea) (ReplayFast.packedGroup 6 0x11fc9da85d903e253f48c3850f0a660dcc1ba824308ae4c3439688b51e42005c5768ba7172a487a299cf1f261a064c96a872d130a3a2445a8f210a66005c0b88aec8a674c3439688b51e42005c6a5853317962bb200bc017274103fe39680ff0a7a43ec31e88dd24d914f603080e30a7a2cfe9348e1f2c4114f698680e301fe050c85b959907da06b428040ff80c203fc0738b3f01c503fe32280ff0e5a4c3476e8e8481ff03fc39686450a7a038c03080e5167f050c981812681ff038c0a1870d0d9a49ac09385e30d4e03fa29ec53d1d0d251e0ee94da91bb43e46d740e380c2038c32ad2691732063a1e5c4812b71038e745840924d2018439684c90c8a35b446e841b0a6a0f2c1e6872f261a42dc0c886750d0a1adc76e8e27274617a41d092df0e3a07bc32a824506ea0bbc071426599360d245e340e384ca038c45ac9471b31038e79093a1002e352c07146559d1203947778f091d7e0c2c1b894df0382195445a8d4b002e2cfa32acd2b1a2e303468f865516893c862628d0f193e342275fc37903f63afc124835d0c8e39fc1324f09928e3bba46ec72f261a19d434188dd035a4e8a777cde51ea242747d59041019e218a709c0d101ba3cd2005ce1300153a2e03094eb031e01845188d6da4d22e66a7192d4946303949bd81908da70d5496e44618a1214f2030c0611d7242da06bc0d501ae4102071c5891a3d0186934930d0c8a0184a71846106fa0dec745922d029e53bc07144618e5e1a0c33a80611f7e4c340a681ad0a02144446e40c988c23f52030d4e324d24c3432286d31d16038c70f95f3031e48b403e80c9050226fc7448ec11caa14a465d82c300c1038e934930d031606340a18127004603ac06380c90502038c2948e891d8252cc72a46d3a16e176439786830cea1cb41e69269261a13240a6837306e206b4280864f1d2e3a2471383ed11ba461c0f785110da605bc4c2818103060d7c744872f0d6e49a43968f091ada28c41648b989d833bbc72a497da43225f47608f5a9e3f1cbc85b868526713c266f28fab1e123e0c84e87df1ea11d563aa8a689e3b17ec2fe8aa09b5307fc0fc8fe28ca336a43284ee582f205dc7724f1b886a3d3a788cfc91f0a05bc7854f07842e32ea77ac35506f93bbe74b81751d113a2e39683f122623a2a776d4a71ed93b8e771837a9dd705d477c4ee782ca0af40174ee3848a0dfa76fc9971d8537fe7ef8f0b215237fc7c24edd87e216fc10a95149db7191c8494ecf9d5a3aaa0e2c1c51ff93b360b481771f813ad630b823f0be939ee75a9046941f39544c28a0f02d239ea6d4c0d91b51109630b842508fe108a764c16f02e23c02762c61704a93b060ba8eea80c73c347c38fe100c63f2a75fd05f208e42ac85190991f6204b406e888c9d73525c9d54eb79f623e543238faa9d6b401c2b6903a9baf191c8454dcf9bae373a759c859270e094a005d0412046415c7d5800b1ea13ac67f18f67203a40447c98eaf85922a1a005c0cf025a002a756c30105fa414a755cfa71f260be47ce4ea7863a0bb2751c2ed022d3a767ef907902da3f2274cc48910713a5e77c8f0d0c8e3c22749c07100da1402747c68502093a267448f6c9d171cb4941837e9d133e1c3238f829d0f4ed4742d0a9208a191c8584e7fad26411a73ec997215100f6071803c9cf73db43238f869cf33f6c7c181691f8d39de73a8fd29cc73e147ef81691f91283e4c28e5502d23e0a2bfca0f1ed9159e2bf85671cc640ca73acf6d02d23ee272ad0ff1fa5322672a848108f211fc64486929cab230c72a4e718a86234a736c12d1c91124e2f084928143100c0504e6b826622324fbd0f313ee0bc2369caed0da52e5663e834f1729107e2ed85eb083d27d648c89f5071d28eea34890d1475369e2f68da69cc709ac8014e078d1e1a347034e6192860bba727d469005d392617e800a9bff05d44cb4de187aa0f8c81c4dd59bc237fc7f28201205532ee0a78326979713142268d0102b231ca5cacc7d17960d345ca4bf786920d3c5fb4a318c8a37545188e491975389e04293b28a6731f46c385fb0a661c6241cc83905ba393a10cc2191389385652c8add06962a1252fcaf9151a0d2c52f457f8afe159a683c20b13ed095e2ed85ed04ad335e358854b090e39842b44265a49638541328b611b1a324c4008bbe8da7265c3698e27207d32ee65d8d071976112c66b4e61829203e49c488389cbb548c0584e598bbe4ba272bc5d92c492bb63228aec932f19144cb8999089a2a4a576d47f15d90f361f483cc9cab11ec2104e4f829249e2726c72d0c7e591a212c61708492e9e5e58ba69c9317e434c94032899390630e8e989c771ac49e24b0d961a114c58a4c0d898a11346064e33986e11346074bcd9f2e41241809008979719145e68593179538be01481f0946328c42624e2b86ca4f8a1c7c02f122a0e3a6b6cdd51336414481582671e6d352e6c385930b1a352c2898d6c9c53540c35881d49c4f420413190209c4736cc70bd121276d37ee70b8dfb1eea0b247f84e1f828653ba70ec1332945385e6fd82c7058a3d826ddcf6920520b247f34da58bf628e46fe4c7d98fa36ec6d24a0f8262283a6fec69f232537ee7f68f6f0596412a689c3f122fd2e8ea81938b1bf52e6e6898ba2973319145cd844d173137866ff8dfc9a2703646f04ba39bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ad45588a7f061229a21e5c18b0c8a017c25b80a108fe0b5e1bf939326fa0b8416b84450bba49521d8c08f10d50e667758f6c838b14bc0cd405f8142017c06cc3610a21017e27280a1093a102402f8483197a11fc74580d9030a22d43f4807281b3071472a4073a13a428c323903a80bf3adc022840909ca028424e83b10836120427184e709063a2401a812910aa338474587710eea1dbc3b287dd1a2e0b0c039837111120f2c124805f1d5e0e6406e8e7e80e7028420d8e8b09063a2401a846f093a39540e28a0f00e612cc04980d905ea0f2c1028ed887633adc02284e50142127474b80330902138c273847f09060ec4744812910aa035c74587710eea1dbc3b28d1705860f2c1b888888797375c39c43b19d123b0467042f589023b741e541fb8402081c0fd82f51fc907166f28e89026200d420481c508363a2c3c890411ac2411c81d80db0a5e0ec4add4791881203643c890ab214614bc21792b48f231024102864729aa42720e2cde51d1204c401a8e9717363b043fd81c52082358429787908ff742ac851852f0ff507161028647038a4272039d041208e036c1f180731bcf09247f54dd7aa260f7c8554dd1a3ce10fa257c4af00592c7e5898517163d369e76a8e989b434cb42db820f22b1367e066819a90d7036c4354a0b8d76282a68fc67d1a3d2cd60b18ee693cb17fc59a496993ca25a26ccc6331ea52136095884c9adb17ec7db47a580861e923d6c1ff0f59345e09493ce9913178c6d34bdb840637e25ccc35d1bcd02562f78094928318cc93648c3844e2f6a004c0370011194630d8da086731c3c4a040b59bae420a050c0a1016a0dc41718055012e062a088c16b1cf902d605083710c8a0284271846f016a012c0a78e852726086c4608dd9010e02fc6ff4067abd22bb47868fe11f0e019c89c40b581420dc405a818d031e024c07d8eee816b57a405a4101831e561c07d802e816b19448448f0b1f0a3f7c8228f55026202d2050c0a10672121c1bf8101030a53ac20488c309660442080c101118612dc0c848c3867219562448ed51da620e219cc4e309ce0284080833901ca3e1482e8e85026626c432a818504921efa32ad089204a0be482282632152037423a8f5504f239247d784b5116a2c3a19cc1011fbe0ce46b641c58092460a0ccc1991f0a071482e433981b2036c81e40a1814212242438a251daa3b4c41c84b3096e0442050c10109ce138c272837f014236647c28f1108ea33840c28fae814304041bf929509ca138c273846f118202840c28f110c8a345c75a8e430c8e22142db8d9e81431914080837f035210841cd8dd1277a230c27284e309ce0284765804d096e12d409280870672322432a8b9912860b0410e4ecb820206426ccd0a91e22265a23ac43f096a06421acc475098d0406080818306fd0b764d8827a82030b74273810101ea3664885410182020b7404984e509c6139c237864506fe0604b1c80e5110a092446083552c5e16dc0b380291d960b9a080c2dd0126139c08080f506b2442a080c4e305ba024c27381010302039494a824906aa09a40b382e703e63abc78d8f55208a0a2c8444f1b916a3c241e4863b26353abe7c18ffb20ae420c7578faa9e13113478d410185ba040412482f11f0a3d5482e8ffd215242cc21982c917410b7616e842b1eaa4174822908904060a2e133828a85bb4a5416e475f84d20f2216ec4e309ce1d7c243837f0302442c16e80f506a609a451281111daa545c1e4475f9e12060424e875e9e3710cc4ba8f428ebf3c5c7aa843321510a2e06780b90ebe0a2a78bcf0b1f0a3d548da8fae9e1f40d47ca82fb20593c26af48eb49ddf0d540b34dd59dba1c2c1af89aa911322246ea4ee1896e063a76ec70f26290cee387833a833336cc0cc81371ee10cee19d876d0d25000e001929c9db73b6c28e851716753b6e5af851516913afe42a876f0f1236ca75aceb51d7e2ad428b8aa69d7f145428e8ad2816b022c05a4eb595be2aa42918ac69d17426476d90369d0f0bec17c8f909c8740b47b690351c863e52711c6a70df137861ff959908791e466f087909b5f4decaf44d9981260d661ac81669adb3e147ef8e631c463f226b0d0411a9710bc81d47bf9f0a41748228faf21123f247fe80ef05921efa69fc6810cfe3ad2692c3ff2a45347e345868f1071345e7c1908320ae390c7d548c18d624fa244cc8c111260c2444c4c518b8216dc03e820f27a2031a5bdc90516f632cc1b28c5096f724145bd4ccfad222b14569851f1569317e69f8d61239e363a606d143228e1e5a5e5c54f0a9a17ac2f18c5e974f33746678521198517862ec85e104f507460e88e3a9733185c21093bd270a094a5cad46f031111ee26a818886730e6c23d82bd057e0ce4050802e85bf0b7c56f8d2515890b7e4ef8d2505bd2cfe5368309150528c609b812b1f35237636187ae8cab013c0de89f48a7b2434ad081168a673c3c770816f1e2d143e01281bb10f105ae7ef8f0b02d63f2200bd4e3002e14cca3786550a66005c241848728de35b42878a308a67005c24384830e5a0f340a494e5144a04468548faf2142425c21781108a1f566485b40ff87e256142db40e39e36426a030c31d0701005ea71806101c62cfc071926900c24b5432280ff0e5a0f340a184c9030214d4093930d216e3c7c014802301fa) (ReplayFast.packedGroup 6 0x252c06293a307da12847984f4d8d5a4cda798cf310989277647b8f4d06e658c41a3865f13ba060c21f83e91c4609a4a6b49ddac2e0b7c79189851e5205644ee80a1814235a27a6c37911ee1e440a68f3a9e8f1ad417786850df13d1634891fc9e7f3cfc63d8f418a4a31b279fc97f1952149460a4f3b89f22472039d3a307d222d46768d0b1d6e12b40394e6da06a3e9c7a190531cda407279bc91b071d3cce2508f319baa37e44ba859321152f6e4ba906483f72f6c0fd8fef03fa40aa6c3c4c51b0e4c8a797c5fb26993ca66b58159193902d605a90349b2742247d7905d208a364c7e44f2783f2080c8034a11854255024c7c3eb297a26c20fdc20503f516be2e281d11b990e0e1c185ae92f32844113898e870725e41c145af92f23f722d6c5af0b5a021a775c08f23111dee2ef85e70cad0fbe1f789b08de300549e646eb8de21bac34943838a563f6a085c1350215097e077877b2b8d046e17d811a814f022c0534057a8363b1c7938f291e5e0594775946f223e0e0c16f92c525be25bc883867d069e097c1c6907520e2015c8354f2fa2de4b3a796c22b16513cae387828f24fa0ddc1278e591cae28440dc4f299d3a0b7a793cec72c2e0b7c88f834d20f13c8e6568d9c9e4327745b54e1581da1f4246bc59311ad277e4ef8ade84cb38541328e15069a0d3c5c74f1f869a028278dc30918453c5e62d8cdd06122ff2430cc9316c221846174f0d8d7a3522784cd9b1b2a36842c48d8c9e0702741774eefa3360d345f98b2b06d632c2775d469121a00ba773c4db12c91a0e34184909333265c4cc4e839fbe05e47854bf79fbe05dc7c24aff97aa2b0217fc2ff17ee3a0c1b48afe9db32db45cb834d17c53a0e5fb8b7e99cf4b8c52e8af506962a2a5ffc231232d09f635486852191079e0f3827c8fa708343e94a8f98ca2ffc673499b951e266c57c4a318d321b8a471d4b101263a0a350c6c30d8a3052339c6a10ce50c8638488e284bf28c412f8f8885af0c8416b4ecf92ba1bda765c229005d3b1e7ef852d21593abe102918090d721ac64d4e978bbe179c32c4e8b9d8e54aa742c5ed0d1e1db41a24e7d96fa46ec65a4e6b83d627d2440ca191516220453a4e49815a27d259fcb3f159d390e1848a6c9bff3dec7e1816f1e0537e66c78c93061230ba4cdd61915f9122664e8bc91872365c4cd8b6a85bb0a8424482dc90d721ac6d14dd79936327414a8bed1206324a4ccc999153937566ce8c97061230ca6d4cadf1b4f29bc1848a849ac318bc6b04da1986e36545048b689b3330dc1868bc69ac326fcadb456d9f523ec42b68f9299cb18d4b2742dd844e5a5c31a82dc997b42847aa84351e2d2c366c096611b0926fe1f8865a88430fb4210499b861a1c6a435c309186d0c7e304831e8fbf0abc61947918096014421f45ef9fae14bc841458199162d645738c26891318d405e931a887b31d46078861168d10a664d8b6910c230da201c6092bfd0f2e6cc85df242d0c7e214865885eb489c2ff88f510e10b5e18f8086851b099c1464219980e06662918c2280c7322c1b38c2680bf017c031864506de0dcc733854b0a9a1914723952b1d8614bc6c3411184420d5a07fc97f18d9018e1b08062807b012c01e40d98806031a050c5fb0815019e17d8f7280c7017c03184e509ce138c1b9836f0c8a374410c89c5048a4cbc10880670a2242cc85880d91b0e1224ac1406780c6017c27184e706e6374410c932f01860914272846f07fe3ae421e84b50966062c033847f0bde0bd2031c05f06e60dbc0318245033226fc02584e309ce0a5c06380990a220442031c4e300be0dbc1b98199252a26fc0258409050a0d1c27284e7052e37c410c88e525aa031c91692651d72026425b858100c6120c050406380c631f46c38aed01fe14bc90c419989c6017c1b9818f00be050c026891c81ff17eca96940e80cf4994204818f00ce03d4885835300f10366af48f0b1fbe034c0cc40a1896e369a02fc05f1c5a1914050805f08fe19e42ed854d09ca03fa02fc6450142017c27280d908fe12043c883cb05ae0dc4241846f029a060c0c081a907e226c413c800b10d612cc21f899b0fbd21ae4d882791932131c0438ce503e63ac44358ecf16191e4616b837101b20284241847f08de1394240814d00be0fc432287910e5a1b5c76e8183030206a426388851362339413c800b1e122cf4435cf13173640b4435840585923faa06cc0a108fe1394240805f07e2191406c86d70f22101206cc05f07e20b5c0a681a9014211bc64c8087042a32f406c819100be0fc4050847f09ca19148628da11ac2024411f8c509ac3191424981eb18a132f602f83f105ae05340d4846f1932021c10a81f3252a0dc40508cbd01b1266e5cd899a997b0fc40a689b1030a09e42728cbd090611fc3228409218a3684444c8b511122e6c59ecb3b1692145c59e4b9ba47e098c1338f2c911340b48208f6d207640dc7098e6a8fbf41047ca8ef91eda40ec79a83d50fbd21ae8168da90ff740b47ca8f6d150e40d23f4cf7d1e0a05bc7e247298e523db21e5d37b00fa0934124856926590b5e16b805f07e20284272847f090219141e58405880a14421e5c2d7014211bc1e586d70a2212046ea45ef8bba17bc21147dd86122c5216bc64500be028423f84e509021e4436b82d68f2316dc30780fe888b)) (q (ReplayFast.packedGroup 6 0x21a486f8a2516d50cfe1568a128643585c03084c510d601842628697069a0c82198c587141102f61a6940e81431a7c4ff406180c2028413280bd193a0d346d140bd817a351c6cd8c9b186e3654896887f231e0cc4b17951d1a1e491c6c643319e1256a46d040bd869a31ec05e962f1e8102f61a6829517da25d45938a092b5210a2050c0a11a8e368c64d8c370d960abc9b88b692c5e48f2050c061014202f46a4962f13de35aa05ec061014202f464b8c3319521a7c34e8bc32a3a362205ed61700c20284b1781e5017a3052190cca90b2d02f62928c06814325d40508d49193a36745b58c391b2e1b2c15782210c4227ac0ee87cb231e1eda050c6a10142325c46c8b6481431e4435089751e5e4502030c0a100c20c7413280bd1b3a366c64b8c3317860a0e34f8ca8817b0c74132863b017a368c64d8c370d4218745c38367287e4dcc10f87b9050502f618e8265064a0c2c367801b0662352464e8c3912d22f24365869f1bfa21bc3d982d1020e1a9c05e92bb1b1d02f6353863b0642118c147962f044e4c6c24b827b017a4aa41f795d286630cc42cf92ab2c5e4aa46b843318c3a1a842fd831d04ca0cc4957962f1e7d07965068869281d0186050863b0d9e2ccc00d833f04ca0a3c113931b0d6a018413d80bd0dfa06940f285a6867f006c5ca833f1b3a366c64b8c331b121a74654433f80362e5405086cf0d4e1bf42c3911f067e352400d86cf0d4e1bf42c38b9501421c0c19f8c9d1872363c15786cb0a861a743cbd22710de19ae8e584651ad50cfe2fd833f0d3a324c6178a0d18690cfe30e86a10bf64abc8c98f3f10e220943cb82852c610cc634f869d177d028633580a1063a099446e8323064a25d4367854d0d4e0cc4754883d067d0cc6132897502a60cc2050c97500362e54050911f08530d3464b8c9d17da324c34e953e8143006c5ca842902a61b3c35386fd0b0e0282214c9750852204464e8d9d1b1e30e42fd869d055e1f141108b6a90231a843c888610bfe277a335cd431a8e352463d8f1f169902867918f212c2e19ac7948159014119ae11086210cd627cc6d18d8f1ad617ec34e881523d6452c3e283fb07fa2352335c6c306d2204433548dd9b3a325c5b288dd17852e5636786a5284d23560fe88d493df147c68849df8d3a4aba00dc01b0e62342c00d47df9ad2147c687477d990e147c636476da496350c6cd8c971aca1a5c1a687df08ca1cb46c892110ef9006e00d89de82032cb494740738d723c3200dc10100e6006c3b6836102020a844f7807300362e544df85010292398a5d3cd610cb127be5ca810100e60a0400d876d06ba51844f78dae972b144408089efac7a23da3b6c2a1137e4a241c046ef8612165e2cb8c228cd71ebc4b74101a1a204022cccf1b1ad504064ef810121ae19ac00d80731d260a040808e2702ca058c1a3859928d20dec1be8e83005e245426c8511080247f2210c42102921402335c66b21ae0402335c10100e63a4c3b6801b098a389c79188f7223e1a5c8c9886f1036166433595e9090e3494377466b8992144424084790906032476e86b70dc251342c3926518bd166677192c5197504060808073098a21ac1a696168b2f148460a410180e60a04713801b174e23dc080816b1cc6121c0a48b9512b23784a754101974e585c79193bb04d2054c47b842b223e01cc262801b0992165c7909173018a027c08045978d2e464c437881b0bf6088420587c513de27cc6b586710cd6208c7ef90a90dc21fac06d85970b3256525d3c073098a144447b83ff1e46447c9a285fb10d2437cb0b91731e42102c512cae71871278e31c86d8925b05ec49649b19c4a38e24a8cf791faa05a47e0493fa4763f4a46cc7df26e120e634293da8f2318749a04061868e01841324073a61a01ca377c511174e57a42438a248ddb57ec861893e8dd32fdc83c465d9faa3b342decf790b07120c83c4331885217ec19887190cca19ac43485b922862dac9178c9c885310a46d143318e3221a42dc90df0662327464b945517d902fe486946925be246c7a2802e80e713ec039801b2b0e3cea039c01b2b0e01cc2c188f7017e13e41d74583831a05040c7407386fe006e0a6801b0616160c9d1864f06e20dd432d8073002e4a9c56c8d9124d23efc96e8b651866366c64b834d0e3501ce2c1801b0b7a0dd4713814d00e6179ead083268b7b160c0a6864f2746006c1ba88f7098a58c432d83ed1e6501ce0a6864f0cb60a047498e27030606044a580728b0705340d4801b064625641ba86f50dda13e448783af0b06012c4f182791cf62e6c46c40d59e0a40d406a8e6c867f4f6c4de401b829a06a400d873111ee0cfc32783f10b6a254219fc6330f220cfc6a2865c867f177c2f386528037342c19f801b1c461e4443985a986aa0de200dcd0b067e0fc40a6864f0352388c4a885a90036060c21f826917e1006e685833f07e2388c0a6879110e658c432781a912a216a410a81f3179626c437486ef05be16f40c8801b087d16f61bc86db030a25d475488390fd216f411f824d087116f683e8eb11f4e414c25685bc9c4723dc685d4e3002e27766858d430a3e359219fc8f70f2227740d4833f1c4e252c0c190d6867f27741aa89dd11ee1e44486946912360cfc0c184430bd22624711433f867e1a1471149dd91ee1e440d489dd1c4e) (ReplayFast.packedGroup 6 0x19c433184630d9e1a9c27a8c6f0dee0c2c31286350b0e167c2928d73177a489c4f2886f07221eccaee8700814302841fe428386ba25aa050c6cb0d9e1a9c27a8a1f0dee167c05082830a3e34bc63a8ba91a320d9c15783490ce50a0e28f82830a4234a2141c5fb0506148463b42838d960abc0ac852111a217445e840a1814246fc6c240a18c4a18d40508bb91afe0a0c6454635869e0d345c640a18d9602842928c90814317ec0f28bbd1ae6150c0504625973e3414635834f05050ff61fe83fa8853147c60543fd8a3e148460843fbacf630b2030c06129c6006c5548ab90a3e2b1a1b6d6a723f21c92183c2a90ab10ad6ac78db680374344030873100350ace41595c08037018400d82b3098a0ad46a18d9b1aca1cb46c88307258a2f0a183c5450e06119461988bd2ccd0ad6159801b056a0c1c6ca92c5098a16342a28d690e0e351c2328bc710b630da183c2b505661314030801b060e1c84190c68525bd0bdead682f7093d0c1e18392c50fbd0c1e476887110de463c40d87910642163420b42b58e5a0182159d30d00c1006e18380610566326c6cd8d6902b2006c2628c37056a21043e5918f2c821cb46ca42b58c4a2da2159c0610efa10a412d82b3069a58bc31a42b3898a1db42fd86970dfa1c54438886f231e206c1598c7b190e2fb4232872d052a572caba95ac856717ec26286970e2a21a486f886f0e4e1cb43db81590566350460a965725cd0ace38a886921be203423286ab2b8217541fe83fb105a1f14491891f06da0acc15a87370fa91ede6988d63142a308a2d3c54708ce472a214c77d098a1a5c0308429069a325c59385a727e510a626286970852325c59385fb0e2a169e438918f0e5a2fb4b208294885313143b684c50d2e17ec38a887110d2209440690df0b4e203c33882af02b22c54ae0872d186210a447447918f6e350428f8d088efb0c1c00dc06100364c12082c11302091a86ac78648864330541908c068853098c6db4321ad4e30c2183c0610642099418384290c4b58bc3be44298642131403082650eda1bf434b919310de10a463d8b8f17da321c23289b525fe1cb414a442984ca018419084c50eda1a5c8c98869101a21bc37e842902b218945d78b830d7a119435582af2b15189643490df101a21bc4da83350b9e175435086ab0e5a3502214c2650d2e464c437881b00c22edc611830d2b5a1cb46b14307898a10a4183876c8853326c5e38b69186e36643c88b8706ca189457343078d2e17ec8c9886f10d21ee440d880d21be10a463d8b8f164e2fb435e89b5061a105c7b589070b0e0a5425295a703ae0c1a214c4290b4f203c0ac85a70f8a2d342ea86aa901f2d5c5738c228b4f088457385a68fbf2ebc5db851f17410c86030826500360c823bec7df1a8d18d63be8c7a86431a9c36690ef0e5a43ec37b86fb0b0e0c2c5178791064218d464b8b6518661c6c6c8432186422e3a3c8cc9b16d2365438d8c368c6b23b4438918f0c6a147c4338d628dfb1c0c3848c9a8d43206c34d858d082e127c60a45cba4ca2b521afc6850df5018616f806121b60d7c03085cb258a2f222e5c6fd0c2e0184115835f03b635243878d6b18721a8436584651b4636742fd89ef11a6443c2e545d18d3e0d3c38a88d310d21744ad846fd80c2436c37e80610036015e305822b21ae0a841aa805704a91bf603090db00c20d7c6a48d6b0a2233746d184651b3a17f41aa92c518722f2436588d3069e3a6a377d2c511b60a841aa92df06fa0de434281a5053a06e4924832686bf018486d806106be1c3c00d822b0c164b7c86b82a106aa1a3c12a80570d4354cc47b40578a225254b1c80568c270344a9d935c86bf018486d8061258a0d7a24ad077094a3e821afc0610036435c1aa816325be19f4348835f092a045c93f81a506f50d7e03092df0d2219f486b83550456006c28886ef06be184c2908d47069e2eba309cd69069e2eda1afc7910d42184c6a18d47182a2ebc1af8b4c8ddf185c147855504a209540c1933521fa0dda309c7910a4235a46b28bb718462d5c1afc5fb0d3e5992030c0612c2d01ce156869b0ba5018637e84c500e601843778d491e5235ac232880f17920d7c3098cdd2b3e205c3e78c391082598c5b5480f86920ab434d85d32d361c7466e45d38e12174a377c6fd0dde13123dbcd311ac65a9c67d479788ca5a6a37ec65f00c118d660a8b4d103a3502300c0c5130633922cbc1b112c50c865c18b050e362f02030c0612c2d0a462d5929680c3447c1908c391a920d340308291098a180431a8d8f0d62165c43787b310361bf4a8e8bc88dfb0c3420b88f10b0e19ae0e0938e8c6b1a5c36582af069a1c242a187968c031a5c5b58975044220a46b54291864230e41a680610c0221a486f8ae716d618d4335829129e519ae61c860110de352436582af0e12363c2a1869d0cd518069138d8f0ac24cf466e4597a68a1312181c2af101e0c0a190c5970641169e3e281591845165e2cb962f19da148c69845978a4258bc2928cfa86430d3403086a112ea0c842cb84c506122c5420586030bfe3c5c8638df88b2f0d342cb8b1519521a743008b608b2f0d3420593710c0617fc1578bfd0ac230ba190c32108530ab41f7c2af17050c869b8962d0d3e2c12030c0612c5e23da030c3211b4632741a68061098a1a5c6ce85fb0e2a))) (q (q (ReplayFast.packedGroup 6 0x437cb0a42f58d2e1af4156867325e90a4635c894e83c349bc666417d89ea4a32052c34d08ca056401f83328143028439880a12cf2470403080a1014a05f414881e10a4227ea0f0c6cf18f105f61a6817d05ea05641b68b5519f235741fc869703c2353c1d5928f075233321d5c66d0cce19bc2e9850687530a8474b917086db147c2328159069a34b435e869706da489c38a8d1b0b8e44cc355807317550db62138c1085eb05f46c18d3d0d2e0d349a28427185905f60be85230a4233d459c869704420da4414417d8d12149438340a580c20284052817d052332444fe8c8482fb02943b686e3014b0d34052817d16aa33e43168221035a308457383650f962cb446684f50a8233320bec17d0a3e0d346168b5f15ce1a9c27a87cb131a463c2eb8d7882fb34145a4846502b205f44208c1082fb0d343e687cf0e7e21d4b4d9227197e158468d40a5835a13d42a082f506da029414883a906d2148c660817d1a65029605283a98a462d2a052c3690a4633045d6869f01490db61a68b3919d632dc11083690c562cb4301835685eb13d429282f50c060db414883a90a422cea1d4c34d04420da42908c0519fa0abc34e942a86db0db459d8b0308262c3a1b6c3692aca14845cf42f58a4232e2168cb1d06122de2136c7a92689079635c95fa82fb1a74052410196922d141848b0e814b0d3408040a1814202940be8c8318ea147c647417d82fa349c21b8d5682fb49a4986872d02fa356c69d8b531aa2079460f417d935205f413682d105ea1af4b53882f106a1f1c3a087bd0a3e30ac0ee886485eb147c6bb42d18a3e3602136cd2b1a06348460781e582b2594a0becb5d0a3e2d1a052c061014202940f28c7f261a320434b93f310e2463c0be9269164505f66408c7f0e5a05f20f2d30d03ca34dc50c826d24d22d3a136c6970442306c1b2882883cb005c3c9417d852a59045f440a581420294986837724d21cb414a817d0c521a5cb5391f927e505f66398b2109fe2f9a052c06101424c341a681ad216e1cbc31b863f0d6e042450c869702fa0794052826d0a3e2d62136c26d0e360a14b1b41e5855e0d3467f8b4308ca0d9486e417d8852309a084c0170a7d029628f8d748143018405080a5021235646af8c85136626dc67c8d531c820d340be8d5d1a7a056435384f50bf60fe4a07887110d2209c3f98825101a141c231866303ca3334284849107220e8c9fd8d4e83cb112c44386490722161c2c484a11a9d05f62fd86970b1a1aec8c98db910e221bc8c788251036572c2b786492b5a1b840fb83a9089e24a2084d1990b4e02960f2859f03ca028403082f508ce0d34052810902fa17ec28f836d1b0505f628f8d78821317ec72087031a4626544c88d2d0d8e1a5c2c68db90e2a21c4437918f104a206c24f95cb0ade1924ad686e1055a0abc0fc83ab01ba133c3a340a58db605f4720846d0a3e35e42fd851f09ea30b40528bbd063a1bfc2c38867106221242ae864a814b0abc1a6851f13ae1a7c4008dfd10e221bc3f9918f104a1ecc92388671ae6161c2c8858f24ca1bfc66a830b014a0424168446d869a34142328159281e00fc434880d0a0e17544168c10886f147c6be41e583ca46621cbc521191d079637181e504471494111422586ce2c620f2c5210a4a0d340f28c048447148467f40a180c2028492287911ab2357c64289b3136e33e469e85fb0c3e0d340ac83f90956357434b934510e221bc43487f30fee209440d880d0a0e118c334866d08d611b447a883f16aa0894111863b0e6a1f6c0d6828f263602cc1cb8ccd0a121e6cb3a85931a9d0e5e30f844b11f2221c1cb84368f2346642d3c5a70efb34dc2918cf28b4f169c3b6c9fb18f11c1e69c83091825169e2d385231826189636286248b4f0d346018ceb06ce1b140ac85a68143028403046e38a421b3e2928c6a8ce33cbc8a145a78bf618748a192af10f6199451644cd83a636d2234c697069a4d14213c2af0d960d34434867321be0ff65738b5e87eb2f846fe8a1886ef31c428f8c8a861f1b3c50f40a181420ff41fa84690ce2119c338834d055e1b2c2138697061e35fc3399344861f1b2c1578697069a464c339870310de169c40d8871104a1fcc2fd81ad13a6275c682861f0e0e335428487211b721b8432486e3050a132426784cd089e0c2c18787d706ee2794a068d728e43161c2c992651ae51c1e30f85fb0896221c47c8649072235cc37ec587094119ce434880d10de1c0c23295ae8ce31b2c31286710a421494b3e46718a4a31ca314c51f19191896157834d06ce1746506955718690fd61fe80a107ea11a6234859f9a5e147c6c2446988d2149463a446986120fee2908d8087eb0ff41fd83f508cf31dc28f8c9087eb02841fe83fb07e9104e365846502b217421fac969084e0fd417ac2f51a510fd634b834d232621bc3d9881b08ce11a2052c5fb07ea112c4e88413014a1ec2233c34d0a3e1a5c8c9886f10361ecc5de830d2ade105c16784671ae511a65d5830d2ade105c1678d1b08cf161c0e08e3a884f34b428f8d8287f7149429086248607185c21342f58a3e35fa0f0c54305e90286367856b014219a4338846508d2119c1fd859f143e1a9c27a8c6f0dee0c2c6c28c8f1776340c6be89cd0b0e18a41b38349129e50fcaab8c0d0606089411181f703c1167e0d6828308ca) (ReplayFast.packedGroup 6 0x405283ff03aa02fc055965d0a3608bc151c3fd0a2e31e45a582911a7108be1ff965d0a5249446568517072d0446645894f16b102ae00080bf0a52146c1e08cac8003029438e8001014a075405f8ed92c5e118c4e080ab1b8a28646bf8bdf05ea32c2055c52912de02ac08891df0d364bd417a886f0e422582088c36d1b8d02ae6598cb50bf608bc5854001a1b61c3c05286170456443c1ff8001017e0d5486b946903e224340b2844f082502960ea80bf01560a8cb17851b014a28645d886b902210296294830712de0d2405286b9129e4d9a052cd3919922d442fe80a4860f14a426d42a3a1b614a4288835521ae0c1c0d2963922160ac2088cc7f129e2d3a055c1d5017e0a8c055962f022235745da8d3d1ab233346428b550d360d24156815907ee17f4110862107565212088c8ff12e20d8430a870b287227644e388cb0d36132c156834903b614a422985fd0a262d7c1108621022218e4837828108fe120c74a959d20ce3dd477f840d02de5212088c5130e1235e419f858d1092239a055c2a303aa02fc2948ed92c5e14447688073015634f46ac8ccd190a2d542fd8621022102ae03985290a2202ac4e04073996a371c0398d84815714a44b78d0d06da0bd46bf80ab19a90a8e86d80bf0a5214441aa844f20f107560ea963d08ce0a8c05f8529195a197c1e0c0bf2c5e145c5d68d3b27de0f3c43441d5854602fc1e084670c1618ccb1782a1142253cc90a85b503aa273c28b8bad1696253c63c41d586aa236ca3481d48783197c15180bf0a520f042338cad2c5e11a428b8bac88d311a49f7886921be145c5a589bb18f111a628b8d3a878302fc29485110546119cb1790d725be0af41e081f108da14a4234896e88db307c6a8916116a511a697a88690a2e0f3e2dc83ce88cf02fc28d82a287fb14a44b743a18d4a16c41d042a38cbe5b1c1518ed92c5e0ff4231cc851abe2ed469e8b551ab208842fd82ad0d3e05643e243fd817e0a8cb1783fc880b101481643fd9db2477c8bc940f10d2437c2898c9107fa30b212ac6170de20952230cdc51c9632c46e28bdf16ee1eec62642a38cbe02fc151844f88c2144c22742a384561c3c0ed835508c618cc15195330c1656747964463ac5e435c96f835528d20f0433e86851202059448680bf0827118ca34822b0e1e076c294906520f2405c209851111de18444fa84391e7a144c1358b5488c7405c5af8d7903ba30b21e0c6850c72573495183c1166911866af834f1769113e6c2834f1779104e209846121a637145ef8d59189a1b1c232844e88c3144c6af8d4f16aa354c6108461281d104e6c28d731afe2d7c6bc8c2d082611862c496588887061422140bf81424b140a080a100c206b4ac38461017e14fa230c1ad2b0e0d541bd837d0f260a7c27e84d8817f435c1aa816507ea0dec1be80bf09b1113e7258e711b59105634b869f17650f3e69e841516950e361c683ce85074994141443783ea4692214c69727e505060a080a100c206b49844141814201840d6835521ae0dec1be81412459109e1aa9628882b458c609430786aa435c967837d06f6059450e829f01620c1a209d2f5281e2ee21fdc63b04fd0fd614f8a1a872f34f46098d3916962eb44548d3286af2f644768dbe866f148462c422f8b0e164c9328ca284470c2461340a180c2508405040a582b20fdc052956a82ab088c3be40a58cc20eaa050c0a129c602940aa8c83072e32d20aac0a129c605520f3c22f03cd0c1eb47892d01910ac6785907902f63e12141cc7d1b55055603080a1014a05520f0d1af1cf90556b178155035a11820abc2831b010556255815505a22df20aac15504420a0c0ab8d5f18a639f40f0833682af0c240ab4283ac9a3612039c1591abe33a45f186bd08ca1e5c5b6807283c31f3439f85210f2e33a20abcc1f18a6148461541559ab60fec6e340a58142538c05240bd8d2e1b82052c0a12d8e028405e80a5196231346ac834d1afe0564232803f15ce58bc5bb40a5817a018405080a5190a0184648846517f21b2c0d681550956055c6598c670d2e49bc28493f3194614e443785932561055e64883f7069e2e5c1a385fb095632cc34b93f3104621c443781730fe610541c886b3194623442c9830682ab01840d6846118ce32140308c9108ca2fe4365895b12ae06b4381940f10e221bc43487f3104a206c406959f02a6055c0aa84ab19661a5c15881e1239625a41ae865d12a251bc24a41e18a8e391439b85cd0fd653b2052c0a518420784b178b5483c334f40ac834d0bf608843108365245e2cb434e835703c2353a052d62f035a17ec1fa80a506ca2d7c209879f08d20a0c5bd40a5835a109c23080a4884f0abc1a6933d10d2109c40690df0cc62b9c7a48b5e814b2cdc66a822101490fd60d68c2d08ca30b40ac834d281e21a4406959f08c2300205ec061017a1d3c1fa8c1b061212ac50c422586d208921fac1ad07ea1a5c1ad8a1887eb0d3465489f8817b018405080bd09560fd45f48c810d2e54fc1b5962f16450fd6214962f07e910a634b852119190fd62908beb275e2c9205ec4ab07ea17ec1a6840b017a21a4506962f16210fd61a686c30a420fd434b8c2906ce19c21fac5210d860d34afc962f194d0ea635d861b0b1a572c6ed856e867f35e419f8bbc86db0d341fa8be11b060cce43482ad02b2)) (q (ReplayFast.packedGroup 6 0x4060808b20855b0de41aa81bb06fe060c000923929861b5c3048ce521da19fc23795ab252a113c31a82a5973640d4803826b1e6905460dd8001097e171c0a883bb030612fc02884db08de125c26083e70dae0a941568540877701441bf8299245a0eec15245c7aaf2167e150837e8b1f1854271801c8abf139491a454188de167c3144533a4be1d7a0ddc2a103750ff608b84e3004612fc1dd80c6837743440dd431f8a3a145cb3e429184f21fa4199829112ea2dec1fe8b1e854740ec79a903708623ee2133c7e906661ca431a85411e26099ca3b429197361ca20ddc31f05220a8ca75860b037645f42af42a38c12497c8be92d50cd50a46000837f035a06a418f804b05460614148929521ae5abc1cbd0891b26409482e904512ea2dec1868396863f0a44000837f035a06a494a831f0a664974305855f004a02c492f9089208a3d5413386348a670dfc0d2831f0b1e0a4432285328b1f182c8be858e8a6714cc77d458f822e00a42afc66903d10c7e156800106fe0a440d69295063d0a8e27282a30dfd0c7e13c85670c690ab63198dc30cb10a4686b863106fe06b4000851124be102494a8291137e120c23f82ad0fea157c0f9866d032204944028888852300041bf81ad034a48cc2e3818524ba157c02a804d035214442ea925f06f24974000846f252a55fc32d85e90c5e161c18f8249266a19d425e83a7052218d45cd858f0a56410a2e3c51108de130436b84db097e497c24484970b8e0fac32d44058ff610147b6466b8c1619aa2afd57f0cb618bcb2144af896612ba18fc65b0c16157c18f466daafe18cc96a8eb90a2119ae0dd8eb30cd316940f845d7a816175a19fc0e7067d0db6237836c8ccf393c0b34661979a0bec17c8f8a8c7f1a9c99a433f867e56720ddc1bb2bbd18de7068e871f3518d659e8edb16ae148c5b545d39db2099428b85d28c53136c96c461589ce054218ac6df0629181e106886c814b02945be45d78982136c348892e8a6737fc77b853304063bac8c4808b1dd117562d692648ba718d458645cd881e39a22e3c0550906519c94584be8b6b11bc26145b1898a4d1443545a78d76311a2cfc48909b6125a244c47f10ed0bfe5bd82ff07fb0c343cf439784c62c7a148c4c504ca0ff42448dd705220e5a2cbc18d2d5e4b544a084b50315163e8188dbb0a8115e617c87ac8ac313141fe89750912375c35c86ed072d157659a89248a831e7c5c0851d171114de1dd83bd0c850efe3188a3b06820efc88e450f877e030c21c822908c5141e0c0838d0981136e33a867b098111de25f80510dae4f4c4954415844e11a412943c3966a4b7a03bc093031e128409292bf28d24b7c03b9587012651a4486841525be4514017818722320f0c2aa8642862b0bec18a438d8d2211dc1c644cf8966484a001c0450f121e343b780030e91038e071842f08663d2a250c18f031a0494ade4415ab0e5b0c1aa92df28d21a144954413882a104c85283df211d127e86b822b29bd11b64c785790dcd10561f0841488d34c6c893827888cf07c40f7802500fa031a231c921126a3a3c017445397e60894626444fa7763a440f886d713550366af380d90845109e6ea851700c51036049840c882b0f6c1f1909488270f741f29090881b4eec495812502cd0ff62628bc917060c245c743f587ea4dea1e7c06f00da0c9a1e0c1b70a1d0eae2ba86428673139423786d1097a059419c41d597ba075450c439796d22c545b1830d26ad0e36049833d02cd0db602a848309810d261f0848e867f08e49e643339ee63ef40b78efc860f3f047648f7885eb1cf49fe42dd9c66312a168c13f024d0aae69c851519e90a0e28a8d36800300043569333000105062658906800300040a0828305562e7428a8bac859f16349f991491ad90aae00081410a3200040a082d10507000414182dd05ea050415585151a750aae141800105ba0bd40a083070a2a0d3c34f83331a7234dc9a2872b10de1cb433a8c130f66206c69a82ab061a105c94282cf0b0e19ac6994333869e187c2268da51a7216348f94307a61a0a0a17accf70d3e0d3c9868cf5268a21bc3d9881b05ea33cc395872d0cea300c67882ab061a105c94282cf0b0e19ac67742f599ea0d3c9a2886f10361cb4678858d082e300a16ec0010282146400082dd0282144c68142dd8506000434f814125ea21bc40d930d0a263404265890718090b462898b9e855b0a641bf81a505b90a8e2d98596850700040a0852911ed08be1158355084e0a843778b2906f206944df83232981088e1e6838c83ab4b8c5c98b07170a2b9c8c593448157161c1414001a9c60002039c69b120d015e1118c8a8003000431980570542181a02bc073000218cc0ea80bf2c5e015c6c580ab1d0a455a02bd62f017e14a402b80ab8a360a8a02bd0d706aa238c02b40a585a22cba039c00100e61ab429b407383b600040ea80bf0a520a84b1780571db201cc2018587014a357c5da8c8516aa34f419992f4814b3b640528be317c24d1435e84cb0d2e5112052ced911961af4265869b0dc2217439e871723bd01ce05f852903b6015c76c962f00e6357c5da8ccd190a2d5420a8603055a08843e281591a7901ce05f852903b6015c15088ff017e01cc31992f50d3e21bc40d88cb11d645aa02bc6330e1e08ac8ab805706aa2ca41408b728003) (q (ReplayFast.packedGroup 6 0x14fc03b422588c20894595417fa2ea588a03bc253000205fc0c3898704a6002c88380772bd2094c005910700ee02541aa800b00ee094c883809506c2000403b82530016441c0bf809506de0d1c94a8511030e185c25f83a7220e054c23780790056130401486d70482242c1c18d87118615820bfc2770016094c883800102c6094c000800b00ee441c131836f02fe4a5489f838312e9098e129800b00ee098a13bc00b0002094c883929500ee063c09193c3064e086c10b827907063b0432d8b651b3a30cc1b5913e84a701dc4be8055031501de29f8277000201dca758253030e1092129c07729d6000413b825300ee435ca758001252a09dc0058383084a048c95c84c50016000409183270436283c32d8dd480ef002c00080770da20c9413d90d704560d541c6958707860df425e83b7123909ee03b80010da206344c3804d081906ee0dd90a680ef000413b807709420d54374407780165a2c000929504f6435c1aa86ef26f6280c20c807684f71284000427780160154133d1070315098e883809482c7058c19c94b884a711bc31f4197a0e640bc323907a832b065c0ca9272848311bc33a86d7275a125c288839f0746534432d42398d7e169a10cc52b20ad0826180901083f708ac0fd89890a0d07ee25f80510bad05463308bcd1f3e0bf480940d9aa564dac5e940c39d9a05c47d9409581923b94778817b1eb9002e00094590186036404a8181001606a40d2800108de0a6c0fd807119321a1496f801c812b002c061863101b20dcc0d280012466054494a828f21ae247404a83070fd20ccc86882fe812b000427181c708de08e41239449055a025428893350cea19dc25e85370be907ee237829b123a138c26d84bf1b9a125a06cc00b018606a40d2800100aa55e431880d903210756843852b2105036602a828f07fa2472061c0c31dc644fcaf4837b0002002c94a828f06aa25d41bd8361001609041aa828f000248cc0a892950a22431408880d580be0e0a061c37b00aa062c07a83551386062a055c16d1eb500ae1d186b1092d002e86880012466002c1bf80ab030206b40a88001252a0de4015862900be28642d4835680170de41aa837f0156060c0c081ad02a2000494a83790056002cb17822704fe18642f2827903ae0fec24480590a8211a4264805f09c612042b48a1927ca12bc061400b86f20dfc0d685110c2e02ac0c0815100024a5401581a90016017c2c7848108fe5194088400b86fe06b4288800108de02ac0c1818102a24a5401584db0982109424b867f0dae0e8c22785b701aa002c088897516f608ec92b40aba1ae02aa061c8b50ae23452055c37f035a000494a8379005602ac0618f111f0a411482e825b0492080c7fe87bf059206147aa80cf0f55030e8448f111f0a41744ba82491ffa0b243cf8b7f17120da458f40ab86f20dfc0d685110c2e02ac113962f04b60004237802b034a054494a80c3024a061413c931b08d20fec20a8c8903ae24c42f28619218a1d0c2db841b03f6036424084d50d2503662db846f266a104c33a84bd074e075474489851bd608242628f2901b2375a104d3a900a608ec10c87b083ab28649f28dd50d7615cc18f882f1962371472582f48187144430b82270c6206440608e070186017c271848108fe28644de94651baa0754628801504a6087413b93cc83ab089c1248eb9041209ea061c4770a8102ae1bf80c3030a00040d6837902a24a54015851103aa4314055842b08ea4c3c2db81fb022202d45bd9257051625d47a8823b8a5606ee32390ae815700041bf81ad0a224a54015837902a2030c0c281d5218a0494318948f1222044405587e904ce25d2055c1ad00be431430b846f252a08fc20c81bb266a12f433b93cd01560eac1de857b043a1fd20ead38704920a42061c37906fe06b400081a90a22185c0c8846f0c62054494a802b04c6030c703823b218a044402f84bf098219fc2874111943207542308dd50d720442212c46f09b64cd211dc2490fd225d412483ff084a005411d84be84c74b5406387290fd207ac31a938704c63ed47b3816f1de50f9e2e99078855b3e147e4817120f108660678f508057434401540d986120862055c6430b6e38b42fa402b86fe55e486b80ab00020dfc0d28117004600a40158055035a0364b17822706f20ab402f84db097e11dc1e49125010a0fac0f69503072f178446142ad80020dfc9198151143202ac06c8227035a4a5402a83570a220ab442f4357a1123ebc82e842705f63132156c36d09161b5c879850a81b302ac000837f246606b494a81a5022e008c014957900aa06a40c880c72c120ab41cb85110916185c06c417f80b21052055c00106fe48cc0d68151252a069408b802308de55e402a81070352064c05180b121ae185c1dd8379068e08fc02f817f032212fc26087850f0e0e9c33f86b70d021b5c8c78875087216c4a078e41015647fc2b7835687772864971817f0f061e1c43a9345189632bc5068dc4855b07bc0f8808113b506ee36b81ba8223145c08841bb8c8634fa0a8c1bb02a206042cf428d83520694484865a82a3434415081bb06fe05441568379247201441f487f5077658e40f981830c8a14448228f551e160a3484443bb80a20fa43fa86090b4a0d5429942ad854206ec0a8946106fe48e40c182ad2c72000424e85111979) (ReplayFast.packedGroup 6 0x14d434085e30e66176c32c8381029e007c2a6854b0b6e38b40ed85ed04a2084c0e18e7302aa53ac2be81a282ab007c2a6854b0bc6176c32c85b71c5a1a0439981db0bd602bc17384e91a8a05520e1c01f0bda1a3c1a183571101016e122805a834713840aa405b8f2600f471685e30bb61964340873303b613845e58154807b007c2f1854b0bb6153432c85b68043007c2a5854d0b6e520a00fc01f000a0e4420f805b0096070c2be82f10346229c44f889d08923af200fc03d0386016c24182f10d1e152c00f90c9004100f601e805b009e0bc42f185ed06e649345b8888e8043008470d41c38cf21a0437d801f80b601b400f803d05e20dc418e946d1122045c18b405b838600f43408679038e016c43986f880b7016c0e18379038f00f41ba86f50bc6176c32982f1000a0e442a58e2d15c60c74a368952838719e434086fb007a0dd402d85ed0bb636c202dc6810cf2070c02d86f88387070c01e86f510e609647698483038d070e8c8803c80b70dc401ec1c305c200f4347805b05da090c2f68b291ccd016e170803d1cce070ca4f9568807b3b4c02d848305c2070c347833905e6090c2ed8005072217ac211805b0dea15342a8947105c2053c340867904ae0d8401e854f0afa0f2417885e30bb6194c2a689b91dbe2baa1b0c4f900b5095e02d82e103861a3c19c82f3048619e40a7868109fa095a19cc05b0dea176c0e182e1293e19e485f82f1000a0e44347854b25be3a7c4a98a5a862f3a7c70582cb1cbd0b860e18381063a070ca3684dc84b31a042f1854b0bb6153433c865907861be20e1ced300b6120c0e186810cf21be412c82e10cbe00141c885eb0bb60914211851084af00f412b42e189ea016a12cc05b0386071c2f1854b0bb6153473282150cb249d212bc0051c8e3b0c6f68ddd07b6103ca9e41c785e21b6c340868d0d1e19e46f48e0b1d1a4dac18b41c38a9a153c02d84e517e21bd417082f1000a0e442a589cb1372254c57041a38bc60bc434084eb0e662f2c667405baa9a071c02d80972926068c17882570ffe3c94453405b8672016c0e3949304ad016e7928005072217ac2ed833908460f3c0e3949303460bc42a582e31156296454c8ad5114a016c1c68e510386096219cc1c703463c9434086790dee0ce42c39493028e0bc42a5854d26622b7456a88a715ae1a747678ad90c360d842ad84dc86c30bc433c86810dee0ce4502868d1156130c2ab8ab885c300141c886810d1a1a1c2a5867904260b845d141a38cf21a040d186fa84b3001401c874523b646dc71e8e2104b2372a0d1c397079e14a418e94930db6001401c854d0aa2015402d838d28e20d840d18e3f1c6a10dc71b41a385e21b6c00280390346476c3c6880723ba396c0fa8e6e8673178c2ed80e706710e3670c838c879f00141ed83dd1d750eae1ae800085e3000417886810cf24ada178c3ab05e2120c76942f187561bd42f1868f0a96176c2a682f08787085493a42f1800223ec17892751cca19621ddc2e3000107868d681e123a10eae34086a900010e5e346800507221c021c6ce3f025e383a1b0c047008a38421abc9b11c4a38840b88df2867319649b14333937e140218fc07100de44f20bace471c1605d41228ddc860f07bc0f480292a2d0bfe02c8ce485eb0b0c6c942cfa696345a164c697059d0a6e31b908884133aac17d820885231ad441c428b826e04ec7e8427b8b76442213bcf271789099e3428d1e84c7374c6e58e3902f637ca061d01d1d5a3e9a055c951018602ac7ae425381060214193424b951e33a2120c07d01024792112ce490a21063602f8016805724540154077838e4f32005c3c110d90006000818d001601dc0d4832303f7261c2b2872307d600c20e8c9bf051a12fa0cbca3b02ca00ba0c6c00b00ee052c193950f02230444a1c807700160dd41b880e502960c9c109849f001601dc08881ad06e2000494a83e68223434403b81ad0002063423f84e30902144420e807700160dd41b880e502960c9ca5d8213093e000494a8077035a002c1ba937d0cb60dc408885d3032d044603b800b02960c9c109937d079e0394487837125c6044480b8ff320d241ec42780c127910636000807700160dc40c681fb032b060486b418d80024a5403b81ad0016052c193821b06ea144432d9265041a0dc40ca8425030a09e4088818d01690446000929500ee06b4088419580024a5403b81ad0016052c193821b06ea144432d841904260dc40518193020e0db41dd867f0d0254dc05a93a5031b174c4ba817fa0ee14ac83940798d7250a43724077a1a201e400084e500ed01e6005807700023c1c270807906fa063402a817e831b01dc005800100f24f0c0929295032a0634a75837d21ae165c02f8a191baa17bc4f684271ca632c20c6c079000204940c681959dea56f203cc19500f2002c03b814f064e07cc10690891f0a3ebc7ef9045204a04a4180824a832b099c0054079831e062c4d3807900ee120c0bfc00100ee017c94a8355001601dc0a7937d064e083410981d102fe44fc1cb822480f3000403b818f0906062c4d3805f08fe4a54a75824906aa08fc3a1800b00ee053c000849d26fa0c9caa9865b010a07cc1068a1900f2375413480eb0bde089406293d107924f946fb8de50ada06547ed8fcd1fc234747ec422588c2114c1b5822480ef))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc05340239f720e4c7ca84c90a7e41041f08529030a3cd47098433011e02dc3ad880700463db409a84d680470e4c7ca84c90a7e41041f08e81030a3cd47dc85290866184c20494fd004607ac09f848d00aa122c81a82a3013a0f9c09341eb87263e54264853f20820f842948541030a3cd4709843303023ee404780b70eb6201c0f584d7027640b222ecf6d08ba00d409a902d02e240bc124889b0e9115061c98f95099214fc0c283931f2a132429f8ef91e6a15040c087288a830e4c7ca84c90a7e410421983e10a5206042458fb9206e103c30943938726410229cc483208914ce4ac903a87270e4c2994537891640da1c9c393208a120c29f45339eda0e4c0768fd301b614a4a5983930a6612747e9852902ee40bc1aa80a08a670e4c7e980db025614a4a8288548a6328ac29894dc872714a482083931f7203c48228535208612941f087d08717009c1c58e5c8a633cd420494ea872741141c99037208214a429a848b20863db425283e11c29040e08195bc8727410429883db0a52060c79a8e1308660e4a298c409081e58e477c43c9879253aa20ed4eb1e6908963c58765271907ae82280e5035a1174000814b06320c740f586af0a2107ae2459037090600049b282e505c6431435a9229083a3facb5a81eb2582094442c90072792411c29885c100e20892049c0f501264b140b3445d9eda11742998fb888bb3db407280932c72060c20480531e6a4114a809041206e384c21983db029600040c082c31f2a04a44318d1720761da429887ed0fc2544c823859508b914ce0b88371205d14c610d89088a1f18842c686a12c81142e2fb84eb09de06ba283c53102ab036c1f0947509ad022e045804301a600cc0aa91da89fb13ac00b44a1a592211a19fc20b0941091e123833e859f0b3c42a44ef809a490a26ed5a100010fbe94a806085530aa41cb870f136a0fbc5c744db85860002267c4cf0a5202fc54a44cf952a133c66584dd18ae0d3466084db1986145c666930d0e621cb46648cc7198a2fec9a2858d0c36327c157852b0e9513761b08a9489b72a54000815302b2568462b44cf88922a52261c6d10d4e11bc1cb44b98a4229b2257c52905bd0d6e51f8439149a0d6c28b8a4088730d6c5209295144d0d6e21c835b147910e624e90d128be293498687310e5a10e4524435b946e4a5452681ad146a0c241ad8a4889434e1c3b9449f973640d2244c257158a1af457d448189c214e223bc22d1d9511d634b944a88c31484566437786ee31fa22bc455149a27c45484455867229941b48a3488a7246cb1d802e889f04642c393e286930d2453e44498d5e0002223c651157910e65258a47147a29141798a34886f11bcaf041db8aca48cc10d81da884f1514110883a85230d4c1be4005800a0a42212c005099d0cfe002833e84ab001412a4423800a3a6220fc005142d026e002809a882b001447e4413800a455a208c0052a95103600288ce87fb001446f43f5800a5362081c00502050f9e00284b8879f001492a43c9800a4e921e1c00527bd03e600280f8874b00142fa4397800a1a4a1c6c5fb0821015e02b8a1886c34b14000435f8bf6180c54e43579c862b3a1a4ca6706122a7a19cc36713250c7e34e8ca0834f0d540d39176862f0d4c470430595020d2c52a4197a8d2065a02bc0571afd0b9e34b93f310de206c43888250bf6327c47486511b6e56b402381f708aa0b9a17bd5a106a6059433342b58d76163415a96a885e71a5c9f9886f10361c0c30d858d05ee23a2178c6bb05250b9e09d8348828f00140a392a10dd50b86546836714ed0a4e30d963e84c72534a1841a7a5ee0d541fa81a684b3164c8f542578d72578a11cc62b2282458c47941fb8cfa0d7a0f3c12b0341076e0fd9232838f04ac1d241c38a122522053c0cb014d069e1aa8f2a80b7020c02d402189de00820d1c6b9047105d631d81e682ab010c3a941118d7e0c12003c007127503660d6895480ef06b40d3405b810a2c6a012c02515b500f635389d48043136c4bb401f9b4e1312002ced3003e1a04346800500e2008401e853519324e8a010c0050042016a01ec005233e007c18f8051009e01342a6803c80b7007c18f8051009e0134340868d0a96153464c8e930aae26b44ce89a1134a162ca488a22807b155c14940218bc6001402585eb00a2111c3468681193214a46f691d9017e227a002c03d0042176c33c805b00ee036485f85110bb6007c00283910bc617ac3478653084654ac22b81111e29016e02d803d0042007c34085e30bd61a34aed873307d612f44c0405b8906016c2ed8679217e01de01e837301b1016e02d80d9007a0dd4718405b81b200f4121837300ee178c2ed865300b501de01e8155003e178c2f686872c0a01da0aac0210a2100f6010801f0d02178c2a585db0a9a00f432b87331c5a076c50c93e51dae3ce428b858b1add03660108155054203620aac0210bc6176c32c80d9803e3a2c761852f1c8d016e76b801f000a0e44347854b0a9a254c1798317179d00863c9848300b6178c3c98535003e176c01096050ca60364131948281b3007cb0285350bc6176c329801f02ea520a010c05b0bc61e4c29a85db0cb23704010405b8f26120c3c985db00b6178c00f868f02aa090cb0282f30ca603643c9805b02aa090c34782f3003e3c1a0aac79300b6) (ReplayFast.packedGroup 6 0x410c09d80031f720c2c0f980b72af23e5478782c3094a16ec1894007876202040118007206a02dc7ca804703e602140768a8700660b0c36d800119c1001e0408085004641142418f6d000e3e5400c850119c2012624e803980020b0c167401989ca3f4c011939b00c1001e0018fb9000e03ec4024003804600647e980b71f2a00e4030849d0006410c5039040800700647e980b7004600e403080030092001a01cc0191fa602dc001800700724e9c82180498966011c18581f31d020de41248423080900e69d480191fa602dc7ca80f10046011c0f9808527461b6c019cf95025a0c2c81a8f0f29ee046a00cc1930339000e001840902a6011c77c80191fa624fc09b87510d45006677c808d00061024023830b03e602dc7ca90351e1e04b4078811b0eee1dc43e191b706260b0c00080d70151000e00380470032014c79a80331fa6033409b815303e601f404290410092022c001842b26ba1d6c3a480350072411429b8f6c81173f4c77c893f0115000e8208fd3026e023c0588027078e12740018f95096a410c1c194cb2392135a001c0cd026e03c494e80030eea4f749ca8de7205d00ce00c8f3500a6054c003804703e6020403e8085016e3e5409680f100663be405880272082384c02480a3078e127408e87752a264e5481b8feb042a16ba051d0411c26011c05b8f95025a3cd4185842b1e1e432a019d0410196028c0198047016e3e5409681f300921ce43ab84331bdd01261ed80488033011c0f994eb1df2410401980d700323f4c05b8f95206a011409680f102361dd4a899181009340dc1f082d08033001c820804703e6020403e806f0a5e53ac0a9923b026e008c77c80d700664104a3c819b114a103c3c691db168240dc22890470b8a16b456c4007a07605e40d98fb9000e3f4c02380b71f2a03c400c87750eba012477c873b1e6a541c8204049a08a06cc7dc8033008e40ec0038fd3016e3e5407880190eea04b406b804903e60b2c8c04019816e3e54096845a800f07cc023903b03663ee40038ef92476411406980330092072482382151fd60b2c0698033026e476c8c0852d0ed2410c00c81ea8393011c09b804903e60f648c14007a08a011c09b819302f240ec0f9802329d614448208f3503920f545108006839305e481d8049008e07cca7586af2082373c000824107aa38747b641b3a08a07240bc903b00fa4dec77c82a31fa606cc165c3d707a6410c23f903685473be40698f95095a011c7ca812d061607cc81a8f0f109a380c3bb80010f86542a0e4c0b7033b011c18591ef1fa505e6822903b0092011c0f981791df200cc0ce8fd3016e3e54096904101ae0f548c081b30eea3ee4078811b206906ce02380b71f2a04b418581f303063cd478780cb0f4a10d49d8419d82f23be4204804703e604dc82080d3006640ec02483d51a9614bcaca4179881240ec023841b208240dc0ce8fd3026e036c0bc419da0760e1402380b71f2a04b46a581791c26060c0ce8fb882f307cc4464047810201f4042902d121e084c10d90071fd6411c0d982cb1fa605e41c99041039240ec0238409208a106c81b8e7f070a0e543f187db0f461f9c9e394c704b610ac96a8a20808f410410d839304263fac03e80850102243c803904503e601f49bd8fb9008e04e409882a2808f036c01b80470e721d5ca83841c839340b41658fd32082036c10d81790726084c7f5803700fa0214040890f200e011c0f983df0e8a1e5482281c926f63ee41f2848b0afd0f968238feb2a9e40da0e4d02d0426086c0bc9045208e072420d9692839340b410d839304263fac01b807d010a02044879007008e0b2c7e9904101b607cc1ef87450f2a0724161800123050f7e095813902623e5482187f91ed90e4e82383e3208105e681682cb07263be47e98399127e05e404b902e872740b41658fd31df2034c1098feb006e01f40428081121e401c023821b208e07cc1c9904307ca0f7c92d903687cb07cc816807d010a02044879007008e084c7f5803705963f4c77c80d323063f4c09c813120860ec629c8f6c872704e41f2852d23b50b2e05b8f9504263fac03e80850102243c803837121ee0c6481783010002293c1658f6d220e3ee429e84a685a3496c82142a3a08607ae2418f6c816f02dc820415f842a411a05bc0b71eda057c1b8902d026640d40c08fb9006a04fc02681a9030a014c79a8e1308664d743ad87c11682411c0f5820f042a401c2bc8fea83d7021c8c2890907e20a8c81d84a32085057e05b8f6d03023ee4817817101de40d419681851e6a384c047843302be4d720b7c24f1cae39644bc40b7816e03cca33835d06f102de07990351d0206040c280b7252a015423786b505b60b8c97e839709aa410c2aa8023274e25d205bc0f305a1029e8d580b680474114011904309c20e4c7ca8023208614d482084831eda029c79a81871cee14a47e980db1c023ee2053cfd307263e540a1809d29de3ee204ec13102d20ec2011c3931f2a132429f8023093a128c81d946f07263e540c08fb920820f847b6813501de027477c818500a63cd4709843326ba1d6c3b3845d0219027601a83931f2a06047dc9041027e035c0b781ab030a014c79a843326ba4de43ad90370e9207cc6e6402387263e54264853f030207ac264853f00463be41c98f95208202740c28f34813b)) (q (ReplayFast.packedGroup 6 0x95e5618239157e133c12b967906b5095e12b8abb0d3a08e455f8a8106d2182c1508bd5158248548d18abc84af180c11c8abf1502095c2d58afe84af181412b91f706b5095e286859b14a908e611c825d15722954540829706b60a8c5618257068e531212bc7af0cbe095a151c239052e0d6c54085fb060a102a14bc23914aa0a5c5608a810cbe2b0c4af8a6a852f2f541aa8555018a5a12145c90d032d08e6393835d05162b042448a6b17aa4bdc15b892706b60ce455d82390bf2235a145ca6b05162aec266859b2a3a2af42c38a0906b50a2e962865f15861a74540835114d509de35981d3070e0e74a0885f10085097639384ae84832f5432f8ac0845f4c3455f844d158243443968447158508b62c3858915e24cbc16f40e180a650b2063c19103160384063422988e60afc1cb422580022b32107c20716462c94290851f041e2cc2103c20728b22c9a103cb2527da2cc428a8206841f538c5904207a4462c8205bc0ad016d02c610381eb0161081e31c8caa840708b420383a48063086c01842018a5232b44ec41d980020b7a02ec6c106d257ec43f8825231e17ec28686970b1a0c2417895cb1b6e017445781d905120f5c3ac41f589fa4c12084c1ad252a0422029c3c500a5012e1538136803b00740254043803a010a006c01d001907ae00e847683bf00742294197803a065a0e4c01d05ed00ae00e802a838f007423141b7803a15720dac01d0fe906ce00e822e8363007479b41af803a39220cec01d05ad066e00e8e6a832700741c7418f803a27d20bcc01d1bbd05de00e841e82db00740d74169803a06c20afc01d0f69054e00e90b882870074181413d803a21ca09bc01d12b9048600e945281b3007406c40ff803a252a07dc01d10a501de00e807681af00744a140d3803a136205bc01d127902ce00e91848163007449c40a9803a24d2051c01d1241027600e8296812f007448e4087803a210a038c01d123101be00e8914805f0074017406d803a021a035c01d075d00ce34b85fb0e2621bc40d8871104a463c2a2861b0b1a23a464f86bb1b6e56b403580330c9204ec1f99555107e1e7412e81b503bd01ae5218292809f0564434880d21be0aca00ec04f00da01ac000806f00e218c4962801c811728e439240818c7a104a03ec5290a1602fa027c04f118e561c0d688a70a2e2282027c04f0e6222c2027c04f00fa279c447407da61a22e46aa88ad0b1a01bc32280710b7e013c44b81dd204d017635c94410de5014e99783f122b2083c36b86392b9a11bc44281432afa021a028c58d05e2563c2e1404d8b362fba025c6b512860e5a023c61704520e92021c6b5045a11dc07c8e608077183cac24037855e0d9411086212ca61634b2081dd02a64f8c41a81190e8257d40c840338406081c325402386a60adc75340198c4e109a003c6750d05000e8208003006e410a001c0071fa64e6c82080071fa600cc7ca812b00323cd400180db0a723db40769035038e40b40a7802310aa1dd43b787ed0f12066c1cc80df0a6214ca011c0331f2a14e47b680071fa6036c0958023093a006c112819a806700cc7b685392086410401bc0071fa614b4011813900c212742834033800e3f4c01980db208100ce01980191e6a061c7dc80071fa605a46d94033800e3f4c00c8f35030e385c7dc4019803212740038fd3007641142418f6d006e03340198ebf1f2900ce01d8019093a001c7e9904509063db401b80cd096a11fc81d9037086a0f4c007878f1b65006601d80191f7200cc70f8f948077001c7e99043027200dc011852d1b3e1e34403904107c2135c24e8060806f001c7e98023006e410c296801b093a4104296813907c2135c4039472806f00647dc80331f2a40d402680010d6a001c7e990450166008c2418f6d02ee40bc820852f0866006c25b84b1252a374419d80fe8067001c0598119031d0066059800702a6062400c8047000e3f4c066904501e604f40038fd30906122c8219037024e14b41ee849d1401006602380071fa603340218023208a006401d80330906122c7f5902d0036410c1459037006e07fc24e83dd091d011e0038f6d1fa60274820403b800e3f4c000816d05c640ba019c0071fa6120c410401982a6001c7e980011cea05b4174902e800f02dc7ca8003000e410c0a680191e6a012c0708959010e410481d83ed095a40dca7487ef0ef221541d84019803202dc05981908033001c82183b103063cd48208e13000e410c05b8f95000628ac81d805107d21fd2003c0b71f2a001c7dc9041001712942958a06800f02dc7ca81831e6a001c02e8065001605140a58f6d205a09dc4318207113640ec8238011836e511a005c0192af2002c816889b05d20de2005c0192af2060c26480b70006008c7408837143a3fac10081f5208e401c820852b00c212fc4c38af3060e0bfc2364007816e3e542528007205a06a40a580192af20b0c41b8097206a060c79a80b71f2a12940978045000600cc08e812100220c04803890f07a2002c7f580371df2032c8d34033816e3e54252812f0006008c3bc880b274e132403084d709de0f440434019816e3e547b6803b2081001e81a80b71f2a04bc17d81210eee1f0c18982c3000255e4776400383e6011c1858007208604ec0019035033a02dc7ca84a5080a0c540af4003808e0c2c1bf8047000e) (q (ReplayFast.packedGroup 6 0x2ce06d9072814f003c0468e1f0cb9003e0079077011a3f5409c849d0a5a029c83483dd09ae201c3c6907301b60682053c08d1faa003c83b852d093a03f4053840920e604e406d8e68814f029c8368389011a3f540079077027214b424e85c50d6241cc1f084d71006201c059878d29d602347ea813920f2122c04a8114816704d40468fd5001e41dc2968f3d019a029c83684bb093a03f43ab881926ba02e42938fc104b61c9c0db8bda814f41cc24e80fd001e41dc1eb808d1faa04e429684d710061f9c1d9856b088241a440487ed074e446475080db0166117c0f985910c8a41ec26190bc801f02347ea8131011a3f54839852f01b6029c25a906d026a127407e802d0cba061c79e800f23e104c609885bc814f12d483683d3014d04d6046945681fb023407e842b20e614fc21781c481fb03f4087806081fb03f4087c08d1faa14bc83940fd893a03f40468fd5026a41dc8398433021e3cf40c380aa826b12d4836842f20e503f607e8054821f036c1f08a0081fb51bc0468ea10d6a41cc217906d13160f9a068c52d20f2120c83b408da0e6023421981851e790236750810f03023f04079808d20ee41cc1f0852b01fa12740c28f3d01a24d743ad87d9100e41e42469467091641a426b94f9027641b482682db07cd043e046907720e63de409a81db030a3cf40688433030200047e082c301de4d743ad8767021d076e0d6808d20ee41cc295802c81fb06040469077030a51bc07e810b20e50586047875b0efe53d428a8160821714ac03040fd8a523f047bc80ef20ee04d479e907301a210cc9ae875b0ece03f4000810c81fb0b0c97e80a10215023604680eb8a6a41e2046c1811f82023425a906d093a41cc0c28f3d0862029e834847f20f1023609f812703023f0407e8f01011a03cc7bc8ec901d606144868f3d0196029a0e2ccd920d9029e016817d0a32144c05340fd81d606047e08185121a3cf404780fd03b61e043ae802d02fa41cc28c8ea481fb41940c28f3d01ca03cc07e8001003601a4177819d042607142aa80ff2741076e0b0802d0a2605f20e2c25b04d6554480b41ab83fe4132038c0712bad069e15d82ec833b053c0ce8500807b13ec01e4013806a15242a38012824715242a38c48822b036c0e2404b986e0d345f6402d803e04541ad804b150a00b456c930d0e5a131456b803714dd045600f926100c1007e537801f06b6048c08a951d15a904560168ad915be012c542912d10f61cf49638114803f012c5428115005a2b642fd8adf08160d1c30e812314de007c896831d10fe21ec412873d04ee57da091c04b150a04540168ad90bf64344132812306b60fbc2058ade8247296408a802d15b2012c8688265024637f4438918f21de279c26281d72b961cb456b4123822a296434f804b21a209945428adf195229ba025c115005a2b640258adf258a296434f8a6f2a7e0ce4039d62f1d69012e98692c5022a131434b802d15b229bc52c830d00960d6c7b58ad700e61cb456f4073805a2b6426281150d2e4eba025c355051e45dc4d38554805b01840168a6f0e622b7c237804b06b60ce40398ad703ba048c36886a7130e0ff42b282a9089d048e08a84c50d2e079438f887b0b0e162c39e9267034d01ce030802d14de1cc456f804b067211bc36286d70e222964091887d0f72206c0d584c5267628cc03941ab8b421592091c06114de1cc456f833906b62b1c0f28523098a4634554404b805a1cc45ff80c51d6900b603081ab098a1b448f686a708de22cc4c387230aca076c4c69307024616cc02583cb005906ae3988da8813b027411386171d8a094405781cf00d9069e2e58a9882df206c3f286b52d821a442ac40c183ea0304868822f035608c42fe84090472148c5678a6d06122a0c387835504ae4bdc0d3828f22ee58e40b7425794da0c24541822b06aa0d6c19c91630a1e4f9c43f8acb159224344128611067a065c1c6858722a908e60fa80c121a208bc0d5823104722bea118c23115f908e634b861f0bfa4fcc43887f3104a54bc47c864907221bf457442318a462b420d5c22f046213d429f81ab03b6333a118ceb5045f4c34396822f21a204240608231098a14545674231893a08c408a88a305ce2b5a118c46f0daa17f411c84c904ae15142c686bb2b7e2124422881b017a1b8434a869b082a298416c9649046108e621b83a70472095e28a8aca84731aec11c422f8c8a04240608257045e2ae212bc51900c108e62fe858d0526563cadf40c181822acc12e86db04ae111406090db156508c68758438818308e412b8ab514d2111413e823101820d6a118c23915621a5cb5640c184622ad430e8239156207d42fe838d0c9a161c2c68285155a4f541fd8ccf10260304131427d84722ac434b884a84af08e455881f50bfa49a4396835b155a143c534423989564c3475a41f5889608e455a81f50da629fa0fac44b04722ad4934835b14d21cb455682570812265c4008a5309fe07d455842398812265c225823928b22a9212ec65f1561095e2258241a1a22aca11cc44b0a422a9a08ad0d115b902ce06d842f2969001e18e84f518de0c3c284827d0dfe504400381151b7a0854059417d84722afc0be8731158908e611c8ab902fa0424562423982fa2b14a718aa50a2a2ada0bec24104722afc12b8aff02fa58f455c851d1549) (ReplayFast.packedGroup 6 0xa60d6837306ea0a1403281450052000405c808f051e0a843578097067e003c033946f030a033494a80a508de138cb43958900ae13144ba8dd510d60234472858700e9015e02b80d1052a0d340ab81590a2a10f46df40d183ba40745bd836b06ca23a465a40a5840e0d34052405780ae434c7778fc5203a05640ee820e819b48cca3740cb88de138c1de831081730d84014408f80520604000837306ea023c0334029817201940a281ad06e600a41ba828f012e0cfc0338185018751bc05dd5891d6900a6032814506ea015408b80670052032a05cc72d00ca05141b98375252a51bc033820b03da341c87980291d45019e10480c280cb019c1b98375001e019405d8209030202e40b88fb505f23ef205cc37500ca02ec104818121ae0dd41b980651e06003c03380b90e5a434414782a106b6339c1b2879914a20a5405982cd058e077494c8a5e817701941b98273019a034419e80bb01730a3c1ad8339017103460de80ca819b0dcc1ba8001011f0a3c19f406586e6003c0d2806701d20dd482982c701a2082c04781811f4e033454b80012bb20192066c4a5095a421c4ac907c811f0344066806706e6003c1ba9053058e06b40438fc5005a023c7d38a970176064413a851b01a502ee396828f21e1023e1ba905306e6003c41987630eae06b401682c7026606147a1808f04be144c28a851702fa02ec94a825b01a70cfc53140d1819a019c1b9800f06ea414c16381331d5206b4061901d030206140438fc51e8600b40778833011e097c3b187670a26145428b90890eae05840be80bb1e0a4a540ee82471d6a18e457840cd80ce0dcc007837520a60b1c0668195018503361ba831700020dcc486819728d206940d680e9041609cc580827503da37c41a0833d22da0ee40c086850d22295c0bc84c723ad032e1478b0081671b34059860c819307ec33e8685016704f437c40a7a70e0542033c0671efa0dd417c8f7280cf3d9c033837306ea02cc0538f7c816703a409f8df10416000419f82ef13ee1a2c3428691000a0ef402d84bc814f029c05940b986ca2a42059c373001e019c0c08f5b065a0dd47b9827306820bac7b282c514a1029e147938680cf3df47ac837500cd023682990870dbe422a044c67d19c5021e7e281711ef90196782817b1ef901262798096808f313c1a68bf4808b03041a440438c42186c5b740098b2618742ff86b9258e4bac8f5807508ea21c4437886907ba07f4412881b0b720e34518914101ba04ec162800906d61d62020c6b906d209b4afd40398756002e01c94eb0c2e024406f80010d6a3b54023818b034a01047e190631f4a05c47bd804525aa002c0da80970632073c96088792822023403280428017349483f83ed00164212022d4eb0c2e0a3c9ba82e506f101067e49079065a00e40008047269e53ac30b80411d3a06b40d28087018a012404e81ad0e4e024406f94eb11ee028c02240878e4e083c4ba836b0a2e2faa023c1851d39010674e832d1daa000401c934f29d6185c04880df0082028402380a71612022403280d7010d029e960804906ea0cfa044d34f0082011c35a94eb011202345cc81e921d62592046c0f9035d0226584934f0c2e1a14043cf19044e4dd47268964808f2594a7189e725a901061b1934f0122010425f84c9008e0d640434047a9d6185c36a86d10dae32d46598295193e32c44a092d526ea5abc2bb91f6808353ac30b809101be019404386d700824b54892828f044e4dd4acc964680831ad404880df00ca035c21294eb07fe10ec0238041038d021e06b83ce80cb0e241c54049a58209d40df4045810a138c07d4041812210ec08981de80733f24788816b1e1605cc044800105860b8c0c283731b2500d62729306802300e466d400f802241dc00784951f4202247bc80ed025201043b8876529a6136c0864011801e3e840448f7901da012429480871faa02cca598035002241b201ac049010e022483980c9006a01947ea80b30a52003c7d08f7901da04a421784ad1456047479e877529d61fb4a7d40118112021c064803507d2004412180e701a606ac7f94011806a000c0fb820503fa405c83d80111fe500d602480871faa02cc294800f1f4202247bc8129006a0114839808d0e921e340f3408d8092021c7ea80b30a52003c7d080891ef203b41ed90692966021c044847f0dd1021e0758049801e3e8483980891ef203b409480491faa05340468001021a336c3b18769093a12b43b7906d07d21404043904d02364192046c14d001e3e8483980891ef20b0c68b82cf0ec61da424e84ad0ede41b4a5483e90a02021c8268f4705fa0232024c0ed01b614bca5980490035021e0078fa101123de40948035008a021c37a800320f603741f18eae81130224839408da22a405a044c58320ee14ac83b83e1001e3e840469079014e120c83b810b001e3e84044848320ee04bc24590690306142424a8f3d2c72032c78040a7811202e4053858301263c040078fa120ee04bc834849d03063cf483980cb819614ac21985cc8127024cabc40b9814e41a42c1907707ba003c7d0812f093a3f0407880410ef2202c26b858302fd029e2459078811b37247e040899faa03442c18fd520e6003c7d09077092a04ac0aa400f8112023429f810f001e0182044c10f001e02347ea80a728de387c7bc80891f81)))) (q (q (ReplayFast.packedGroup 6 0xdc0d483271102042c27180cb01d216dc11d90aa814700140d281a900da046c1098001049e024443c822704360014072829d08ae02d4440402180e600dc0d48029004201aa04dc037000a07440da407386e200dc2af83ab035a00b494a807320a60d540938afb14f60c341ae80f080e74a541aa807308ad021e17d812d04f5012e03382a5163d00de0028185009600dc1d580fa806f026c0c28005009609e40438181035a0694051802d006e115c1df8eb4814700a40c080012b42026c0c28005009609e418e929501520a9405140a9835a0604ad08185000a012c13c809b010e4a544ba93250bb2177c22182a51db5028e052800e813706b40c280050096018413c809b29c60a949d0409b80c209e415281168097028c1ae804a80b3240c14a404b834a02a40438185030206b400281a90002026c0ec804b00da078c02c8eb48137000422b89e9013502a6934872d252a03ba051c10d270e061400281a9049e0f043038028813707c475a960903b10166092864102f209fc25a84bb046602a2025c0851c0a012c4d78eb480970fec2f880590c7605d436b83bd0136012c05184bc810f04ac000812f019e06140d4811b010e1554970955109c611bcb434087830a001409580010302568406781ad010e0fbc0874131841e1f745b5410f84f23f14098800e810f09e400095a1010e4a540878fc50263127c0984087a8de021c0874131841e05641a68b1316be2d74184865f16b504be0678028806f498401b835a824f145c59f40378e62538c986812f0e5a049c8bd85e9068204c428a8a69155e2ab453f8037156104c65418acf14da2b3401b8aca824f049c486817c825f14642898aa6825700140c280cf021a0d6c0d4849f005208349c381e902430f04127410d830a1552067c35d0002061400281a5019e4a54934872d024203be7178126819f00140d68181030a0dc41ae800100aa000c8298fc51e863df475a80cf01de04cc215935d0eb61d9c0864121893e0d6a08ec11d188630940908c170a2e5164617411d8242305c08e942f187904a61ae800e8243309408e8c3d0e621484621411d824230bc08e8c4329c64a546048519182d048608e8109188504760948131185e04844348a7102564c4461f811d08523102090c121026230ba090ca7102564c4461f85b9103e30942918c09025e2c5cb1a8bef21b6310434b8120825f067c1d48c3a82434fcc437881b10e220942fd8353025e04c46179311187e04840d69167187504c628b8c24825f29c4095cc170a3602fa094c00114e104762248a7082370c6c18c806c822f4fac4e441158be608dc11a8192808b0114440407f917600b203cc07906e23d3203cc1ad000a00b41b8800f00f20c6403f8371121a084c86b950f2a6e4e5c206407f81761b6c3fe834b095101e636d814b064e06b4002802d022a01e436d87272c5e147422240798db606b40a58005064e04543fe8697036a1ad41b8802d0d721c9c185835b08aa18acafd807910f61324265873d02fa4bb41a4839f0c2e48849b292c127e60b940cd807f11010456ad092f7257a060c1ad87d30549042e2cd81530d6503f60608aa281f709e4152835a81e704dc32d40f1800202ea075c0050005026e119809b082209fa073c00501cb039c11580eb06820394a6f963928d24b14014890b074201aa075d0d701ce039411594df01d600a2076c21920b503ae0a58213258a0c9a073c0e7005103a657691031431039e1159415049e06e419e40df81be33fc2898cf281bf146414140db86922a8a06bc0010d6a12642398471000207241ae82b12b7a0ab2069c16d0a7d034620b8a7a81870d9c15786c50ba102ee05d8a6314ae030c066c517005903261e28053097d030e52b80bb14c61484a2c8a54817702eca718a5281774a543988a5d002e02ec3c9802c81774a5428c8a5481732a840608af481670d7418e82a107021ad40b486ff0df226fca0881cf0369023e0f08e7c80ff001414640658d36278202dc6991af501462009412809b1c3c114404b80fe016a014c379000a0dea004c4f909f601b2002c0050e5a0dcc0078029035a0dd414294e3252a4b74030800900021ad405982a10d5e011c0258c4b05ba311460f8c0f075a0142025c34d052a2f9c1648bf280130dcc00292dd252a05f4396802906ea002453994e314d20eb435a80b314ee434453c8285051e0a8421c8a750bf60ad2004c00521a20dcc96e800f00520232002c06500024b14357806500020b0c0d2800506e6003c01481ad06ea012c14782a1012e0cfc1e8804d069a00245fc404d926e24cc62591ad20a63e9c80e812d03f21d1c22c90828013003c35a8285069a083c5f9862b0012011c06482ed24ee07045f791eb0b0e146c4b386f88013245c48980750012161c0264065805229ec01481ad12d900160d68005030a0dcc0078065032a04fc0148375011e023404b80c305d5023e0d68005030a08440da80bb05bd02365328a4f069629e2032d0db051e001415083730cbe439c014828514f629c453b8a7508aa4fe202bcb7515f5001600086af035a04fc00081812b4206141b9800f00520dd403282ef1bc61a2c15d81b5051e015c002406581e606b409f8001030256840c28373001e00a41ba828f012e51bc02bc00109c6012c19f81bf00ae523c0c783b7005d015e2888bd72151) (ReplayFast.packedGroup 6 0x64c03a80bb068e4fcc438886f10d21e9c8c788250f72206c86f808d118a2a4453d82af01160444b17835b0c420884b2080a91082017431c8ad307ee1fc40ae815b16ce151c091801315d209bc13881d30d6618446528285093637d40aa820302bd023643485b929c6187435c9141011758bc22b40858c8a02e436d94e30341017602e8af080eb022c1a58075052a1cb40bf808d14fe2a0c28b801f2d460212046c08b069601d414a872d09be05fa045c07502a21b6c39681a080eb0b0c04582c30ad6028403a817f0d364a640eb89e706b6077404640a18d3617ec050964b2b590286161808b861a023203ac1510116163435c86db0c3a05840ab8075141202ec1ad830d28764a6429183a703ae337c120408b82a2163436d869b017601d639381570342282429d405d8c3a0c24449889514e6163405080750d2e206cad6830b0d72163405e813b0c3a20c4ae183d72b9607e402e87b101ba022c1a38028814317ec30e869706122254449805d06b616342a28705109221bc43e8db7071a1c54379828506561d34b18842d14d1011e02394e3014205b405884c50a2a04fa050c001050a0d741be804706c20424262800106ba538c01080c301420d3400740a18a3231ca023c001258a011c0d68529014203ec2404047898a011c0998517027d011e000835d001e0d34659834d00020d74142837d005206a40d28905008e042c18f953e8193574457d40c3958202fc06194e30555030e0b58d5d019232041a680c318390326000816b019221ec39e92c7124e3532064cd5d2a8e4bdc5a840b1a4d214a494a872f06420284398872d29c604240d6853f079a0d6c0648aeb03ba2abc45a84670161032629480a114e902c680f842f2045026ea7181610a3e090203bc0d115f5016653d802d063a0d7409b85ff0a862b4c9638871231e145455a822d23d607041308ea72822069c548868b057258bc1ad82210c4220743f88af11546185c058405386ba154c02b8afb026e17fc34e816f151100c65f2814518ce25cc0a28c67021e00c4029829501e6317448181b880a7059cb5184cf028a026a018cc590062133c0a2852118cd00c6630814518ce316428b8c5b01b2161c07a8c6301e631740b3814518ce043c018932f00b100c60108167028a319c0878c6101e631742ff869d00620a6403b820f18b628241c18053052900c601086c5079606fc107862b06d628249578295068e168c0648031070106fe062819f05fd03d66308167028a319c07a9163041e0a8406286010b42325207ac0f318ba59b408740f381e6318c0b380f505a6318207ac0f318c6051463380f512e506f634b93f32caa54fa079c0f30b3606fc0a28c67021e1a5c0de82950b3a54fc63040f3828a319c08786970d8a2e2c0e28c610bf618740df80f3255d06fe0b3814518ce0dac0df41c5ad8e059a0dfd62f041d041615d8104837b54742cd8331041d06e607a8c6280cb1ac40324167828a319c62a852318b1051662c94e318aa4a5428f84ce81eb04243c984eb0136133a079c34f14f9026e19b8c66801706a40d6800a80f300140be89a300f2286417080b48017002c00281450135038e98682de813700b404d82df002e538c55f80a58a322aba049c0df13b9002e0498029012606b40008487000a002c172831d0906108470480ad10f1002e0059639013f53ac01b8190813703cc199400b8126120c04d81830015026e2418487012602fc2948029013643a2049c1ad090600041a98061028a00140dc82e904ce0eec23e81bd01ea029404984f9001200540b393bb013e0f0c242821d03e245cc47b4093837206f40498487028a001432790e8814b00dc00280010d6a4c3439694e324d2389c11181ef01c602920dec3bb006e000400282f48373060c241803881f7142429480bf035a03ea0dbc8b501f105562ee85f104a104e67d790ad036e12740108fdf0272055485441b7806e3b1a0d5d33501f9010e8688042808f4344023408da1a2023205cd0d101710686868899a83374344b224197a1a2359a0cad0d10495064e8688f1c811f43440474187a1a221aa0c2d0d119cd05fe8688b6c82f743442b14179a1a2307a0bad0d118e905ce8688cf682e3434457c416da1a234aa0b5d0d11ab505a68688d9a82c343445684157a1a229e20a9d0d1158505468688aee8297434457a413fa1a2360209ed0d11a7504de8688afc826b43446074133a1a2371a097d0d11a1d04b68688d20825743445a34129a1a2355a093d0d11a4d04968688dc4824343446814117a1a235f2087d0d118c904368688d1881fb434428840fba1a2515c288404989ee012207cca9301822aba077c0f905820e5a074cab515e20eb456240e5823600a2067c5450c461fc2032c81b0f66105c7dd806481970d34094400dad420a440068319138a3b8201fc7170e32198c33285c9007e0cd2054c6212af5022e2fd808a814b159c14d8b0e8147390c569409b829e1bd432740858a4205f2039c9990059011602280fd110100860398029004201cc00281a50352021404d8001278203ea04dc00f252a4b14357855501360a9405280fa8137181c9c38120810b01cc94a8021014602140028037034a06a404d80010d6a138c25f8dcd076e48849b282e503d622dc127409b835a00b403992950042028c042809b034a00144d385e70006)) (q (ReplayFast.packedGroup 6 0xae01d804d0056012486281cd02862302015c03b007a013486390c524ca085401580830b7e18e402a402ba18a073493792650746183c327802b015a579a01ec04d218a499410a83a30c1e0e84028803d00f601aa028c06d015e579a01ec3a300790136863803b009a49bc028808103b1015620980518002001a026c107218e00ec93283a3218a013404183eb00aa442c07b8071092607041a28051003e001c16a837680e3092411e8343030a003a026d0c5039a499410a83a30d62013428481430922052404281c280ab43140e683a3035e01c2028cbb11772147c5d2404d8076024a024c509012500ee86380490e1e11bc93283a30d6200ec36894b924c60fd40a384f08077012423790c524ca08541d186b100a2125c01d86850dae16fc041910b04560d1201dc3a308de1ac4028849700aa1c3c932927b009a0e5c2da8083057a00ec2ba817680a31c3c23790c524ca085435884e309ce344c03686d7009a0e5c15e8177015e3ae2024d0c70092014493290c50d620e8c86380730e5a344a039c46f092e012438686d501dd014686383a30d621b4427294b906da4a92024c01f000203c402e8a7512be2bda00fc117003e05a40bd8515024a538c093401f8162049400f84ab1432008429f84e909da066c00f8021001a00040a5401f803e04940948521022d007ea718127025202c428c8168801300a410b8049003e053c14f92c5012e0024129401f8092007c01492df269e28748b74049803e0a3c22b9088803f0a3c0148049000e115c00f814f09c6025a00fc00528ae267c00f4049853e0a2c238821725be4d3c50e804901fa01441cd8089029e2562024c005009214fa034c52928ae02fa017c029005e0dfa02cc021000d00be017929500b100be017805986aa0eac0034057830e1a5c14a81a31b2e25ecb16402f86ba00041b780bb24660d5414782a100ba0d6c22b8881202a0682013c0210017015c00581ad01c5002e017800b00ae001c18b81ad000a05349d18e270c9e0d541f483ed01760a2c4869469004e11c48fe8e29031e06c43bd80731bf5015e017800106ba00a2017c1ad0042053403b8e27050225649d1805700b200141b889bf00c200bc03c808d0bce2434a348165031d00be04d837100ee4e8c1f6814d1c4e0a044ac8057000200bc4868115223500be9d183ed0016035c23c8001000a003c01b814d1c4e0a044ac80a300a200bc0828069030611a49c388b501fe0a9408040a380620d340ca409b80ae01dc9d18005137e01841f68e270502002c02c8409011a03f406b408d829a256403c85e7030603fc0db407783520c8c004405780ee015c1b892dd000d01de00293a307de26fca71801701bd016610d83f10369015e18e800080a70c741a98028808b02fc003c00702f9004e02e800702fa004c57d931114f60abc022845706ba0d6c18e86d100b22ba4308859b03a6133493b858705d62bc4345869127c6335c2c24045800e05f40098afb2622547402c8ae880270d740228ae9001e004c30b813700a60d6c9ba81c104b1014e53d86bf00ba0abc36d835d008a2ba400780130812015c09b86970bf6231431080530a12452c468847525d62b4c0168287051211ac26984d1023d011609b86970bf6026c02e4007808a001c0468afb01462bdc03b835d001e004c8638045000e1274046848915f6028c57b80a5005a132c09b85fb00ae11d2052c08d008a028c0038af715f601dc1ae800f0026127424490c70a12014c574407780ee028e0228007026e023457d8697093a122402e82a12d8a2ad4b3c835b15a611941fc8a7b156a18b411081370e120abc051862f2802550c574850310a1028e55a862d15e203a44a3409baa3a0d6c53d8457055e431c009966e80ef001c0228af7011a2bec09b805d0176065ca8d886f00ee015c308806580ca29ea03bc045000e04dc02e80bb2a3621bc40d8077011b001c02284ab0135001e05e84b9011a01744af80bb000e02cc1af8461011a01744af80bb063a0d741b386c30c3a450c43f887b104a1cf413b8521258e2b22003c08d00ba257c05d80b306ba431c051800700fd028e02e895f0176431c046835d008a1274322800705bd00be30b92c1016e00ba046c05d01460d6c04681ad06d21b0c315914110f601140d0832f01761cf429f941908fe4b1c359811d06122b92051c0452c5e1494222409b934600b2022d30d0e62538c058802d014a538c0228ab10a3e2b3a022c09b0bf602c4016872d29c61a5c35e84cb008a1c54437881b0dc2163428c8aac8117022c05180b8817b14840b040b9805a5564054c1370a2e0582051d55900ba59e41ad84570166232405d408d8a3600b2045c4f501a5016e913929100b5017604580a3005a0174051876b0059022e545808b011a2a42051c6dd0952538c54840a185920a52046ca832d8e1d82045c73115150216057806c808b004c04280750176431c022802d154e1a5c2fd8ac9094222fa042c07501760114016869727e61454438918f00260d1c30b90c71556164c12c81c126ea1cb43aa4045808a29fc26f805d82122a42022c6db02121114051801300ea02ec36d8509218e148c53d8ae90d7e014a009c0130182021432280f90d2e01d405d86db008a4fcc438882500ba0424016405d917e35b4ad48a9a8027538c36d80db113210ac04286970e06) (q (ReplayFast.packedGroup 6 0x4a9b824f272e024401283c9018e53ac00c8039083609540119365076a07aa001c00300560022001c0090306060400082c3007a006400d8017000a008400181d500263eac7a890a7002212947c1801d010e0eec076401d858600a444582e51ff5004e001844d00260fac11d401b804e002200bc0090306060400d8017116a12fc009c0710025006e00480010352039200bc009002e09a401083c6802f00241b8803d003200240c1818100020b0c00280ed2c6200c4046804a801b05d402181208013002400b803d003201640068383006a39e400a897d015614bc122824d00be063407e90c7047e395447b910f0091005e01e80190706010400d8099007a006402c800d090609a407e94cf005e005418c831b003a00b494a8016805b003401e802d25aa10646ec84e313c63512020c01b00b2003493480c5008203f447b84e300be139c04e403f80ee00a2008c4a50021006e006803d0032016435a803f0082120c00a802d02061b5c14080770052006c0ce4041807a0e0c00c403f801a03f401e801900b20e0c01a8015003600fc02f8095005202bc08d403f80b21ad401e8017005a1b64081401b87d2138c21f801711ed0036000803d007e42cc00c801b09ce138c006403f9d8e00f40048018802710fc009403d80ee000418e8028806703f40d580ad00dd00c601f80031d6e02d40dd84a5010d006626283ef030e00640268c9c80331314018834d268a21a486f880d00820c241f780191e2e247c098804f0b3200f401990c112fe029c10f80c5011100c62628697003200c493388710c06251400d846f093a0fbc643852318da038414a82e722ba033c02a821f014e43544ba401987de13140c3869700a232745f68c8700360064a9f81bd0a4625d414a819f18d900662628051193a321c00d8bed014e57bc04b8083261e04c42c38a090031013e2628187069a1664027934480a313140c3804d869a0292019c0610e06148c184897f124619040cf8033186100f60cc8c38806b0e0c24190b2805b001c03b80948033061c00c834d0529006602b8c31055e0a52009cc6902e6300c3128cf8800f00640098161000e04dca2c852102a5004e00c80a9000f004c36980068027004c0354019806a00f40168018807b002400c801301162cfa00cc013003201943698019802600645788051014e01cc574807700da161c8f581c100f1006600980a700ee002402c80b3007a002402e856b15f61a5c569870315d246e42ff96bb00ee004c026937506b629ec00c9651055e14143d0403d8026026c0454013802600d600480068027004c0298013006a0162016c0210a2e515c01640138012016402e929500260d5c02c9295002600f4066405380a61c3c3688021005e0c941fa816321ad02a6054802c80e302e47d484a5213d010e02280b108de1b54396926122f604b4021812b0bb2163405b94c309820e9c89283e90992282c08686b100e102de08c8135055e38aa058c0b1025e144c0b940a580ee003a022c6d329c6029468092950186146402240a5816213142899295018501ee03d81d500c101ee010818a80134b1400086d300ee00ac004407786ba0d5402c4075809a029c1ae807b005201dc052853e80cb01ac00340598002001c03a805901e20d1c94a806528ae0354016406580ca02dc1ad406580ba096c22b88570f9e21d444180bb009a022c0d0805d04b6115c42b87cf110621d43e480c9244e58cc0328ae8817737f409b945502ad01d6007800101e201741a580bb0002001c0789295032e01741a5807502e212ac06681608177001c94a808b034102e62518fac8047008c0d7401fad6a007a05bd679003d022e045801e816743d400f407d80fa007a053c2a1003d02965d3801e8147586c00f409b8366007a04bd5fd003d024e398801e811b19142364089a32a007a042cb29003d020e201801e81031914514407faafe007a03dd133003d01e6b5b801e80ef0a7400f4073a802007a038c6452b0901b6aa0801e80d750bc00f4063a1da007a02dd25f003d0156319801e80a318bc00f404d8c16007a024c6450b6d00fe32d801e807714a477340198e120062015c35501cd008e2398104803f007c0d680b10a52515c05f800706aa0026004837c803f007c94a802a803f01249628023007e007c50c803b019632c201dc03b1ba900fe44080238056012423786d107fa008c03f801f0076325c3128c32804711bc36883fd09ca1a9c011801f1b3a32c40268723285a0e9c9f28c4d0d920abc57b834d02b200fc4388869063a463c86f8b91066a161c2e7856e809b334c011404980022bdc000807e8077145c011402b8056538c049402b84020182011c03b1aca012410080491a6e008c50c803b1aca132c00f8697184e0134015886f103605048b58bb90b0e1cb46ba805b0b3635ba026c04d003d00ee29480490075008e00f8023009b0144026403b817e2b32011c03b191601246138055044a0d4c18e9525004651bc0534055a5ee089201dc03b261a015201dc329184e018c1b2803a80ab35fc61382af009234dc365961f005501360268c8a80930124028d2c5044901266458049003e01361a68acc809300ac43490df159a322c00f834d009249842c040499916309c00f8d7f0c4a2b32015c01f244e4cf46b7802b19a100f60d69457000d00ee5ac90ef1afd) (ReplayFast.packedGroup 4 0x700ee000c00080a706f900060008003035a00840c18093000a018c47b40058006029c000963900ee002c051400180060014000800900ea06b40024009800a000c03e40058012000c0058077000a0212004c00900ee02aa005c0030bd201fa004c00b0f26002c004853500d1002e0018001007e0b8c172800b06ea007a005c001007e568418e803500310026004800a800b008400280030126027c02d88f68017002ca37800c801700e40c481190002044c09c847b001d0026010800a8007000c29480bf00060024a2b400f9cc6195474e400d80720622004c1ad000700f4006800906e2000c0c686d3003203b485b85d924d203ac023929529c61cb400280590d6a0b0c01b80310102590c038806702f2300c1648c18801b000c01e8045001e000ca71803d00061b4c00c8011001a14640019295007a1b4c00c85150279003600186d3007a0032008c0030da60d340088be70e5a4a5414a82f318d10046001872d007a000c3698019069a0282005c03928de0642001c03d0012008400581a9006e001400184dd0032005400086b500ee00fc08d801103960b9415680fd0c2e004c019931c802701dc004803d0006137400c80370042002c03d800f011e0d3401d40118322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33556 : (runProg 6 (evenMask 217) (s33556,get4 s33556 0) p33556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h79 h86 h91 h95 h96 h104 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33556 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,Z7567,(R u1 Z4 1)⟩,⟨(R u4 Z986 4),Z4686,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),(R Z5453 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2759 53),Z6142,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3885,(R (R Z7785 u95 95) u104 104),(R u68 Z171 68)⟩,⟨(R Z1180 u95 95),(R Z4817 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2174 106),Z5556,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2936 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4293,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5194,Z1358,Z1358⟩,⟨Z2293,(R Z5729 u109 109),Z2293,Z2293⟩,⟨(R Z3104 u128 128),(R (R Z6847 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u79 Z732 79),Z4530,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5316 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2661,(R Z5835 u109 109),Z2661,Z2661⟩,⟨Z3446,Z7156,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R Z7621 u104 104),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),Z4718,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1972 u104 104),(R Z5480 u91 91),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2810 53),Z6234,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z225,(R (R Z4020 u78 78) u109 109),(R (R (R Z7829 u46 46) u64 64) u128 128),Z225⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4847 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2193,Z5574,Z2193,Z2193⟩,⟨(R u57 Z2955 57),(R (R Z6568 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4342 u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1436,Z5224,Z1436,Z1436⟩,⟨(R u47 Z2413 47),Z5745,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3207 u128 128),(R Z6953 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4600,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1750,Z5366,Z1750,Z1750⟩,⟨Z2697,Z5851,Z2697,Z2697⟩,⟨Z3503,(R (R Z7256 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3809,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1113 86),(R Z4777 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2026 u104 104),(R Z5497 u91 91),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2848 117),(R Z6334 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4045 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1282 u91 91),(R Z4873 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2238 u111 111),(R Z5672 u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3010 57),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4386,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u95 95),Z5263,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2506 u104 104) u128 128),Z5797,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3339,(R Z7007 u95 95),Z3339,Z3339⟩⟩,⟨⟨Z864,(R Z4629 u109 109),Z864,Z864⟩,⟨Z1803,Z5398,Z1803,Z1803⟩,⟨Z2718,Z5869,Z2718,Z2718⟩,⟨Z3583,(R (R Z7361 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3861,(R (R Z7735 u95 95) u104 104),(R u4 Z155 4)⟩,⟨Z1132,(R Z4797 u78 78),Z1132,Z1132⟩,⟨Z2056,Z5528,Z2056,Z2056⟩,⟨(R u57 Z2916 57),Z6402,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4238,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,(R Z4889 u78 78),Z1325,Z1325⟩,⟨(R u106 Z2269 106),Z5698,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3073 u64 64),(R Z6727 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4482 u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5292,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2607,(R Z5817 u109 109),Z2607,Z2607⟩,⟨Z3390,(R Z7089 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z940,Z4654,Z940,Z940⟩,⟨(R u4 Z1836 4),Z5416,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z6038,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3637,(R (R Z7488 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3729,Z7578,(R u1 Z10 1)⟩,⟨(R u68 Z999 68),Z4694,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R Z5458 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2782 117),Z6162,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z175,Z3963,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z175⟩,⟨Z1192,(R Z4821 u78 78),Z1192,Z1192⟩,⟨(R u106 Z2178 106),(R Z5561 u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2940 121),Z6514,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z452,Z4302,Z452,Z452⟩,⟨Z1367,Z5206,Z1367,Z1367⟩,⟨(R u106 Z2385 106),Z5733,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4540,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u65 Z1689 65),(R Z5326 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z5839,Z2667,Z2667⟩,⟨Z3469,(R Z7198 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R Z7637 u104 104),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4725,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1976 u104 104),(R (R Z5485 u91 91) u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2820 53),(R Z6270 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z250,(R Z4026 u78 78),(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),Z250⟩,⟨Z1235,(R Z4852 u78 78),Z1235,Z1235⟩,⟨Z2198,Z5579,Z2198,Z2198⟩,⟨(R u121 Z2976 121),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4350 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,Z5230,Z1447,Z1447⟩,⟨Z2454,Z5749,Z2454,Z2454⟩,⟨(R Z3233 u64 64),(R Z6967 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4609,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1771,Z5371,Z1771,Z1771⟩,⟨Z2701,Z5857,Z2701,Z2701⟩,⟨Z3543,(R (R Z7277 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,(R Z7688 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1119 86),(R Z4781 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2032,(R Z5503 u91 91),Z2032,Z2032⟩,⟨(R Z2880 u64 64),(R (R Z6348 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z334,Z4190,Z334,Z334⟩,⟨Z1302,(R (R Z4877 u78 78) u109 109),Z1302,Z1302⟩,⟨Z2242,Z5677,Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z6682,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4402,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1506,Z5267,Z1506,Z1506⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5801,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3353,(R (R Z7015 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z888,(R Z4638 u109 109),Z888,Z888⟩,⟨Z1814,Z5402,Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z5958,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3593,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3873,(R (R Z7747 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1143,(R (R Z4802 u78 78) u91 91),Z1143,Z1143⟩,⟨(R u57 Z2099 57),Z5533,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2921 57),Z6422,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4246,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,(R Z4893 u78 78),Z1331,Z1331⟩,⟨Z2273,Z5707,Z2273,Z2273⟩,⟨Z3086,(R Z6775 u46 46),Z3086,Z3086⟩⟩,⟨⟨Z653,Z4493,Z653,Z653⟩,⟨Z1568,Z5296,Z1568,Z1568⟩,⟨Z2611,(R Z5821 u109 109),Z2611,Z2611⟩,⟨Z3417,(R Z7112 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z964 u91 91),Z4664,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1853 68),(R Z5422 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z6082,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3644,Z7510,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R (R Z7587 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),Z4701,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),(R Z5463 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6182,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3988 u78 78),(R Z7806 u104 104),(R u65 Z202 65)⟩,⟨(R u86 Z1212 86),(R Z4825 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2183 106),(R Z5565 u109 109),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2944 121),(R Z6534 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4310,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1404,(R Z5213 u91 91),Z1404,Z1404⟩,⟨(R (R Z2398 u78 78) u109 109),Z5737,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3158,Z6899,Z3158,Z3158⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4549,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1712,Z5335,Z1712,Z1712⟩,⟨Z2673,Z5843,Z2673,Z2673⟩,⟨Z3475,(R Z7223 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z35,Z3787,(R (R Z7654 u95 95) u104 104),Z35⟩,⟨(R u117 Z1064 117),Z4730,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,(R Z5489 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2834 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4036 u78 78),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R u57 Z1250 57),(R Z4856 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2219,Z5583,Z2219,Z2219⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6634,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4359 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,Z5234,Z1470,Z1470⟩,⟨Z2472,(R Z5789 u109 109),Z2472,Z2472⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),(R Z6978 u46 46),(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4614,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1788,Z5386,Z1788,Z1788⟩,⟨Z2706,Z5861,Z2706,Z2706⟩,⟨Z3550,(R (R Z7292 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,(R Z7703 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1124 86),(R Z4785 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2042,(R Z5507 u91 91),Z2042,Z2042⟩,⟨(R Z2885 u64 64),Z6370,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4210,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,(R (R Z4881 u78 78) u109 109),Z1311,Z1311⟩,⟨Z2259,(R Z5683 u109 109),Z2259,Z2259⟩,⟨(R u121 Z3028 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z595,Z4410,Z595,Z595⟩,⟨(R (R Z1526 u22 22) u32 32),Z5282,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5809,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,(R (R (R Z7026 u64 64) u104 104) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u86 Z903 86),(R Z4643 u109 109),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1818,Z5407,Z1818,Z1818⟩,⟨(R u53 Z2731 53),Z5986,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3601,Z7429,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R (R Z7755 u46 46) u104 104),(R u68 Z163 68)⟩,⟨Z1155,(R (R Z4807 u78 78) u91 91),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5538,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2928 57),Z6442,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4254 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,(R Z4897 u78 78),Z1338,Z1338⟩,⟨Z2278,Z5720,Z2278,Z2278⟩,⟨Z3093,(R (R Z6792 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z658,Z4502,Z658,Z658⟩,⟨(R u96 Z1644 96),Z5306,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2635,(R Z5826 u109 109),Z2635,Z2635⟩,⟨Z3424,(R Z7124 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R Z969 u91 91),Z4670,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),(R Z5426 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),Z6106,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3671,(R Z7525 u104 104),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R (R Z7599 u95 95) u104 104),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),Z4710,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1959,(R Z5476 u91 91),Z1959,Z1959⟩,⟨Z2806,Z6214,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z212 65),(R Z3993 u78 78),(R (R Z7817 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u96 Z1217 96),(R Z4842 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2187 106),Z5569,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2948 57),Z6550,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,(R Z4326 u91 91),Z493,Z493⟩,⟨(R u96 Z1431 96),(R Z5218 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u47 Z2406 47),Z5741,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6931 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4590 u109 109),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1738 u42 42),Z5352,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2684,Z5847,Z2684,Z2684⟩,⟨Z3493,(R Z7242 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,Z7671,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1105 86),(R Z4772 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2016,(R Z5493 u91 91),Z2016,Z2016⟩,⟨(R u117 Z2844 117),Z6310,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4040 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1270 121),(R Z4869 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R Z5655 u109 109),Z2230,Z2230⟩,⟨(R u57 Z3000 57),(R (R Z6652 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4366 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1478,Z5259,Z1478,Z1478⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z5793 u109 109),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3323,(R (R Z6991 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),Z4620,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,(R Z5393 u109 109),Z1794,Z1794⟩,⟨Z2714,Z5865,Z2714,Z2714⟩,⟨Z3575,(R (R Z7342 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3854,(R Z7723 u46 46),(R u4 Z147 4)⟩,⟨(R u86 Z1128 86),(R Z4792 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2050,(R Z5524 u109 109),Z2050,Z2050⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6379 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4228,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1316,(R Z4885 u78 78),Z1316,Z1316⟩,⟨(R Z2265 u42 42),Z5690,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3050 u91 91),(R (R Z6712 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z609,Z4418,Z609,Z609⟩,⟨(R u86 Z1531 86),(R Z5288 u109 109),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2582,Z5813,Z2582,Z2582⟩,⟨Z3384,(R (R Z7052 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z924,Z4649,Z924,Z924⟩,⟨(R u4 Z1828 4),Z5411,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z6010,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3620,(R (R Z7473 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1176 u95 95),(R (R Z4811 u78 78) u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2163 106),(R Z5551 u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2932 121),Z6466,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4278,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,(R Z4901 u78 78),Z1346,Z1346⟩,⟨(R u106 Z2282 106),Z5724,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3100 u128 128),(R (R Z6828 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z666,Z4520,Z666,Z666⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5310,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2649,(R Z5831 u109 109),Z2649,Z2649⟩,⟨Z3430,(R (R Z7136 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z978 4),Z4678,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),(R Z5430 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),Z6118,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3689,Z7550,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R Z7574 u46 46),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),Z4690,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R Z5455 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),(R Z6146 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3886,(R (R (R (R Z7786 u64 64) u95 95) u104 104) u128 128),(R u68 Z172 68)⟩,⟨(R Z1181 u95 95),(R (R Z4818 u78 78) u109 109),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2175 106),Z5557,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2937 121),Z6494,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4294,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,Z5197,Z1363,Z1363⟩,⟨(R u47 Z2308 47),(R Z5730 u109 109),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6852 u46 46) u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4533,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1659,(R Z5320 u91 91),Z1659,Z1659⟩,⟨Z2663,(R Z5836 u109 109),Z2663,Z2663⟩,⟨Z3451,(R (R (R Z7162 u64 64) u104 104) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R (R (R Z7622 u64 64) u104 104) u128 128),(R u65 Z28 65)⟩,⟨(R u53 Z1041 53),Z4719,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1973 u104 104),(R (R Z5481 u91 91) u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2817 53),Z6250,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,(R Z4021 u78 78),(R (R Z7832 u64 64) u128 128),Z228⟩,⟨(R u86 Z1224 86),(R Z4848 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u47 Z2194 47),Z5576,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2973 121),(R (R Z6578 u95 95) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4343 u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1438 96),Z5226,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u47 Z2415 47),Z5746,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3208 u128 128),Z6957,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4601,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u106 Z1755 106),Z5367,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2698,Z5852,Z2698,Z2698⟩,⟨Z3505,(R (R Z7259 u95 95) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R (R Z7681 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1114 86),(R Z4778 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5498 u91 91),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2857,Z6342,Z2857,Z2857⟩⟩,⟨⟨(R u79 Z322 79),(R Z4046 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1288,(R Z4874 u78 78),Z1288,Z1288⟩,⟨Z2239,Z5673,Z2239,Z2239⟩,⟨(R u57 Z3011 57),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4390 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1498,Z5264,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5798,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z879,(R Z4630 u109 109),Z879,Z879⟩,⟨Z1805,Z5399,Z1805,Z1805⟩,⟨(R u53 Z2721 53),Z5870,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3586,(R (R Z7366 u46 46) u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3862,(R (R Z7737 u46 46) u95 95),(R u4 Z156 4)⟩,⟨Z1134,(R Z4798 u78 78),Z1134,Z1134⟩,⟨Z2083,Z5529,Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z6406,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4241,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R Z4890 u78 78),Z1326,Z1326⟩,⟨(R u106 Z2270 106),Z5699,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3074 u64 64),Z6734,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4486,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u86 Z1544 86),Z5293,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2608,(R Z5818 u109 109),Z2608,Z2608⟩,⟨Z3412,(R Z7091 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z944,Z4656,Z944,Z944⟩,⟨(R u4 Z1837 4),Z5417,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),Z6054,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3639,(R (R Z7500 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R Z7582 u104 104),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z4697,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1925,(R Z5460 u91 91),Z1925,Z1925⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6166 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3966,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u1 Z176 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4822 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2180 106),(R Z5562 u109 109),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2941 121),Z6526,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z461,Z4303,Z461,Z461⟩,⟨Z1394,Z5207,Z1394,Z1394⟩,⟨(R u106 Z2386 106),Z5734,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4541,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R u65 Z1698 65),Z5328,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z5840,Z2668,Z2668⟩,⟨Z3470,Z7217,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,Z7641,(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4726,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1977,(R (R Z5486 u91 91) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2821 53),Z6274,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4029 u78 78),(R (R (R Z7842 u64 64) u104 104) u128 128),(R Z251 u22 22)⟩,⟨(R u57 Z1239 57),(R Z4853 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2200 47),Z5580,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u121 Z2977 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4354 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1449,Z5231,Z1449,Z1449⟩,⟨(R u47 Z2459 47),Z5750,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6969,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u79 Z793 79),Z4610,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1773,Z5372,Z1773,Z1773⟩,⟨Z2703,Z5858,Z2703,Z2703⟩,⟨Z3545,(R (R (R Z7282 u64 64) u104 104) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R Z7691 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1120 86),(R Z4782 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2033,(R Z5504 u91 91),Z2033,Z2033⟩,⟨(R Z2881 u64 64),Z6350,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4194 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,(R (R Z4878 u78 78) u109 109),Z1305,Z1305⟩,⟨Z2248,Z5678,Z2248,Z2248⟩,⟨(R u57 Z3015 57),(R (R Z6686 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4404,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,(R Z5277 u109 109),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5802,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3355,(R Z7018 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u86 Z895 86),(R Z4639 u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1815,Z5403,Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z5970,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3594,(R (R Z7397 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R Z7750 u46 46),(R u68 Z160 68)⟩,⟨Z1146,(R (R Z4804 u78 78) u91 91),Z1146,Z1146⟩,⟨(R u57 Z2100 57),(R Z5534 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2922 57),(R Z6425 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z387,Z4247,Z387,Z387⟩,⟨Z1335,(R Z4894 u78 78),Z1335,Z1335⟩,⟨Z2274,(R Z5717 u109 109),Z2274,Z2274⟩,⟨Z3087,(R (R Z6778 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z654,Z4494,Z654,Z654⟩,⟨Z1571,Z5297,Z1571,Z1571⟩,⟨Z2613,(R Z5822 u109 109),Z2613,Z2613⟩,⟨Z3418,(R Z7114 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z966,Z4665,Z966,Z966⟩,⟨(R u68 Z1854 68),(R (R Z5423 u91 91) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z6094,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3645,(R (R Z7511 u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R Z7588 u95 95),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z4702,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),(R (R Z5473 u91 91) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2787 117),Z6190,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3989 u78 78) u91 91),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u65 Z206 65)⟩,⟨(R u96 Z1213 96),(R Z4838 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2184 106),Z5566,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2945 121),Z6542,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4313 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1415 u32 32),(R (R Z5214 u91 91) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2402 47),Z5738,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z758,Z4550,Z758,Z758⟩,⟨(R Z1734 u42 42),Z5336,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2677,Z5844,Z2677,Z2677⟩,⟨Z3488,(R (R Z7226 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R (R Z7656 u46 46) u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4768 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1986 47),(R Z5490 u91 91),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2835 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z281,(R Z4037 u78 78),Z281,Z281⟩,⟨(R u57 Z1253 57),(R Z4857 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2223,Z5585,Z2223,Z2223⟩,⟨(R u121 Z2981 121),(R Z6638 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4361 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,Z5247,Z1471,Z1471⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5790 u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3263 u95 95) u111 111),Z6980,(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨(R u1 Z814 1),Z4617,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z5387,Z1790,Z1790⟩,⟨Z2709,Z5862,Z2709,Z2709⟩,⟨Z3566,(R (R Z7306 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3837,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u4 Z144 4)⟩,⟨(R u86 Z1125 86),(R Z4788 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2044,(R Z5508 u91 91),Z2044,Z2044⟩,⟨(R (R Z2906 u104 104) u128 128),Z6374,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4218,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1312,(R (R Z4882 u78 78) u109 109),Z1312,Z1312⟩,⟨Z2261,(R Z5685 u109 109),Z2261,Z2261⟩,⟨(R u121 Z3036 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,Z4411,Z599,Z599⟩,⟨(R u96 Z1527 96),Z5283,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2560,Z5810,Z2560,Z2560⟩,⟨Z3375,(R (R Z7030 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u86 Z908 86),(R Z4645 u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1822 4),Z5408,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),Z5990,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3603,(R (R Z7433 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u68 Z164 68)⟩,⟨Z1156,(R (R Z4808 u78 78) u91 91),Z1156,Z1156⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5539,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2929 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4258,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,(R Z4898 u78 78),Z1339,Z1339⟩,⟨(R u106 Z2279 106),Z5721,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3094,(R (R Z6817 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z660,Z4505,Z660,Z660⟩,⟨(R u96 Z1646 96),Z5307,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2639,(R Z5827 u109 109),Z2639,Z2639⟩,⟨Z3425,(R (R Z7127 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z970,Z4671,Z970,Z970⟩,⟨Z1871,(R Z5427 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2751 117),Z6110,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3675,(R (R Z7530 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7601 u46 46) u95 95),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),Z4712,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1968,(R Z5477 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2807 53),(R Z6218 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3996 u78 78),(R (R Z7819 u46 46) u104 104),(R u65 Z214 65)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4843 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u106 Z2188 106),Z5570,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2950 57),(R Z6553 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4334 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1432 96),(R Z5219 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u47 Z2407 47),Z5742,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3183 u46 46),Z6934,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z780 u15 15),Z4594,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u106 Z1743 106),Z5356,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2690,Z5848,Z2690,Z2690⟩,⟨Z3495,(R Z7244 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1107 86),(R Z4773 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2022,(R Z5494 u91 91),Z2022,Z2022⟩,⟨(R u117 Z2845 117),Z6322,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4041 u78 78),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u121 Z1271 121),(R Z4870 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z5657,Z2235,Z2235⟩,⟨(R u57 Z3001 57),(R Z6654 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4368 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R Z5260 u109 109),Z1479,Z1479⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5794 u109 109),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3325,Z6999,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z849 65),(R Z4622 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,(R Z5395 u109 109),Z1796,Z1796⟩,⟨Z2715,Z5866,Z2715,Z2715⟩,⟨Z3577,(R Z7349 u46 46),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3858,(R (R Z7726 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1129,(R Z4793 u78 78),Z1129,Z1129⟩,⟨Z2052,Z5525,Z2052,Z2052⟩,⟨(R (R Z2910 u104 104) u128 128),Z6382,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4230,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,(R Z4886 u78 78),Z1317,Z1317⟩,⟨(R Z2266 u42 42),Z5691,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3052,Z6716,Z3052,Z3052⟩⟩,⟨⟨Z618,Z4419,Z618,Z618⟩,⟨(R u86 Z1535 86),(R Z5289 u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2583,Z5814,Z2583,Z2583⟩,⟨Z3385,(R (R Z7067 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z926,Z4650,Z926,Z926⟩,⟨(R u4 Z1831 4),Z5412,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),Z6022,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3632,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R (R Z7768 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R Z1177 u95 95),(R (R Z4812 u78 78) u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2164 106),Z5552,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2933 121),(R Z6470 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4282 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,(R Z4902 u78 78),Z1347,Z1347⟩,⟨(R u106 Z2284 106),(R Z5725 u109 109),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3101 u128 128),(R Z6835 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z669,(R Z4522 u109 109),Z669,Z669⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5311,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2658,(R Z5832 u109 109),Z2658,Z2658⟩,⟨Z3441,(R (R Z7141 u46 46) u95 95),Z3441,Z3441⟩⟩,⟨⟨(R u4 Z980 4),Z4681,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1888 53),(R Z5445 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2755 53),Z6126,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3690,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,Z7576,(R u1 Z7 1)⟩,⟨(R u4 Z989 4),Z4692,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R (R Z5456 u91 91) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2780 117),Z6150,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3895 u78 78),(R (R Z7787 u46 46) u95 95),(R u68 Z173 68)⟩,⟨Z1182,(R Z4819 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2176 106),Z5558,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),Z6506,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z436,Z4298,Z436,Z436⟩,⟨Z1364,Z5201,Z1364,Z1364⟩,⟨Z2313,(R Z5731 u109 109),Z2313,Z2313⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4534,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u1 Z1663 1),(R Z5323 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z5837 u109 109),Z2665,Z2665⟩,⟨Z3455,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),Z4721,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1974 u104 104),(R (R Z5482 u91 91) u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2818 53),Z6254,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z243,(R Z4023 u78 78),(R Z7835 u104 104),Z243⟩,⟨(R u96 Z1226 96),(R Z4850 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u47 Z2196 47),Z5577,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2974 121),(R (R Z6586 u46 46) u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4346 u91 91),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1439 96),(R Z5227 u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u47 Z2418 47),Z5747,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3209,(R (R Z6958 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4604,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1761,Z5369,Z1761,Z1761⟩,⟨Z2699,Z5855,Z2699,Z2699⟩,⟨Z3539,(R (R Z7261 u46 46) u95 95),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1116 86),(R Z4779 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5501 u91 91),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2859,(R (R Z6345 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z327 79),(R Z4047 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1299,(R Z4875 u78 78),Z1299,Z1299⟩,⟨(R Z2240 u111 111),Z5675,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3012 57),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4393,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1499 u95 95),Z5265,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5799,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,Z7009,Z3351,Z3351⟩⟩,⟨⟨(R Z885 u22 22),(R Z4634 u109 109),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1808,Z5400,Z1808,Z1808⟩,⟨(R u53 Z2722 53),Z5871,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3589,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3866,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u4 Z157 4)⟩,⟨Z1135,(R (R Z4799 u78 78) u91 91),Z1135,Z1135⟩,⟨(R u57 Z2095 57),Z5530,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z6410,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4242,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,(R Z4891 u78 78),Z1328,Z1328⟩,⟨(R u106 Z2271 106),Z5702,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3075 u64 64),(R (R Z6747 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4489,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1564,Z5294,Z1564,Z1564⟩,⟨Z2609,(R Z5819 u109 109),Z2609,Z2609⟩,⟨Z3413,(R (R Z7094 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z950,Z4658,Z950,Z950⟩,⟨(R u4 Z1838 4),(R Z5419 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R Z6077 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3641,Z7501,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R Z7584 u46 46),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),Z4698,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,(R Z5461 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2784 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3982 u78 78),(R Z7797 u104 104),(R u1 Z180 1)⟩,⟨(R Z1207 u32 32),(R Z4823 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2181 106),(R Z5563 u109 109),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2942 121),(R (R Z6530 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4305,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1398,(R Z5210 u91 91),Z1398,Z1398⟩,⟨Z2388,Z5735,Z2388,Z2388⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6883 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4542,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u65 Z1700 65),(R Z5332 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z5841,Z2671,Z2671⟩,⟨Z3471,Z7220,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R (R Z7642 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4727,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u47 Z1979 47),(R (R Z5487 u91 91) u109 109),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u53 Z2822 53),(R Z6278 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4032 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u86 Z264 86)⟩,⟨(R u57 Z1242 57),(R Z4854 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2207 47),Z5581,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6628 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4357 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,Z5232,Z1450,Z1450⟩,⟨(R u47 Z2461 47),Z5751,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z6970 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4612,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1782,(R Z5382 u109 109),Z1782,Z1782⟩,⟨Z2704,Z5859,Z2704,Z2704⟩,⟨Z3546,(R (R Z7286 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R (R Z7696 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1122 86),(R Z4783 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2038,(R Z5505 u91 91),Z2038,Z2038⟩,⟨(R Z2883 u64 64),Z6358,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4198,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1307,(R (R Z4879 u78 78) u109 109),Z1307,Z1307⟩,⟨Z2250,Z5679,Z2250,Z2250⟩,⟨(R u121 Z3026 121),(R (R Z6688 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4406,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1510,Z5278,Z1510,Z1510⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5804,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3357,(R (R Z7021 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u86 Z897 86),(R Z4641 u109 109),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1816,Z5404,Z1816,Z1816⟩,⟨(R u53 Z2728 53),Z5974,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3595,(R (R Z7422 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R (R Z7753 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1151,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1151,Z1151⟩,⟨(R u57 Z2102 57),Z5535,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2926 57),(R Z6426 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4250,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R Z4895 u78 78),Z1336,Z1336⟩,⟨Z2275,Z5718,Z2275,Z2275⟩,⟨Z3088,Z6781,Z3088,Z3088⟩⟩,⟨⟨Z655,Z4498,Z655,Z655⟩,⟨(R (R Z1578 u15 15) u32 32),Z5302,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2623,(R Z5823 u109 109),Z2623,Z2623⟩,⟨Z3420,(R (R Z7117 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R Z967 u91 91),Z4666,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5424 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3647,(R Z7516 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z7595,(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z4705,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),(R Z5474 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6206,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3991 u78 78) u91 91),Z7810,(R u65 Z207 65)⟩,⟨Z1215,(R Z4840 u78 78),Z1215,Z1215⟩,⟨(R u106 Z2185 106),Z5567,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2946,(R Z6545 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u106 Z482 106),(R Z4314 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1419 u32 32),(R Z5215 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 Z2403 47),Z5739,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3180 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z771,Z4551,Z771,Z771⟩,⟨Z1735,Z5337,Z1735,Z1735⟩,⟨Z2679,Z5845,Z2679,Z2679⟩,⟨Z3489,(R (R Z7237 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3792,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4769 u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z1995 47),(R Z5491 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2836 117),Z6294,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4038 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1254 57),(R Z4858 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2224,Z5586,Z2224,Z2224⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6646,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4362 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,Z5251,Z1472,Z1472⟩,⟨Z2493,(R Z5791 u109 109),Z2493,Z2493⟩,⟨Z3317,(R (R Z6981 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z823 1),Z4618,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,Z5389,Z1792,Z1792⟩,⟨Z2710,Z5863,Z2710,Z2710⟩,⟨Z3570,(R (R Z7331 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3839,(R (R Z7711 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u86 Z1126 86),(R Z4790 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2046,Z5521,Z2046,Z2046⟩,⟨(R Z2907 u128 128),(R Z6377 u104 104),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4222 u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,(R Z4883 u78 78),Z1313,Z1313⟩,⟨(R Z2263 u42 42),(R Z5686 u109 109),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z3037 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z606,Z4414,Z606,Z606⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5284,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2576,Z5811,Z2576,Z2576⟩,⟨Z3376,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z914,(R Z4646 u109 109),Z914,Z914⟩,⟨(R u4 Z1825 4),Z5409,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z6002,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3608,(R (R Z7452 u64 64) u128 128),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R Z7759 u46 46),(R u68 Z165 68)⟩,⟨Z1161,(R (R Z4809 u78 78) u91 91),Z1161,Z1161⟩,⟨(R u121 Z2123 121),Z5540,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4266,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,(R Z4899 u78 78),Z1340,Z1340⟩,⟨(R u106 Z2280 106),Z5722,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3098,(R Z6823 u104 104),Z3098,Z3098⟩⟩,⟨⟨Z663,Z4506,Z663,Z663⟩,⟨(R u96 Z1649 96),Z5308,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2645,(R Z5828 u109 109),Z2645,Z2645⟩,⟨Z3427,(R Z7131 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z973 4),Z4673,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),(R Z5428 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),Z6113,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3677,(R (R Z7533 u95 95) u104 104),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R (R Z7604 u64 64) u95 95) u128 128),(R u65 Z24 65)⟩,⟨Z1018,Z4713,Z1018,Z1018⟩,⟨Z1970,(R Z5478 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2808 53),Z6226,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4004 u78 78),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u65 Z218 65)⟩,⟨(R u86 Z1221 86),(R Z4845 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2189,Z5571,Z2189,Z2189⟩,⟨(R u57 Z2951 57),Z6562,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4338 u91 91) u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1433 96),(R Z5220 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u47 Z2409 47),Z5743,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3205 u128 128),(R Z6940 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4596,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u106 Z1746 106),Z5364,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2693,Z5849,Z2693,Z2693⟩,⟨Z3498,(R (R Z7247 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3805,(R (R Z7674 u46 46) u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1108 86),(R Z4775 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5495 u91 91),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2846 117),(R Z6326 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4042 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1279 121),(R Z4871 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u111 111),Z5660,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3002 57),(R (R Z6658 u46 46) u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4374,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u95 95),Z5261,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z5795 u109 109),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3331,(R (R Z7000 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z851 65),(R Z4626 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,(R Z5396 u109 109),Z1799,Z1799⟩,⟨Z2716,Z5867,Z2716,Z2716⟩,⟨Z3579,(R (R Z7352 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3859,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1130,(R Z4795 u78 78),Z1130,Z1130⟩,⟨Z2053,Z5526,Z2053,Z2053⟩,⟨(R (R Z2911 u104 104) u128 128),Z6394,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4233,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1320,(R Z4887 u78 78),Z1320,Z1320⟩,⟨Z2267,Z5692,Z2267,Z2267⟩,⟨Z3066,Z6719,Z3066,Z3066⟩⟩,⟨⟨Z619,Z4470,Z619,Z619⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5290 u109 109),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2585,Z5815,Z2585,Z2585⟩,⟨Z3386,(R (R Z7081 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z935,Z4652,Z935,Z935⟩,⟨(R u4 Z1833 4),Z5413,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3633,(R (R Z7482 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u68 Z169 68)⟩,⟨Z1178,(R Z4814 u78 78),Z1178,Z1178⟩,⟨(R u106 Z2166 106),Z5554,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2934 121),Z6486,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4290,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z4903 u78 78),Z1349,Z1349⟩,⟨Z2285,(R Z5726 u109 109),Z2285,Z2285⟩,⟨Z3102,(R (R Z6838 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z677 u46 46),Z4526,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5312,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2659,(R Z5833 u109 109),Z2659,Z2659⟩,⟨Z3443,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3443,Z3443⟩⟩,⟨⟨(R u4 Z982 4),Z4682,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),(R Z5447 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2756 53),Z6130,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3691,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3727,(R (R Z7577 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z4693,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),(R Z5457 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2781 117),(R Z6154 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3943 u109 109),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u68 Z174 68)⟩,⟨Z1189,(R Z4820 u78 78),Z1189,Z1189⟩,⟨(R u106 Z2177 106),(R Z5559 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2939 121),(R Z6510 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z440,Z4301,Z440,Z440⟩,⟨Z1365,Z5204,Z1365,Z1365⟩,⟨(R Z2320 u46 46),Z5732,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6859 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4538,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u1 Z1668 1),(R Z5325 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2666,Z5838,Z2666,Z2666⟩,⟨Z3458,(R (R Z7172 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R (R Z7632 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4722,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1975,(R (R Z5484 u91 91) u109 109),Z1975,Z1975⟩,⟨(R u53 Z2819 53),Z6266,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4024 u78 78),(R (R (R Z7836 u64 64) u104 104) u128 128),(R Z249 u22 22)⟩,⟨(R u96 Z1228 96),(R (R Z4851 u78 78) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2197,Z5578,Z2197,Z2197⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4349 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1444 u91 91),Z5228,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u47 (R Z2426 u15 15) 47),Z5748,(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,⟨Z3211,(R Z6965 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z791 79),Z4606,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1765,Z5370,Z1765,Z1765⟩,⟨Z2700,Z5856,Z2700,Z2700⟩,⟨Z3540,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R (R Z7687 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1118 86),(R Z4780 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2029 u111 111),(R Z5502 u91 91),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2878,(R (R Z6346 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z330,(R Z4048 u78 78),Z330,Z330⟩,⟨Z1300,(R (R Z4876 u78 78) u109 109),Z1300,Z1300⟩,⟨(R Z2241 u111 111),Z5676,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3013 57),(R Z6674 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4398,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,Z5266,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5800,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,(R Z7010 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z887 u22 22),(R Z4637 u109 109),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1813,Z5401,Z1813,Z1813⟩,⟨(R u53 Z2724 53),Z5872,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3591,(R (R (R Z7387 u64 64) u104 104) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3868,(R Z7742 u104 104),(R u4 Z158 4)⟩,⟨Z1137,(R (R Z4801 u78 78) u91 91),Z1137,Z1137⟩,⟨(R u57 Z2097 57),Z5531,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2920 57),(R Z6414 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4245,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1329,(R Z4892 u78 78),Z1329,Z1329⟩,⟨(R u106 Z2272 106),Z5705,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3076,Z6767,Z3076,Z3076⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4490,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1566,Z5295,Z1566,Z1566⟩,⟨Z2610,(R Z5820 u109 109),Z2610,Z2610⟩,⟨Z3415,(R (R Z7106 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z956,Z4662,Z956,Z956⟩,⟨(R u68 Z1848 68),(R Z5420 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R Z6078 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3642,(R Z7506 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,Z7586,(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),Z4699,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R Z5462 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z6174,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3984 u78 78),(R Z7803 u104 104),(R u1 Z186 1)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4824 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u106 Z2182 106),(R Z5564 u109 109),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2943 121),(R (R Z6532 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4306,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1403,(R Z5211 u91 91),Z1403,Z1403⟩,⟨(R u106 Z2391 106),Z5736,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4543,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨Z1706,Z5333,Z1706,Z1706⟩,⟨Z2672,Z5842,Z2672,Z2672⟩,⟨Z3472,(R Z7221 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R (R Z7651 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z4729,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u47 Z1982 47),(R Z5488 u91 91),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2833 117),Z6286,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4034 u78 78),(R (R Z7848 u64 64) u128 128),(R u86 Z270 86)⟩,⟨(R u57 Z1248 57),(R Z4855 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,Z5582,Z2217,Z2217⟩,⟨(R u121 Z2979 121),(R Z6630 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4358 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,Z5233,Z1469,Z1469⟩,⟨(R u47 Z2463 47),Z5752,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),(R Z6976 u104 104),(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4613,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1787,Z5383,Z1787,Z1787⟩,⟨Z2705,Z5860,Z2705,Z2705⟩,⟨Z3547,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3833,(R (R Z7699 u95 95) u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1123 86),(R (R Z4784 u78 78) u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2040,(R Z5506 u91 91),Z2040,Z2040⟩,⟨(R Z2884 u64 64),Z6362,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4206,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,(R (R Z4880 u78 78) u109 109),Z1310,Z1310⟩,⟨Z2252,(R Z5680 u109 109),Z2252,Z2252⟩,⟨(R u121 Z3027 121),(R Z6694 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4409,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1519,Z5281,Z1519,Z1519⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5806,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,(R (R Z7023 u46 46) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u86 Z901 86),(R Z4642 u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1817,Z5405,Z1817,Z1817⟩,⟨(R u53 Z2729 53),Z5978,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3596,(R Z7428 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R Z7754 u104 104),(R u68 Z162 68)⟩,⟨Z1153,(R (R Z4806 u78 78) u91 91),Z1153,Z1153⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5537,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2927 57),Z6430,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4252,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,(R Z4896 u78 78),Z1337,Z1337⟩,⟨Z2276,Z5719,Z2276,Z2276⟩,⟨Z3092,(R Z6787 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z657,Z4501,Z657,Z657⟩,⟨(R u96 Z1643 96),Z5305,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2634,(R Z5824 u109 109),Z2634,Z2634⟩,⟨Z3422,(R Z7122 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z968 u91 91),Z4669,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),(R Z5425 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3651,Z7520,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R Z7596 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z4708,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1950 u46 46),(R Z5475 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6210 u104 104),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3992 u78 78) u91 91),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u96 Z1216 96),(R (R Z4841 u78 78) u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2186 106),Z5568,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2947 57),(R Z6546 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4315 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1420 u32 32),(R Z5216 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2404 47),Z5740,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6928 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z773,Z4552,Z773,Z773⟩,⟨(R Z1736 u42 42),Z5339,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2683,Z5846,Z2683,Z2683⟩,⟨Z3491,Z7238,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3797,(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4770 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2000,(R Z5492 u91 91),Z2000,Z2000⟩,⟨(R u117 Z2843 117),Z6298,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4039 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1268 121),(R (R Z4868 u78 78) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,Z5654,Z2225,Z2225⟩,⟨Z2999,(R (R Z6650 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z563 4),(R Z4363 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,Z5257,Z1473,Z1473⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z5792 u109 109),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3319,Z6990,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z840 65),Z4619,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1793,(R Z5390 u109 109),Z1793,Z1793⟩,⟨Z2713,Z5864,Z2713,Z2713⟩,⟨Z3574,(R Z7339 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3841,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u4 Z146 4)⟩,⟨(R u86 Z1127 86),(R (R Z4791 u78 78) u109 109),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2047,Z5523,Z2047,Z2047⟩,⟨(R Z2908 u104 104),(R Z6378 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z347 4),Z4226,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1315,(R Z4884 u78 78),Z1315,Z1315⟩,⟨(R Z2264 u42 42),Z5687,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3039 121),(R (R Z6710 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z608,Z4417,Z608,Z608⟩,⟨(R u96 Z1530 96),(R Z5285 u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2581,Z5812,Z2581,Z2581⟩,⟨Z3382,(R (R Z7036 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z917,(R Z4647 u109 109),Z917,Z917⟩,⟨(R u4 Z1827 4),Z5410,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),(R Z6006 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3613,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R (R Z7762 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1174,(R (R Z4810 u78 78) u91 91),Z1174,Z1174⟩,⟨(R u121 Z2125 121),Z5541,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),Z6450,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4270,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1343,(R Z4900 u78 78),Z1343,Z1343⟩,⟨(R u106 Z2281 106),Z5723,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3099 u128 128),(R Z6825 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z664,Z4510,Z664,Z664⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5309,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2648,(R Z5830 u109 109),Z2648,Z2648⟩,⟨Z3428,Z7135,Z3428,Z3428⟩⟩,⟨⟨(R u4 Z976 4),Z4674,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),(R Z5429 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,Z6114,Z2753,Z2753⟩,⟨Z3684,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R (R Z7617 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨(R Z1971 u104 104),(R Z5479 u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2809 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4008 u78 78),(R (R Z7826 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4846 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2191,Z5572,Z2191,Z2191⟩,⟨(R u57 Z2953 57),(R (R Z6566 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z517,(R Z4341 u91 91),Z517,Z517⟩,⟨Z1435,(R Z5221 u91 91),Z1435,Z1435⟩,⟨(R u47 Z2412 47),Z5744,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R Z3206 u128 128),(R (R Z6945 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4598,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u106 Z1749 106),(R Z5365 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2694,Z5850,Z2694,Z2694⟩,⟨Z3501,(R Z7248 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R Z7676 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1110 86),(R (R Z4776 u78 78) u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5496 u91 91),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u117 Z2847 117),Z6330,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4043 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1280 121),(R Z4872 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u111 111),Z5662,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3003 57),(R Z6666 u104 104),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4378,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u95 95),Z5262,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z5796,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3337,(R (R Z7005 u46 46) u95 95),Z3337,Z3337⟩⟩,⟨⟨Z859,(R Z4628 u109 109),Z859,Z859⟩,⟨Z1802,Z5397,Z1802,Z1802⟩,⟨Z2717,Z5868,Z2717,Z2717⟩,⟨Z3581,(R Z7353 u95 95),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3860,(R (R Z7732 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1131,(R Z4796 u78 78),Z1131,Z1131⟩,⟨Z2055,Z5527,Z2055,Z2055⟩,⟨(R u57 Z2914 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4234,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,(R Z4888 u78 78),Z1322,Z1322⟩,⟨(R Z2268 u42 42),Z5693,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3072,Z6724,Z3072,Z3072⟩⟩,⟨⟨(R Z620 u15 15),Z4478,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1539 96),(R Z5291 u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2602,Z5816,Z2602,Z2602⟩,⟨Z3388,Z7087,Z3388,Z3388⟩⟩,⟨⟨Z938,Z4653,Z938,Z938⟩,⟨(R u4 Z1834 4),Z5414,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z6030,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3635,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,(R (R (R Z7783 u46 46) u95 95) u104 104),(R u68 Z170 68)⟩,⟨(R Z1179 u95 95),(R Z4815 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2173 106),Z5555,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2935 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4291,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,(R Z5193 u91 91),Z1352,Z1352⟩,⟨Z2287,(R Z5728 u109 109),Z2287,Z2287⟩,⟨(R Z3103 u128 128),(R Z6842 u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z678 u46 46),Z4529,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5313 u91 91),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2660,(R Z5834 u109 109),Z2660,Z2660⟩,⟨Z3445,(R (R Z7151 u64 64) u128 128),Z3445,Z3445⟩⟩,⟨⟨(R u4 Z984 4),Z4683,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),(R Z5452 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2758 53),Z6140,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3692,(R (R Z7566 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33556 ok33556)
