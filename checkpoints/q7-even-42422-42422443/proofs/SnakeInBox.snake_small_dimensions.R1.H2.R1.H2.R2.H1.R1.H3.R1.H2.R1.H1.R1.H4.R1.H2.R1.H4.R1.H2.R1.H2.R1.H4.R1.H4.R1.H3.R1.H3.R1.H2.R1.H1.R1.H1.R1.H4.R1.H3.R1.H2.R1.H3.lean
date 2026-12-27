import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s31323 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3309881) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 117659421818926) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1022405086678351898) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 8191183127821809025072) (lf 2056363) (lf 2056363))) (node (node (lf 11611021453) (lf 3457387) (lf 11611021453) (lf 11611021453)) (node (lf 26941189316623) (lf 9298167918430513791028) (lf 26941189316623) (lf 26941189316623)) (node (lf 729173) (lf 1022420481854636088) (lf 729173) (lf 729173)) (lf 9445818464106941382832)) (node (node (lf 1319065) (lf 1026919680013271092) (lf 1319065) (lf 1319065)) (node (lf 103916265447589) (lf 17046683726) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690034767) (lf 1153018271025725452) (lf 53332690034767) (lf 53332690034767)) (lf 17249001705)) (node (node (lf 1319057) (lf 1135030260326170720) (lf 1319057) (lf 1319057)) (node (lf 12685107373) (lf 8486529211176512684116) (lf 12685107373) (lf 12685107373)) (node (lf 130307497435301) (lf 7674638256163890004000) (lf 130307497435301) (lf 130307497435301)) (lf 3416479))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 8265096203806836424750) (lf 3959791659) (lf 3959791659)) (node (lf 14027366541) (lf 1022418281220735008) (lf 14027366541) (lf 14027366541)) (node (lf 15906676909) (lf 1153024871048380472) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731791) (lf 3187075) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 131953610063926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748167) (lf 1022435875286089788) (lf 119311441748167) (lf 119311441748167)) (lf 2007267)) (node (node (lf 14698111123) (lf 1026922978548154426) (lf 14698111123) (lf 14698111123)) (node (lf 12416639143) (lf 123159932829786) (lf 12416639143) (lf 12416639143)) (node (lf 14967070935) (lf 1153011674090078222) (lf 14967070935) (lf 14967070935)) (lf 1153056760913526968)) (node (node (lf 55528894275619) (lf 100067101294636) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 9371981937213971415130) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 7674728328156437577760) (lf 131407143297191) (lf 131407143297191)) (lf 3244303))) (node (node (node (lf 9740205152083657228294) (lf 3178841) (lf 9740205152083657228294) (lf 9740205152083657228294)) (node (lf 33538124898341) (lf 9372080992216517935150) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644899552838074382) (lf 846766896543399972) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114734831) (lf 7969930291925018607676) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 116557158711303) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849681) (lf 9298239977124063477814) (lf 132503030849681) (lf 132503030849681)) (node (lf 103971162662587912732344344) (lf 1022435875822960708) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 8389566549)) (node (node (lf 103364831690892) (lf 16912523388) (lf 103364831690892) (lf 103364831690892)) (node (lf 12416639157) (lf 138553901154406) (lf 12416639157) (lf 12416639157)) (node (lf 123710025179345) (lf 7674728318260832927758) (lf 123710025179345) (lf 123710025179345)) (lf 141304224653501)) (node (node (lf 8412490009117514285188) (lf 1026915279751987244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 1022405085738827788) (lf 14161633475) (lf 14161633475)) (node (lf 13282160193960214593576) (lf 7010510435711887654948) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3277089))) (node (node (node (lf 13624254603) (lf 3391845) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 954862082686828596) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 1022425978204897318) (lf 6107586627) (lf 6107586627)) (node (lf 141303419363537) (lf 1153030369411907652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 151738242203666) (lf 11678031918) (lf 151738242203666) (lf 151738242203666)) (node (lf 12148170899) (lf 9298113878533520130106) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825607806998102042) (lf 1044959922616074328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8523800679)) (node (node (lf 12819062927) (lf 1026937269984591879) (lf 12819062927) (lf 12819062927)) (node (lf 105016045559987) (lf 1026943867054456910) (lf 105016045559987) (lf 105016045559987)) (node (lf 843875) (lf 7674674281662374150170) (lf 843875) (lf 843875)) (lf 9445881521099734106334)) (node (node (lf 100617059360931) (lf 8264952088618760306734) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630687948871) (lf 1022405085873045518) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 6936768496512700645414) (lf 811051) (lf 811051)) (lf 3440941)))) (node (node (node (node (lf 548875) (lf 3440955) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 126455514972206) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1022418280818081818) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 1153024870511509552) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 9298194940028278063156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771141) (lf 1022431476971077688) (lf 134704738771141) (lf 134704738771141)) (lf 958547)) (node (node (lf 14563942553) (lf 837769595174993974) (lf 14563942553) (lf 14563942553)) (node (lf 1098979476296319140) (lf 125358553464916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701903) (lf 1153022669072302092) (lf 69825498701903) (lf 69825498701903)) (lf 16577667257)) (node (node (lf 15100813465) (lf 1144039658604183652) (lf 15100813465) (lf 15100813465)) (node (lf 139100905971885) (lf 8265123247394833252438) (lf 139100905971885) (lf 139100905971885)) (node (lf 8707908163813707907236) (lf 7969822190140798730272) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178761))) (node (node (node (lf 1613957) (lf 3342663) (lf 1613957) (lf 1613957)) (node (lf 3959775243) (lf 9371900848231422787630) (lf 3959775243) (lf 3959775243)) (node (lf 114362766885004) (lf 1022424878290599968) (lf 114362766885004) (lf 114362766885004)) (node (lf 1957999) (lf 8191291218610912624696) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 981884780365332534) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415303) (lf 1044959920737026108) (lf 135804250415303) (lf 135804250415303)) (lf 2023651)) (node (node (lf 12550627475) (lf 1089614) (lf 12550627475) (lf 12550627475)) (node (lf 12282388647) (lf 138553095848026) (lf 12282388647) (lf 12282388647)) (node (lf 1843297) (lf 1153012773601722382) (lf 1843297) (lf 1843297)) (lf 1153055660596461752)) (node (node (lf 10773348927599102173218) (lf 11543363628) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 140200551833775) (lf 9298185957018279116896) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076843046387410583718) (lf 1153030366995988512) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178773))) (node (node (node (lf 1253521) (lf 3293529) (lf 1253521) (lf 1253521)) (node (lf 33538124849165) (lf 837768491972378676) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716465226540187664) (lf 1022425978070679588) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114718383) (lf 1153040264479834172) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 11543814188) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 117660227125306) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564384981) (lf 140754334285892) (lf 14564384981) (lf 14564384981)) (lf 7852433461)) (node (node (lf 10805797007) (lf 116557158711374) (lf 10805797007) (lf 10805797007)) (node (lf 12416622745) (lf 139654889193596) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490593) (lf 7969930266636251168782) (lf 141302345490593) (lf 141302345490593)) (lf 1153060609606910140)) (node (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 1459212463588810818) (lf 1022418279878557708) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 132506789404841) (lf 1153018272636338212) (lf 132506789404841) (lf 132506789404841)) (lf 3195173))) (node (node (node (lf 11476885643) (lf 3408231) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 7896161325630509187124) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916739) (lf 140752723427366) (lf 14295916739) (lf 14295916739)) (node (lf 132507057856721) (lf 1153035867104346182) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429905049) (lf 981880385204600878) (lf 14429905049) (lf 14429905049)) (node (lf 12550824099) (lf 8265123232001670463546) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331868826) (lf 140754334498910) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 7986798647)) (node (node (lf 1826959) (lf 1144030862511161428) (lf 1826959) (lf 1826959)) (node (lf 9224227824150620029082) (lf 1135032458745249870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892579) (lf 8560145018799807512602) (lf 1892579) (lf 1892579)) (lf 9408965512754617893054)) (node (node (lf 1035923583082487970) (lf 9297969756748374245422) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 98531217821735768159698950) (lf 1022418280012775438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958125) (lf 8560118003799113007142) (lf 1958125) (lf 1958125)) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 981880382318821422) (lf 12416524453) (lf 12416524453)) (node (lf 1794251) (lf 1022425977399590938) (lf 1794251) (lf 1794251)) (node (lf 7315693613) (lf 8560181059691454447664) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961593105863934074886) (lf 3539313) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318524510351) (lf 9297996782744185028662) (lf 97318524510351) (lf 97318524510351)) (node (lf 1098997070630109380) (lf 1022421581634715708) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 974931)) (node (node (lf 50031738707979) (lf 963870384741597238) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638441930791) (lf 139652204838996) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364418639) (lf 1153035863212032012) (lf 69825364418639) (lf 69825364418639)) (lf 16443580633)) (node (node (lf 11208532131) (lf 1144052852743716988) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 8855446079352376918102) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 7674692299359418548256) (lf 57731273252903) (lf 57731273252903)) (lf 3293449))) (node (node (node (lf 204807) (lf 3178833) (lf 204807) (lf 204807)) (node (lf 11611234443) (lf 9298140893534214635566) (lf 11611234443) (lf 11611234443)) (node (lf 129756332327052) (lf 1022435873407041568) (lf 129756332327052) (lf 129756332327052)) (node (lf 7584210991) (lf 7674701321951836094524) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219409) (lf 3359103) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 9298113876334496874550) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134471) (lf 1022424880303865918) (lf 14430134471) (lf 14430134471)) (lf 2056403)) (node (node (lf 14698373275) (lf 14630821978) (lf 14698373275) (lf 14698373275)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (node (lf 53332690018385) (lf 8560081961807954444302) (lf 53332690018385) (lf 53332690018385)) (lf 1007675)) (node (node (lf 99517413499043) (lf 123156845821996) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 9298240000213807661152) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 1153035864554209312) (lf 57731273498697) (lf 57731273498697)) (lf 3293461))) (node (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 117659824472116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101206673) (lf 140752723410980) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 7969930293024530235454) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1466515) (lf 981879285692973100) (lf 1466515) (lf 1466515)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 123709622493337) (lf 1044959921408114758) (lf 123709622493337) (lf 123709622493337)) (lf 2007221)) (node (node (lf 1564833) (lf 125353251864654) (lf 1564833) (lf 1564833)) (node (lf 34638576115739) (lf 981902372551442510) (lf 34638576115739) (lf 34638576115739)) (node (lf 141302345375905) (lf 1153043559927758862) (lf 141302345375905) (lf 141302345375905)) (lf 14093884496544902529086)) (node (node (lf 88859811084653856798556166) (lf 8265123224305089069100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1459221260487163973) (lf 1022424876948422668) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 16175145129) (lf 1153025969217847332) (lf 16175145129) (lf 16175145129)) (lf 3162407))) (node (node (node (lf 1206988890464952330) (lf 3178857) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8707709976289488486564) (lf 8043744285419708792884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 1022425978875985968) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 8191327260602071187536) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1761463) (lf 1144009971790233646) (lf 1761463) (lf 1761463)) (node (lf 3825639475) (lf 14227767374) (lf 3825639475) (lf 3825639475)) (node (lf 6510305365) (lf 1152999579327774732) (lf 6510305365) (lf 6510305365)) (lf 2023639)) (node (node (lf 1318945) (lf 1035945570965700694) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 8855401042256591503444) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 1153035864151556122) (lf 57731139018789) (lf 57731139018789)) (lf 141304358904033)) (node (node (lf 1384489) (lf 9297978763947629002798) (lf 1384489) (lf 1384489)) (node (lf 126458200121538) (lf 1022424877082640398) (lf 126458200121538) (lf 126458200121538)) (node (lf 1941675) (lf 7231979452087373643814) (lf 1941675) (lf 1941675)) (lf 3375413)))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 1080959575597367342) (lf 15637881001) (lf 15637881001)) (node (lf 14027415749) (lf 1044959918455324698) (lf 14027415749) (lf 14027415749)) (node (lf 1974509) (lf 1153040263674527792) (lf 1974509) (lf 1974509))) (node (node (lf 11745222795) (lf 3473779) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155279) (lf 119858981978166) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775721031) (lf 1022425979681292348) (lf 52232775721031) (lf 52232775721031)) (lf 679987)) (node (node (lf 1269899) (lf 12483338298) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 126458199326806) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202833862875) (lf 6493974567954688507918) (lf 140202833862875) (lf 140202833862875)) (lf 17248886969)) (node (node (lf 12013854883) (lf 9297942734051098345516) (lf 12013854883) (lf 12013854883)) (node (lf 69823216672815) (lf 8486511200076538052698) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777095) (lf 7674701306558673305632) (lf 131407277777095) (lf 131407277777095)) (lf 3244301))) (node (node (node (lf 598033) (lf 3408215) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 9298167915131978907694) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 140752723378208) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735119) (lf 7969876248729490063420) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 3473791) (lf 14026940559) (lf 14026940559)) (node (lf 97318524526761) (lf 9298140897932261146678) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798002144061571270) (lf 1044959920871243838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1728691)) (node (node (lf 12684894349) (lf 15301910628) (lf 12684894349) (lf 12684894349)) (node (lf 1405154423445291048) (lf 131956697071716) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6510288929) (lf 7010609502809062080526) (lf 6510288929) (lf 6510288929)) (lf 2056379)) (node (node (lf 125905692598437) (lf 138550008840236) (lf 125905692598437) (lf 125905692598437)) (node (lf 13356277955) (lf 124805710831654) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 8560289137286418513952) (lf 62129454227497) (lf 62129454227497)) (lf 3277083))) (node (node (node (lf 5033385995) (lf 3318163) (lf 5033385995) (lf 5033385995)) (node (lf 103915460059301) (lf 126455917625396) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 846767996055027750) (lf 1728595) (lf 1728595)) (node (lf 13577312605488242360368) (lf 1153043563148984382) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5704687641) (lf 1080958477495304236) (lf 5704687641) (lf 5704687641)) (node (lf 3959873587) (lf 981886979388588090) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1130525566220091472) (lf 1794139) (lf 1794139)) (lf 16443547861)) (node (node (lf 14966841505) (lf 963886877416013908) (lf 14966841505) (lf 14966841505)) (node (lf 94905178124558541550665754) (lf 1026940568519524430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564843680) (lf 8560036932408750424090) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304358953183)) (node (node (lf 100616656707747) (lf 98967723868206) (lf 100616656707747) (lf 100616656707747)) (node (lf 15369674949) (lf 1044959917515800588) (lf 15369674949) (lf 15369674949)) (node (lf 892971) (lf 1153035864822644772) (lf 892971) (lf 892971)) (lf 3309863))) (node (node (node (lf 9731940491) (lf 3342697) (lf 9731940491) (lf 9731940491)) (node (lf 8707709976289488437388) (lf 8412697181293080428596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 1044959919931719728) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 1153043564356943952) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 729113) (lf 954862082686615559) (lf 729113) (lf 729113)) (node (lf 93091568025198314593337380) (lf 15301640270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 191321466421332) (lf 7969714092754625363980) (lf 191321466421332) (lf 191321466421332)) (lf 17114783927)) (node (node (lf 158336117121040) (lf 1026940570734198874) (lf 158336117121040) (lf 158336117121040)) (node (lf 68723570810925) (lf 8855419056655101018196) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 1153011675298037792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 1157564759124345056)) (node (node (lf 7046766631) (lf 8412553062806469427246) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1022439170734014478) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 1153035864956862502) (lf 1958059) (lf 1958059)) (lf 3473719))))) (node (node (node (node (node (lf 155655) (lf 3326265) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 119858445107246) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1022407285701640218) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 8560118009296671146032) (lf 1663147) (lf 1663147))) (node (node (lf 1187981) (lf 3539307) (lf 1187981) (lf 1187981)) (node (lf 34637904994319) (lf 9371954894725486215220) (lf 34637904994319) (lf 34637904994319)) (node (lf 5973385285) (lf 1022421581366280248) (lf 5973385285) (lf 5973385285)) (lf 9445818463007429755056)) (node (node (lf 1515673) (lf 1026919677798285319) (lf 1515673) (lf 1515673)) (node (lf 846777897163571364) (lf 117661971955796) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825498701915) (lf 7674674273965792755724) (lf 69825498701915) (lf 69825498701915)) (lf 17249001689)) (node (node (lf 1843361) (lf 1144037459580928096) (lf 1843361) (lf 1843361)) (node (lf 139100906021037) (lf 8855464092651374805076) (lf 139100906021037) (lf 139100906021037)) (node (lf 134705543946405) (lf 8191147090228696973344) (lf 134705543946405) (lf 134705543946405)) (lf 3482023))) (node (node (node (lf 873787397950750852) (lf 3211591) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3154468899) (lf 8412670156396781273134) (lf 3154468899) (lf 3154468899)) (node (lf 15906513037) (lf 846764697520144416) (lf 15906513037) (lf 15906513037)) (node (lf 2072813) (lf 8560145035292481929272) (lf 2072813) (lf 2072813))) (node (node (lf 3288473615) (lf 3219847) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 138550679928886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384979) (lf 999902478013808700) (lf 14564384979) (lf 14564384979)) (lf 2007251)) (node (node (lf 12550627467) (lf 1080966174076698682) (lf 12550627467) (lf 12550627467)) (node (lf 16577405111) (lf 125358956118106) (lf 16577405111) (lf 16577405111)) (node (lf 17114587355) (lf 6936723447322287325198) (lf 17114587355) (lf 17114587355)) (lf 1153056760913395896)) (node (node (lf 55528894341157) (lf 102266124582956) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866543) (lf 9298239996915272777818) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805189808295) (lf 8191237162221244547104) (lf 135805189808295) (lf 135805189808295)) (lf 3260687))) (node (node (node (lf 1187973) (lf 3211609) (lf 1187973) (lf 1187973)) (node (lf 33538393350181) (lf 100067638165556) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 1022420480512458788) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 8191291220809935880252) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027071633) (lf 783720902088310828) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833321) (lf 9372080996614564446262) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691792317210438467608) (lf 1022439174357893188) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 8389566517)) (node (node (lf 12617728140) (lf 16912449543) (lf 12617728140) (lf 12617728140)) (node (lf 12416639145) (lf 139653412798566) (lf 12416639145) (lf 12416639145)) (node (lf 141302345490649) (lf 1153029266276384782) (lf 141302345490649) (lf 141302345490649)) (lf 1153060609606975724)) (node (node (lf 8412526037914533249156) (lf 1035922479140945964) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 1022407284762116108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 7674593222366639472676) (lf 132506789404901) (lf 132506789404901)) (lf 3326241))) (node (node (node (lf 10403045515) (lf 3424613) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 981883680853704756) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586579) (lf 1022431475763118118) (lf 6107586579) (lf 6107586579)) (node (lf 141303419363505) (lf 8560226106682844512324) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 151738242203672) (lf 11677319175) (lf 151738242203672) (lf 151738242203672)) (node (lf 12550856883) (lf 8043744288718243676218) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066955) (lf 140752723837016) (lf 122610245066955) (lf 122610245066955)) (lf 8523800663)) (node (node (lf 14966546575) (lf 1035944471454072916) (lf 14966546575) (lf 14966546575)) (node (lf 105016045559963) (lf 1080987063388209230) (lf 105016045559963) (lf 105016045559963)) (node (lf 811075) (lf 8560117997202043240474) (lf 811075) (lf 811075)) (lf 9445881521099734106302)) (node (node (lf 127005338427555) (lf 8412526041208705155118) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 1022407284896333838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007659) (lf 8560081975002093977638) (lf 1007659) (lf 1007659)) (lf 3457325)))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 131953073193006) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 846761398985261082) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 1153025970023153712) (lf 8389533805) (lf 8389533805))) (node (node (lf 9961448974183116652550) (lf 3441009) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943849737030778894) (lf 9372080995515052818484) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098997070630109380) (lf 1044959920468590648) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 958515)) (node (node (lf 14564139161) (lf 12214902838) (lf 14564139161) (lf 14564139161)) (node (lf 1098981675319574692) (lf 126458065109076) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52232909938767) (lf 1153024868095590412) (lf 52232909938767) (lf 52232909938767)) (lf 17248985321)) (node (node (lf 15100813457) (lf 1080990363332509798) (lf 15100813457) (lf 15100813457)) (node (lf 16980091061) (lf 8855419057754612645974) (lf 16980091061) (lf 16980091061)) (node (lf 9003056068993060733092) (lf 8191183119025716002848) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211529))) (node (node (node (lf 122887) (lf 3440975) (lf 122887) (lf 122887)) (node (lf 11745468587) (lf 9298122879135705120814) (lf 11745468587) (lf 11745468587)) (node (lf 1062963874826322060) (lf 1022425977802244128) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7584211047) (lf 8560226100085774745656) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1080963973643878454) (lf 1450033) (lf 1450033)) (node (lf 14564384967) (lf 140750105632828) (lf 14564384967) (lf 14564384967)) (lf 2023635)) (node (node (lf 14698111123) (lf 14228168788) (lf 14698111123) (lf 14698111123)) (node (lf 12819292327) (lf 139652607492186) (lf 12819292327) (lf 12819292327)) (node (lf 6510338137) (lf 6936768483318561112078) (lf 6510338137) (lf 6510338137)) (lf 1024123)) (node (node (lf 95119098552483) (lf 116559775957036) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325175) (lf 8855473106447699329120) (lf 17114325175) (lf 17114325175)) (node (lf 9076870067985174806694) (lf 7969930276531855818784) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195157))) (node (node (node (lf 1384593) (lf 3359067) (lf 1384593) (lf 1384593)) (node (lf 90671650296583557193433100) (lf 9297996781644673400884) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 101553901350691461298454544) (lf 1022431475628900388) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1144046262788341934) (lf 1153043563014766652) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 221203) (lf 11543085063) (lf 221203) (lf 221203)) (node (lf 1080961229026328720) (lf 119859250413626) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272279) (lf 1022431477910601798) (lf 15101272279) (lf 15101272279)) (lf 2072821)) (node (node (lf 12819112091) (lf 117656670355534) (lf 12819112091) (lf 12819112091)) (node (lf 833265998702641304) (lf 963886874261880910) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 141302345441489) (lf 8191291195521168441358) (lf 141302345441489) (lf 141302345441489)) (lf 1139548161054703804)) (node (node (lf 56628003266595) (lf 8486457131592242069548) (lf 56628003266595) (lf 56628003266595)) (node (lf 1459221259681833026) (lf 846753702403866636) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15638257833) (lf 6936804524210208047140) (lf 15638257833) (lf 15638257833)) (lf 3227941))) (node (node (node (lf 13624369291) (lf 3424615) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 8412670159695316156468) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1022418282294476848) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347153) (lf 1153040265150922822) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1499283) (lf 1008901982968873006) (lf 1499283) (lf 1499283)) (node (lf 12550824083) (lf 9298140900131284402234) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331803290) (lf 140753059471464) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 7986667575)) (node (node (lf 1827007) (lf 981902375437156438) (lf 1827007) (lf 1827007)) (node (lf 9224227824150619963546) (lf 1135033558256894030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859779) (lf 1153025968546758682) (lf 1859779) (lf 1859779)) (lf 17249067261)) (node (node (lf 1035927981128999074) (lf 100067235512366) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 127008023044291) (lf 846754801915494414) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 1153022670817132582) (lf 1941731) (lf 1941731)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 1008901980485697582) (lf 15637749925) (lf 15637749925)) (node (lf 1663115) (lf 1022431474957811738) (lf 1663115) (lf 1663115)) (node (lf 8389500973) (lf 1153030368069730352) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593105863866925062) (lf 3359091) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015240155303) (lf 12214452278) (lf 105015240155303) (lf 105015240155303)) (node (lf 134154714497220) (lf 882808887701962812) (lf 134154714497220) (lf 134154714497220)) (lf 974899)) (node (node (lf 1270046982567772170) (lf 981884783251111990) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 65425170178103) (lf 119861129461846) (lf 65425170178103) (lf 65425170178103)) (node (lf 12913153249393756520526) (lf 1153043559793541132) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 16443580601)) (node (node (lf 11476967587) (lf 95669054717996) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 9371954913417183887446) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798918) (lf 7969840204539308245024) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326217))) (node (node (node (lf 598023) (lf 3244369) (lf 598023) (lf 598023)) (node (lf 11745452195) (lf 9371927869829187059758) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784583) (lf 1022439171941974048) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 8191210156016643063868) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 3383707) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 9371900852629469298742) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068487) (lf 1022431477373730878) (lf 135804653068487) (lf 135804653068487)) (lf 2056371)) (node (node (lf 10805797005) (lf 14630469639) (lf 10805797005) (lf 10805797005)) (node (lf 31339772813353) (lf 138553498501216) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332690018337) (lf 1153018271159943182) (lf 53332690018337) (lf 53332690018337)) (lf 2072827)) (node (node (lf 125905692565667) (lf 125355869110316) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 9298194966416557129828) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 8191327234213792120864) (lf 57731273498665) (lf 57731273498665)) (lf 3326229))) (node (node (node (lf 1006739467) (lf 3244381) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 119858847760436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174948497) (lf 140754334023716) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 1153035866567475262) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1728659) (lf 1008900883457245228) (lf 1728659) (lf 1728659)) (node (lf 3691421747) (lf 131953878499386) (lf 3691421747) (lf 3691421747)) (node (lf 14564368537) (lf 140752723689542) (lf 14564368537) (lf 14564368537)) (lf 16980549861)) (node (node (lf 1826977) (lf 126452763508814) (lf 1826977) (lf 1826977)) (node (lf 34638576050203) (lf 1080981565829988430) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564909264) (lf 1153049057485979662) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 14093884496544902398014)) (node (node (lf 88859811120682653817520134) (lf 9298140892434703007788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295802051) (lf 1022425976460066828) (lf 14295802051) (lf 14295802051)) (node (lf 1080992019110461608) (lf 1153030367264423972) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211559))) (node (node (node (lf 147335631970314) (lf 3211625) (lf 147335631970314) (lf 147335631970314)) (node (lf 8707655931444491223180) (lf 8265105214304626065460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 1022431476434206768) (lf 14698569923) (lf 14698569923)) (node (lf 141303419314353) (lf 8560262142076933308496) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117659959230610) (lf 837768495663366196) (lf 117659959230610) (lf 117659959230610)) (node (lf 4094107701) (lf 14362001486) (lf 4094107701) (lf 4094107701)) (node (lf 8389402715) (lf 6493974566855176880140) (lf 8389402715) (lf 8389402715)) (lf 2023607)) (node (node (lf 158331889188880) (lf 1135024762768031830) (lf 158331889188880) (lf 158331889188880)) (node (lf 33539064504365) (lf 9298122900026426048596) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280644) (lf 1153049058291286042) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 17249050865)) (node (node (lf 2751782949) (lf 102266258800686) (lf 2751782949) (lf 2751782949)) (node (lf 15436792007) (lf 1022425976594284558) (lf 15436792007) (lf 15436792007)) (node (lf 1958115) (lf 8560145025396877279270) (lf 1958115) (lf 1958115)) (lf 3424565)))) (node (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123428) (lf 1135002771931119662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027415693) (lf 1022407286104293408) (lf 14027415693) (lf 14027415693)) (node (lf 16175177901) (lf 8560289146082511536176) (lf 16175177901) (lf 16175177901))) (node (node (lf 95667176464522) (lf 3539315) (lf 95667176464522) (lf 95667176464522)) (node (lf 131404458762415) (lf 123157516910646) (lf 131404458762415) (lf 131404458762415)) (node (lf 103367511432038939215151174) (lf 936852083230507068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 111830139851395718072385586)) (node (node (lf 1532059) (lf 954865384510095418) (lf 1532059) (lf 1532059)) (node (lf 12416639155) (lf 131955757547606) (lf 12416639155) (lf 12416639155)) (node (lf 15101321435) (lf 7674566188674247294990) (lf 15101321435) (lf 15101321435)) (lf 17248755897)) (node (node (lf 12013887651) (lf 98967589650476) (lf 12013887651) (lf 12013887651)) (node (lf 105015911309487) (lf 8855446081551400173658) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407277777063) (lf 7969849211738563002400) (lf 131407277777063) (lf 131407277777063)) (lf 3260685))) (node (node (node (lf 335897) (lf 3424599) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 9371954891426951331886) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 140754333990944) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 1153029269363392572) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526737) (lf 9298167919530025418806) (lf 97318524526737) (lf 97318524526737)) (node (lf 1777753) (lf 140750239850558) (lf 1777753) (lf 1777753)) (lf 9224480056518695862450)) (node (node (lf 103364831690892) (lf 15436128358) (lf 103364831690892) (lf 103364831690892)) (node (lf 1405154423445192728) (lf 138553766936676) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6510223393) (lf 1153024868229808142) (lf 6510223393) (lf 6510223393)) (lf 2072701)) (node (node (lf 125906229469349) (lf 139649520484396) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161584323) (lf 138001326563388) (lf 14161584323) (lf 14161584323)) (node (lf 108807456308923179341512744) (lf 1153043561135718432) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178785))) (node (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 131953475846196) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1022420480646676518) (lf 5839167571) (lf 5839167571)) (node (lf 13577312604388730732592) (lf 1153049060707205182) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 151736094490642) (lf 810743599364210734) (lf 151736094490642) (lf 151736094490642)) (node (lf 12282405043) (lf 1026922976333381690) (lf 12282405043) (lf 12282405043)) (node (lf 6376087579) (lf 1044959922079203408) (lf 6376087579) (lf 6376087579)) (lf 16443547829)) (node (node (lf 1269903) (lf 981901275925528660) (lf 1269903) (lf 1269903)) (node (lf 94905178124558541550600218) (lf 1080983764853276750) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214162190496) (lf 1153012774407028762) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 141304358953151)) (node (node (lf 100617059377319) (lf 810743595673223214) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276495052932) (lf 140752723214348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 909411) (lf 1153043561404153892) (lf 909411) (lf 909411)) (lf 3326247))) (node (node (node (lf 11610988683) (lf 3359083) (lf 11610988683) (lf 11610988683)) (node (lf 1433647) (lf 9371927873127721943092) (lf 1433647) (lf 1433647)) (node (lf 5973385299) (lf 140752723509296) (lf 5973385299) (lf 5973385299)) (node (lf 9445818464107210014896) (lf 1153049061915164752) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825475609) (lf 963869285229969460) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447603) (lf 15435874382) (lf 103916265447603) (lf 103916265447603)) (node (lf 191323345518676) (lf 8191075021639542636556) (lf 191323345518676) (lf 191323345518676)) (lf 16577781975)) (node (node (lf 1297089471455625232) (lf 1135026961791287386) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399665325) (lf 8412724220483030745172) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132901) (lf 1153012774809681952) (lf 130307766132901) (lf 130307766132901)) (lf 3162371)) (node (node (lf 3288670245) (lf 9297996778346138517550) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1044959917650018318) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 1153040263003439142) (lf 1859787) (lf 1859787)) (lf 3211577))))) (node (node (node (node (node (lf 548871) (lf 3359035) (lf 548871) (lf 548871)) (node (lf 7046897705) (lf 123156980039726) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1022408385213284378) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 1153022671488221232) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11611021453) (lf 3285391) (lf 11611021453) (lf 11611021453)) (node (lf 34637770711055) (lf 8855464075059188760628) (lf 34637770711055) (lf 34637770711055)) (node (lf 696389) (lf 1022424879901212728) (lf 696389) (lf 696389)) (lf 974965)) (node (node (lf 1777817) (lf 1080962875541815348) (lf 1777817) (lf 1777817)) (node (lf 9002857885867424759972) (lf 119860995244116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690001999) (lf 7969822179145682452492) (lf 53332690001999) (lf 53332690001999)) (lf 17249001657)) (node (node (lf 15100813465) (lf 1035953267547095140) (lf 15100813465) (lf 15100813465)) (node (lf 16980091067) (lf 9298194957620464107604) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229124) (lf 1153018272367902752) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3514795))) (node (node (node (lf 1155205) (lf 3260743) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 8486457132691753697326) (lf 3959808043) (lf 3959808043)) (node (lf 15906414733) (lf 1022420480244023328) (lf 15906414733) (lf 15906414733)) (node (lf 16980484269) (lf 1153025970560024632) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957263) (lf 3375485) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 139650191573046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110881991) (lf 1130525564877914172) (lf 122610110881991) (lf 122610110881991)) (lf 2007219)) (node (node (lf 14698111115) (lf 1135009369605242938) (lf 14698111115) (lf 14698111115)) (node (lf 105015642841255) (lf 126458467762266) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114587351) (lf 7305658328797149446158) (lf 17114587351) (lf 17114587351)) (lf 1108019664322756792)) (node (node (lf 10773132750418941878306) (lf 8855274919476792344620) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 17114325179) (lf 9372081016405773746266) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 7674737335355692335136) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293455))) (node (node (node (lf 1253509) (lf 3227993) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 7822239241346715402292) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 1022421580024102948) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 1153035866433257532) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 810742499852582956) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 12482887738) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691792317210304249880) (lf 1044959921273897028) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 7852564565)) (node (node (lf 12617777292) (lf 17046741118) (lf 12617777292) (lf 12617777292)) (node (lf 12416639129) (lf 138554572243056) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490641) (lf 7674737325460087685134) (lf 141302345490641) (lf 141302345490641)) (lf 9445872513900345131196)) (node (node (lf 8412526040113556504708) (lf 1135001672419491884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1022408384273760268) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 1153012775078117412) (lf 15638257893) (lf 15638257893)) (lf 3522851))) (node (node (node (lf 11476787339) (lf 3457381) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 1035926877187457076) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 1022435873809694758) (lf 14430150867) (lf 14430150867)) (node (lf 132507191877809) (lf 1153043563551637572) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1499289) (lf 95666437734446) (lf 1499289) (lf 1499289)) (node (lf 12282388643) (lf 8265105217603160948794) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 140754334449752) (lf 122610245066907) (lf 122610245066907)) (lf 8523800631)) (node (node (lf 14966841499) (lf 1080980467727859796) (lf 14966841499) (lf 14966841499)) (node (lf 103916399648923) (lf 1135030259721961550) (lf 103916399648923) (lf 103916399648923)) (node (lf 811043) (lf 1153022670011826202) (lf 811043) (lf 811043)) (lf 9445881521099733975230)) (node (node (lf 127005875364007) (lf 8486313017503677579310) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 1022408384407977998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 1153018272770555942) (lf 614443) (lf 614443)) (lf 3522861)))) (node (node (node (node (lf 9518817198302440800262) (lf 3506491) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 15637749927) (lf 138550143057966) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1022420479841370138) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 1153029268558086192) (lf 7584194605) (lf 7584194605))) (node (node (lf 9961593089371192508422) (lf 3457393) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524510375) (lf 102266795671606) (lf 97318524510375) (lf 97318524510375)) (node (lf 118761551708356) (lf 140754334187576) (lf 118761551708356) (lf 118761551708356)) (lf 1007735)) (node (node (lf 1269787) (lf 12214255623) (lf 1269787) (lf 1269787)) (node (lf 1098981675520925860) (lf 131955623329876) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 69825364451415) (lf 1153025967607234572) (lf 69825364451415) (lf 69825364451415)) (lf 17248985305)) (node (node (lf 2617548835) (lf 1144040758115811430) (lf 2617548835) (lf 2617548835)) (node (lf 16980091053) (lf 9298140915524447191126) (lf 16980091053) (lf 16980091053)) (node (lf 9003074083391570215076) (lf 8560118000500578123808) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227913))) (node (node (node (lf 319495) (lf 3457359) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 8265123225404600696878) (lf 11611234467) (lf 11611234467)) (node (lf 129756332376204) (lf 1022431475360464928) (lf 129756332376204) (lf 129756332376204)) (node (lf 8523751535) (lf 1153049060304551992) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 1135007169977630774) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577667287) (lf 140752723607612) (lf 16577667287) (lf 16577667287)) (lf 2023603)) (node (node (lf 12550627467) (lf 14227767303) (lf 12550627467) (lf 12550627467)) (node (lf 16577388711) (lf 125359358771296) (lf 16577388711) (lf 16577388711)) (node (lf 6510338129) (lf 7010555459613533536270) (lf 6510338129) (lf 6510338129)) (lf 1040507)) (node (node (lf 99517145063587) (lf 117659287601196) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 9298194964217533874272) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 8191291205416773091360) (lf 1908841) (lf 1908841)) (lf 3227925))) (node (node (node (lf 1384601) (lf 3391835) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 12080234548) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716473473078722576) (lf 1022435873675477028) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1974385) (lf 1153049060572987452) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 954857687928700972) (lf 5570256915) (lf 5570256915)) (node (lf 1080961229026295952) (lf 123157785346106) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564384921) (lf 1022435875957178438) (lf 14564384921) (lf 14564384921)) (lf 2007269)) (node (node (lf 14966595739) (lf 119855693643854) (lf 14966595739) (lf 14966595739)) (node (lf 1531963) (lf 1080980466318344270) (lf 1531963) (lf 1531963)) (node (lf 123709622460577) (lf 1153035863346249742) (lf 123709622460577) (lf 123709622460577)) (lf 2089087)) (node (node (lf 56628540203047) (lf 8855392013067104190508) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940565910847266882) (lf 1022420478901846028) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175145189) (lf 1153022670682914852) (lf 16175145189) (lf 16175145189)) (lf 3260709))) (node (node (node (lf 7453250302387237781643) (lf 3457383) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 8486457135990288580660) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 846773493613166640) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347121) (lf 1153043563685855302) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1761427) (lf 1026916381478387758) (lf 1761427) (lf 1761427)) (node (lf 6863008549520194945170) (lf 9371954898024021098554) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126020317460381850) (lf 140754334580840) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2089207)) (node (node (lf 14966841487) (lf 1008923973201428566) (lf 14966841487) (lf 14966841487)) (node (lf 9224218816401005428890) (lf 1135039055815114830) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859747) (lf 7674728324857902694426) (lf 1859747) (lf 1859747)) (lf 17249067249)) (node (node (lf 1035927981531660455) (lf 7822239238048180518958) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14362927298) (lf 1022420479036063758) (lf 14362927298) (lf 14362927298)) (node (lf 2056429) (lf 7010609516003201613862) (lf 2056429) (lf 2056429)) (lf 3260721)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 1026916379263615022) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 1022435873004388378) (lf 14698504387) (lf 14698504387)) (node (lf 16175177957) (lf 8191291214212866113584) (lf 16175177957) (lf 16175177957))) (node (node (lf 96216999387275) (lf 3391859) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524477583) (lf 116560447045686) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154915848388) (lf 1022424880169648188) (lf 134154915848388) (lf 134154915848388)) (lf 811091)) (node (node (lf 1270064574753816586) (lf 1008906381015384118) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 93696104730989123407855654) (lf 123159664394326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12913288357932668993614) (lf 1153049057351761932) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 16443449529)) (node (node (lf 12013838499) (lf 7822203208151649861676) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705591) (lf 9298194958719975735382) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 8191201133424225517600) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178765))) (node (node (node (lf 204817) (lf 3260753) (lf 204817) (lf 204817)) (node (lf 12550791339) (lf 8412724199592309817390) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 1130525562998865952) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 8560145037491505184828) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 3408255) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 8486466144289054965814) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14967038151) (lf 1022439173955239998) (lf 14967038151) (lf 14967038151)) (lf 1859795)) (node (node (lf 12684894363) (lf 15033475168) (lf 12684894363) (lf 12684894363)) (node (lf 31339772813337) (lf 139653010145376) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332689952801) (lf 8560117990604973473806) (lf 53332689952801) (lf 53332689952801)) (lf 2089211)) (node (node (lf 125906229436579) (lf 126455380754476) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570601027) (lf 9372081023002843512934) (lf 5570601027) (lf 5570601027)) (node (lf 62129454243913) (lf 8560262115688654241824) (lf 62129454243913) (lf 62129454243913)) (lf 3162395))) (node (node (node (lf 1812045835) (lf 3342685) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292645) (lf 123157382692916) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 1022413883576811558) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225344864161882050265136) (lf 8191327250706466537534) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013756563) (lf 1026915281966759980) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (node (lf 15101272217) (lf 140754334302278) (lf 15101272217) (lf 15101272217)) (lf 16980549845)) (node (node (lf 12819112079) (lf 131950321729614) (lf 12819112079) (lf 12819112079)) (node (lf 32439015923739) (lf 1144031961552699470) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976446263456) (lf 7674566195271317061658) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 14093884496544365527102)) (node (node (lf 88859811120685952419553286) (lf 9298167914032467279916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15369543875) (lf 1022431474018287628) (lf 15369543875) (lf 15369543875)) (node (lf 909421) (lf 8191291207615796346916) (lf 909421) (lf 909421)) (lf 3227943))) (node (node (node (lf 147337511018506) (lf 3228009) (lf 147337511018506) (lf 147337511018506)) (node (lf 8707709976289488486540) (lf 9371909858729212428340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 1022435874480783408) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 1153040265822011472) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 270361) (lf 12080685108) (lf 270361) (lf 270361)) (node (lf 3825639461) (lf 14630469710) (lf 3825639461) (lf 3825639461)) (node (lf 8389353557) (lf 6789122472035066576908) (lf 8389353557) (lf 8389353557)) (lf 17114783975)) (node (node (lf 1297089471455625232) (lf 1144031962022789206) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860085) (lf 8412697198885266473044) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 7674584212968361459744) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 17249050849)) (node (node (lf 3288670247) (lf 7822257252446690033710) (lf 3288670247) (lf 3288670247)) (node (lf 126458200121538) (lf 1022431474152505358) (lf 126458200121538) (lf 126458200121538)) (node (lf 2056431) (lf 1153025969352065062) (lf 2056431) (lf 2056431)) (lf 3473717)))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1144009971320078382) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 1022408385615937568) (lf 13624713357) (lf 13624713357)) (node (lf 16980484325) (lf 1153043562209460272) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 125356540198966) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856315822162) (lf 1022431477239513148) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2023669)) (node (node (lf 1794203) (lf 981886982274367546) (lf 1794203) (lf 1794203)) (node (lf 105015777091751) (lf 138552827412566) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321431) (lf 7969714093854136991758) (lf 15101321431) (lf 15101321431)) (lf 15638143161)) (node (node (lf 8338730055520019054755) (lf 810742496161595436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325111) (lf 9298167939321234718810) (lf 12819325111) (lf 12819325111)) (node (lf 135805324288167) (lf 8191210140623480274976) (lf 135805324288167) (lf 135805324288167)) (lf 3162383))) (node (node (node (lf 598041) (lf 3473751) (lf 598041) (lf 598041)) (node (lf 6862972516324592599178) (lf 9298185929530488422446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 1022408385884373028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 8191246184813662093372) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 3539327) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 9371954895824997842998) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348821) (lf 1022425980218163268) (lf 53332287348821) (lf 53332287348821)) (lf 2007157)) (node (node (lf 10738679948) (lf 15435874311) (lf 10738679948) (lf 10738679948)) (node (lf 1405154423310975000) (lf 139653278580836) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287299617) (lf 8560145012202737745934) (lf 53332287299617) (lf 53332287299617)) (lf 14020088513050675347516)) (node (node (lf 125906229502117) (lf 954857684640317484) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 1022395190134030348) (lf 13624729795) (lf 13624729795)) (node (lf 13282128667113555558440) (lf 1153049058693939232) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211553))) (node (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 138550545711156) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 1022421580158320678) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363561) (lf 7674737355146901635140) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 151738241974290) (lf 819750798618968110) (lf 151738241974290) (lf 151738241974290)) (node (lf 12550840499) (lf 1080966172667134010) (lf 12550840499) (lf 12550840499)) (node (lf 6107521051) (lf 140752723771472) (lf 6107521051) (lf 6107521051)) (lf 16443416757)) (node (node (lf 1564827) (lf 1008922873689800788) (lf 1564827) (lf 1564827)) (node (lf 94905178115550791936065562) (lf 1135026961187029070) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859683) (lf 7010555466210603302938) (lf 1859683) (lf 1859683)) (lf 141304358887615)) (node (node (lf 127005338443943) (lf 7822230230848925761582) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 140754333827084) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 1153049058962374692) (lf 909387) (lf 909387)) (lf 3375405))) (node (node (node (lf 1155211) (lf 3391851) (lf 1155211) (lf 1155211)) (node (lf 26941189349391) (lf 8486511179185817124916) (lf 26941189349391) (lf 26941189349391)) (node (lf 5704933445) (lf 140754334122032) (lf 5704933445) (lf 5704933445)) (node (lf 8892402629997261095088) (lf 1153043564893814872) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972959257) (lf 981883683739484212) (lf 5972959257) (lf 5972959257)) (node (lf 101716973740197) (lf 16107044942) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826911) (lf 1153009474932572172) (lf 1826911) (lf 1826911)) (lf 16577781943)) (node (node (lf 1297089471455625232) (lf 1144034161046044762) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107381) (lf 8486511196778003169364) (lf 12685107381) (lf 12685107381)) (node (lf 134705812644005) (lf 7010555469509138186272) (lf 134705812644005) (lf 134705812644005)) (lf 3195139)) (node (node (lf 3825541157) (lf 11677581358) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 140752723230734) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 1153043561538371622) (lf 1859755) (lf 1859755)) (lf 3227961))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 125356003328046) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1022413882771505178) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 7010609521500759752752) (lf 1941613) (lf 1941613))) (node (node (lf 1417357) (lf 3375473) (lf 1417357) (lf 1417357)) (node (lf 91277957943850287122169894) (lf 9298185932829023305780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530437) (lf 1022425979412856888) (lf 119311307530437) (lf 119311307530437)) (lf 958563)) (node (node (lf 12416458905) (lf 1144013270325116980) (lf 12416458905) (lf 12416458905)) (node (lf 1098981675520925874) (lf 123159530176596) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825498701911) (lf 8560117989505461846028) (lf 69825498701911) (lf 69825498701911)) (lf 16577798361)) (node (node (lf 15100813457) (lf 1080989263820882020) (lf 15100813457) (lf 15100813457)) (node (lf 12685058221) (lf 9298239993616737894484) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041039229092) (lf 7674674284960909033504) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3383707))) (node (node (node (lf 1351813) (lf 3293511) (lf 1351813) (lf 1351813)) (node (lf 3959775267) (lf 9298113871936450363438) (lf 3959775267) (lf 3959775267)) (node (lf 129756332376260) (lf 855771896774901792) (lf 129756332376260) (lf 129756332376260)) (node (lf 1941677) (lf 1153030368606601272) (lf 1941677) (lf 1941677))) (node (node (lf 2214731789) (lf 3391869) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 954863182198456374) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967054551) (lf 1044938474623098940) (lf 14967054551) (lf 14967054551)) (lf 2056439)) (node (node (lf 14698373275) (lf 1144016568860000314) (lf 14698373275) (lf 14698373275)) (node (lf 12819292339) (lf 131956025983066) (lf 12819292339) (lf 12819292339)) (node (lf 1144037465621479638) (lf 8560036925811680657422) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1153056760108089528)) (node (node (lf 10773348923201055662114) (lf 9297996777246626889772) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12819292335) (lf 8855464099248444571744) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266394278) (lf 8191246169420499304480) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326223))) (node (node (node (lf 1384581) (lf 3277145) (lf 1384581) (lf 1384581)) (node (lf 33538393350157) (lf 102266661453876) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396644407632502259728) (lf 1022424878559035428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040911023) (lf 8191327249606954909756) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252850316) (lf 837764097616855084) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 797232803100295312) (lf 116560715481146) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709622509781) (lf 140752723673156) (lf 123709622509781) (lf 123709622509781)) (lf 7852564533)) (node (node (lf 1319067) (lf 17046683655) (lf 1319067) (lf 1319067)) (node (lf 12416622761) (lf 139654083887216) (lf 12416622761) (lf 12416622761)) (node (lf 123710025113761) (lf 1153030365788028942) (lf 123710025113761) (lf 123710025113761)) (lf 1153060609606975676)) (node (node (lf 8412526040113757855876) (lf 8043735273822407524396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 1022413881831981068) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175145191) (lf 7010555471708161441828) (lf 16175145191) (lf 16175145191)) (lf 3178789))) (node (node (node (lf 13624270987) (lf 3359079) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 1135006070466002996) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698586323) (lf 1044959919260631078) (lf 14698586323) (lf 14698586323)) (node (lf 141303419347177) (lf 8560226107782356140102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1761433) (lf 954858787440328750) (lf 1761433) (lf 1761433)) (node (lf 12282388627) (lf 9298122885732774887482) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331868874) (lf 140752723886174) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 7986798679)) (node (node (lf 1564815) (lf 1135023663256404052) (lf 1564815) (lf 1564815)) (node (lf 9224227824150620029098) (lf 1144037459110920270) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876195) (lf 1153024869035114522) (lf 1876195) (lf 1876195)) (lf 9445881521099197104318)) (node (node (lf 819750800968704162) (lf 8855247898978539700270) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 98531217821732469624815622) (lf 1022413881966198798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 7010591501604692099110) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408175)))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 139649654702126) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 1022424877887946778) (lf 1663171) (lf 1663171)) (node (lf 8389501029) (lf 8191246178216592326704) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723237347941498886) (lf 3482023) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 8264979114614571089974) (lf 105015240155307) (lf 105015240155307)) (node (lf 134154915848402) (lf 855787289937690684) (lf 134154915848402) (lf 134154915848402)) (lf 974947)) (node (node (lf 50031738707987) (lf 100064484245558) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 138552693194836) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 7969930265536739541004) (lf 69825364451407) (lf 69825364451407)) (lf 17248985273)) (node (node (lf 87650737709102135901454371) (lf 1144046255673950320) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1135011022429913260) (lf 9371927891819419615318) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892455) (lf 1153022670414479392) (lf 1892455) (lf 1892455)) (lf 3260681))) (node (node (node (lf 581639) (lf 3490127) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 8486484154289517969454) (lf 12550774955) (lf 12550774955)) (node (lf 129755929673868) (lf 1130517866417356832) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211023) (lf 7305766440476973973564) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 3539325) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 8855392018564662329398) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 140754334220348) (lf 122609976631495) (lf 122609976631495)) (lf 2056419)) (node (node (lf 14698111115) (lf 14362386518) (lf 14698111115) (lf 14698111115)) (node (lf 9076653869361651925158) (lf 126458870415456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338081) (lf 7674638246268285353998) (lf 6510338081) (lf 6510338081)) (lf 1007707)) (node (node (lf 125905424130211) (lf 119858310889516) (lf 125905424130211) (lf 125905424130211)) (node (lf 1144019321196298414) (lf 9371981940512506298464) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 62129454243941) (lf 8560226086891635212320) (lf 62129454243941) (lf 62129454243941)) (lf 3277077))) (node (node (node (lf 92369178460292) (lf 3473755) (lf 92369178460292) (lf 92369178460292)) (node (lf 90673421238059478307651596) (lf 116560312827956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16175079633) (lf 1044959919126413348) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 1153030369009254462) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269907) (lf 963864887183458348) (lf 1269907) (lf 1269907)) (node (lf 1080961228892078224) (lf 125356808634426) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272277) (lf 1022439174492110918) (lf 15101272277) (lf 15101272277)) (lf 2007253)) (node (node (lf 1319055) (lf 123154228576334) (lf 1319055) (lf 1319055)) (node (lf 34638710399003) (lf 1135023662652096590) (lf 34638710399003) (lf 34638710399003)) (node (lf 141302345441441) (lf 1153040261392826382) (lf 141302345441441) (lf 141302345441441)) (lf 14093884496544902529118)) (node (node (lf 88858040197222780681601030) (lf 9298113870836938735660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1459221260487139394) (lf 1022421578413490188) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638241449) (lf 1153024869706203172) (lf 15638241449) (lf 15638241449)) (lf 3309861))) (node (node (node (lf 1155085) (lf 3506535) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 8855392017465150701620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134467) (lf 1022424879364341808) (lf 14430134467) (lf 14430134467)) (node (lf 132507057660081) (lf 1153049061244076102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429905043) (lf 1080959577006932014) (lf 14429905043) (lf 14429905043)) (node (lf 1482805) (lf 9372080998813587701818) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 6493893502061884063756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023655)) (node (node (lf 999903581619568782) (lf 1026938371710943318) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 9224227823600260169882) (lf 1144046255204073550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 8560226083593100328986) (lf 1876069) (lf 1876069)) (lf 17249067233)) (node (node (lf 1035927981531652258) (lf 8264961095818015064110) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15436669122) (lf 1022421578547707918) (lf 15436669122) (lf 15436669122)) (node (lf 1941707) (lf 1153024869840420902) (lf 1941707) (lf 1941707)) (lf 3309873)))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 1035923578652573742) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 1022439171539320858) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 1153035865627951152) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745239183) (lf 3424627) (lf 11745239183) (lf 11745239183)) (node (lf 131403519221927) (lf 117659958689846) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 891816086956720188) (lf 1761367) (lf 1761367)) (lf 811059)) (node (node (lf 1269907) (lf 1135007170581987382) (lf 1269907) (lf 1269907)) (node (lf 105015777091763) (lf 125358687682646) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025195735) (lf 7674539167076483022862) (lf 123710025195735) (lf 123710025195735)) (lf 17248887001)) (node (node (lf 11476983971) (lf 8855220876281263800364) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 9372026971011221946454) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563297027211302) (lf 1153024869437767712) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195149))) (node (node (node (lf 335889) (lf 3342673) (lf 335889) (lf 335889)) (node (lf 11745452171) (lf 8486511175887282241582) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784527) (lf 1044959918857977888) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927727) (lf 1153025970828460092) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 3441023) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914660876304) (lf 8855419040162426601526) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16577650887) (lf 1130525565012131902) (lf 16577650887) (lf 16577650887)) (lf 1859763)) (node (node (lf 12684845197) (lf 15033171975) (lf 12684845197) (lf 12684845197)) (node (lf 11511025036863824265240) (lf 126459138850916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288977) (lf 1153022669206519822) (lf 6510288977) (lf 6510288977)) (lf 2056411)) (node (node (lf 99517413531813) (lf 131952938975276) (lf 99517413531813) (lf 99517413531813)) (node (lf 5570650179) (lf 124805576613924) (lf 5570650179) (lf 5570650179)) (node (lf 62129454227529) (lf 1153040262600785952) (lf 62129454227529) (lf 62129454227529)) (lf 3244315))) (node (node (node (lf 1812062219) (lf 3162463) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511147) (lf 125356405981236) (lf 103915728511147) (lf 103915728511147)) (node (lf 131956429430928) (lf 1022418281623388198) (lf 131956429430928) (lf 131956429430928)) (node (lf 13577312605488510795824) (lf 1153040264614051902) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 1035922481221517356) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 139650460008506) (lf 3557187619) (lf 3557187619)) (node (lf 1008925627905638552) (lf 1022439175163199568) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 16980549813)) (node (node (lf 14966595727) (lf 139646903238734) (lf 14966595727) (lf 14966595727)) (node (lf 94905178124558541550665770) (lf 1008926169741606990) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564909216) (lf 8191075029336124031002) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 115457101795695841518534718)) (node (node (lf 88859811120685952352403462) (lf 8855464070661142249516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182403) (lf 1022439170599796748) (lf 125908377182403) (lf 125908377182403)) (node (lf 893003) (lf 8560226089090658467876) (lf 893003) (lf 893003)) (lf 3260711))) (node (node (node (lf 147337511043085) (lf 3309929) (lf 147337511043085) (lf 147337511043085)) (node (lf 8707709974640019669132) (lf 8265123228703135580212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8043744303020015894674) (lf 1022439173015715888) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419117745) (lf 8560289163674697580624) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 466969) (lf 954862085975212084) (lf 466969) (lf 466969)) (node (lf 4094074917) (lf 15033172046) (lf 4094074917) (lf 4094074917)) (node (lf 8389402709) (lf 7674566187574735667212) (lf 8389402709) (lf 8389402709)) (lf 17114783959)) (node (node (lf 158336117121048) (lf 1008926172224684122) (lf 158336117121048) (lf 158336117121048)) (node (lf 68723570860077) (lf 8486484175180238897236) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598382910851810972958756) (lf 8191093047033168429088) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 17248952545)) (node (node (lf 3825541159) (lf 8264979110216524578862) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1022435872199081998) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 1153030367398641702) (lf 1958091) (lf 1958091)) (lf 3424567)))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 8043735274921919152174) (lf 3154485291) (lf 3154485291)) (node (lf 15906513093) (lf 1022413883174158368) (lf 15906513093) (lf 15906513093)) (node (lf 1941733) (lf 1153049059767681072) (lf 1941733) (lf 1941733))) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 126456051843126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104422856248672326) (lf 972880880249536572) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2056437)) (node (node (lf 12550627475) (lf 1008908580038639674) (lf 12550627475) (lf 12550627475)) (node (lf 12819308727) (lf 139652339056726) (lf 12819308727) (lf 12819308727)) (node (lf 17114603743) (lf 1153009475066789902) (lf 17114603743) (lf 17114603743)) (lf 1153056760913527000)) (node (node (lf 1351717) (lf 8855247897879028072492) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 9371954915616207143002) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108608413863) (lf 1153025968949411872) (lf 128108608413863) (lf 128108608413863)) (lf 3211535))) (node (node (node (lf 598057) (lf 3490135) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 9298194936729743179822) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 1022418281489170468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 1153030368875036732) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 95666437472263) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849705) (lf 9298194941127789690934) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348761) (lf 1022431477776384068) (lf 53332287348761) (lf 53332287348761)) (lf 8389566565)) (node (node (lf 12617777306) (lf 16107217008) (lf 12617777306) (lf 12617777306)) (node (lf 101717107974313) (lf 131956831289446) (lf 101717107974313) (lf 101717107974313)) (node (lf 12986944728738332016672) (lf 1153025967741452302) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 141304224719037)) (node (node (lf 6641602578041397330052) (lf 981879282807193644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 1022401787203895308) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960348811304) (lf 6494001601647080685604) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3244321))) (node (node (node (lf 11476770955) (lf 3375461) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 139650057355316) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 1022424878693253158) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074449) (lf 8560181070686570725444) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1243039680132481042) (lf 837765197128482862) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 12148170915) (lf 1135009369000886330) (lf 12148170915) (lf 12148170915)) (node (lf 50033349713947) (lf 140754334384208) (lf 50033349713947) (lf 50033349713947)) (lf 2023543)) (node (node (lf 1826971) (lf 1026937272199315540) (lf 1826971) (lf 1826971)) (node (lf 94905178124557991190806554) (lf 1144034160575987790) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 1153018271965249562) (lf 827491) (lf 827491)) (lf 141304358756543)) (node (node (lf 127005875314855) (lf 8043591159733843034158) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687899719) (lf 1022401787338113038) (lf 56630687899719) (lf 56630687899719)) (node (lf 909355) (lf 6789194543922755797030) (lf 909355) (lf 909355)) (lf 3391789))) (node (node (node (lf 11610988683) (lf 3441003) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994343) (lf 8855446060660679245876) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973385285) (lf 846777891659677752) (lf 5973385285) (lf 5973385285)) (node (lf 9445818464107209818288) (lf 1153049062854688862) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5973155865) (lf 1008905281503756340) (lf 5973155865) (lf 5973155865)) (node (lf 103915996995749) (lf 16912449614) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332690034775) (lf 7010555458514021908492) (lf 53332690034775) (lf 53332690034775)) (lf 16577650871)) (node (node (lf 1319065) (lf 1026943869269082208) (lf 1319065) (lf 1319065)) (node (lf 139100906021045) (lf 9298167936022699835476) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474179749) (lf 7305703374689027883040) (lf 128108474179749) (lf 128108474179749)) (lf 3260675)) (node (node (lf 7046766629) (lf 116559910174766) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 140754333843470) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 1153049059096592422) (lf 2056395) (lf 2056395)) (lf 3277113))))))
set_option maxRecDepth 524288 in
private def p31323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23124bcc6af0d4e17d434f8b7b12f2173433d86790b0a1c8410a80c51f6125e62fa8fa512f208542e8867a92f32dec4bc8fbf16761ce46578fad058a3ed27dfcb7b12f218042fa87390cfe2cec6578fad017e09d47dacacf06ee26ca7d7c0c3009d3e964bc8caf1f5e3e941ba8b3a9f5f1ce45674fa58d661a7c1838a5696f725e435987390d3e3b142e68caf16f6323418382f314ad2dee2e68b3b0b9a2dea762c6a70d3e1c7c085872096f73b141ba8ace96eb030402749798d3e1a9c7d787210ba21c8c7d28b3b0bea2dec4bc867f1f6a013c05e8fba92f3174439b8fbf16ea133c4bc84f308a625fa7dfc73709ea25e6229897896f71a7c3538faf020a1c8a5bacb7b09e62dd24bcc979009d25fe4bf804e9f7b1f243c54faf9f5e1c746728fa5167617d47de867f09021ac434f8fbf091e13cc5bd4fbf8e6e1ac434f848f16e91e3e3c780dd110a1eba77ec4c500823bf44234b7b889e2dea7decfaf0e3a33947d286b10d3e19d47de81391876156c247853909022dea7decfaf0cea3eee2ff842c9f73211444e88329f6f0b140274fb58bfe3ece014802508553ebe7d286a70bea1a7c33d86790e3e03140858fae9f6300a40274faf842a3eb649c804e9f5703d40ba47cb913a1f2a4c4c989009d3e9635785f50e721a7c2e68fa50cf6161c12f838e9f5302e40274fa78216013a7d2c6af0d4e1b442e687210602161a7d1c2bd1f43190c1524e8f8e663a3a7cfc46d092b0efc1f6448d891a1a8c24a4f9d9f0213b4302847508e608c47cdc22d00453e6608d8e9987023a627cbc2eb05d23ce27a4c7350c923d227cac7350dea19143b14f938e620e5442d483b913e20ea7c8c46709cd399642e882e9bb739942b88dda9f1f18b428686e31d293e36062804e901f204c4074f8b8ff23e26447886c9e1b1cc41ca8f0c916322c440287518e5a1d4434983569f0f3adc4524f858ca60aac1504f138ac23c4a124c24919fd3e0e37086330e9d3e062fd86b509d93dfe1f085929efb1a94174848b1ef70f4c0114f798822119c2764f3d8e723a241b68e8b05d20bac79e47b591421ed27bbc7c11eeb3bf40204e898e72180c11c823b1d113dce3df87fd913a1ff2400c8591001127622f849c9ee303940274f6f8c3219e27b6c62d0e9d3dae44085e69ed319043b04f3b8e721ae417482eb1e7613ba453c739114e13a27b3c739024e13ac2748603114f1ae41b747818f02229a3c3c787114a1cf27b2c2350c093d8e1ec84269ea7046c7a94f618d4a1ae42474f5d8c4e3d727afc22f07023d760438274909722cc42547558e5a1d527adc6d50e8d3d6631c87549d571ce475547678c821d9a42dc6e50ea51e163c2885a9eaf18b4372874e9eab12f424e4f538e720b8c1ce8368859711a4235802285930b2c02582c89ea31ce40988f309e9f221c32b4f4d8c761cb437283990ea1165e2b085969e97131c2aa4f4987461d8a7a3c3a90ec53d1610682070b0d3d0e2b4856d03d13a5674a874e90f71e1c43d85e69e83179c45288b310f521463c288509e4f1ce47934f3f9152213279ec4171e7710540114f398826103c0114f378e9e3ace759884c87070e0c31282709e6b3c5c45b4f338ad615b40114f3188da14842774f2f8dc614443a74f2d914e22a44444f2b9d22221a794c6271db93c9e1c2874a9e4b18b4791c72d0ea13c862b386d30c3a161a78fc7391e0d3c760cc82e303dd3c6e2b386211db93c6604382728fcf3c1445847838ac2201c40587810f061f9c43488810516165c21c85e69e2f227c4354f1587020d9a43ec87d0bcd3c4e1f085969e2321b4447883c9e1f021c13b4f0d85b20d5a13ec5d90bca195c13e843e9e17089416c835e9e13116c24d474f8e5a1d3a783c11b06dd3c1645988a48fd3223c3f44f0383ce191c0f54f0183ce191c7614eff867601043ff8efd910a1e3a77dc2e701a61aea2cdc3b907dd0a5e2cd829703d13be601382070322070a186c31f06950c0e18186a506193bde3d58ef591461ef2779c46d09d13bc605381729ddf0b741b34e858dfa3a12776c6ad0d7212e2775c59f09653ba62b485a10c093b9e0c881c1037e1b6c1834ee583220702771c6d1060d3b86104820704e13b7e1de83ec9dbb1ce411786049db7042c76b4ed9801212141e44ed78416013a76ac201066d3b4e11586271da3104430244b383d600841f844af896612bc35d4dbd9b7a193c6d84ecf84ca0b3a766c6d106153b2e09a830a9d93189c1384ec782720c2a3e4c8a30f913b0e1038ec29d8b0d242e68a569d8706440f54ec183d6004c0274ebf841207b2410c8a110413af60c1851f0aad3aee44b889f10113ae602484d6825f116c25e849a825704ac09780229d6f22cc4024eb58e5a0b64372835f1d421d42759c78111693a1e74384ee9d631cb41cb863b044a1d54750835a9d37157c36386111d353abe16e830a9d5b159c2c24eab86d20dac35285f10e953aa639b841109d93a9e2b383d90b193a96361861306f21cf2751c72d0ea61d5434285d50e793a8645a8e9f9152201a74ec2d506ad3a6e0d185789d3308bc1b54e978f3a22844184e958bce22d443ec8a910f93a4e1dc86cd0d9e0f6a748c8b311613a3e36a874a9d1b1e1445d4e8b89da1ae41b64e8989da3a1e239847500453a162b4864703ca16aa741c6f90ed13a06024804d059d) (ReplayFast.packedGroup 6 0x34fc1408df4a00b0d1480247298de21b3c26487228e4f1c9c34e8728a01704140818722a0131c7c390810b0695401e36784670d7540161a1804ea0072d041f08b1ca0031bcc2e883430e411e1e39587869fff3a4442f4f078ac218dc3748f069fd3183c35f8f49844a3b061cb8ec09e0f07342ca4ec18c7622c639588b09be303dc77f4de78052219a6e6c6a309461c8a6e0c6bf0c1e1cf6395873c900b15a47fd478392821cac014858508961e0c7f38dc1127223d4464860f0d7e3f6c4858ffd123208841bb880519be25143c38f0c99bf1bb466f480585b23f9c4648377044200a42c289390d7e183c3958391100937063c18fe7128200a42c2802705de24e44648379034637047f44dc58dda3d226e0c783046a112c6f38dc10d5a3c1a6e0cde7008a0bbc023844b12821e0c014858512723f9c46481a31b820d2c48582350086009c6e88dcd062237147838ec10d4a171c3904de787421e0a6e0c23505c60e6c1b78127126213cc40389348feb1fd43f1c88f0fc521b66e782f51c41219e267848c900f0094014844f08611e0e3c185fb0ff30094014842e8f07250401485850026009c023844b0f06379c3a688671272238448c88f50abe18ec11283971fb6079c48583af1ff61b9416c893b039a37c46e085710b2a21a443688a9111e201c3fc8f0d062a0dc419883029ffb0df4757c0270da23aba6f3c9450dda3da428f8523126a13cc4984867804e23d43688fea8f0700a42c28013008e219c0f38ffb0f063ff43a6804505de011c1a5801303ce009c1d788e11232242c49d8397039a379a7fecffd1271379e6f382f51b813ff648588e112760734023801303ce009c41b88c9034637127fac7b502251e0e2258783128a1bb47b4815919bd1e0e023801310ce079c7fd8941005216142258ff5128a1cac3768cdf072224e44708919121624ec494860f06ea089474e86370dd207343c14e9d844a3a727fac44b128a1bb466f80251fea0d8c09e4ffb8b8e1bbc66a4f1584ae1812433c0290b0a219c49c48819ff20724155828690cf1bcc4a082ef0086011c2258881058e3fe4433838f004e23241bc81a31b9d219e0218047058e183c2af86c305c63c544a288c906f2068c470893b0c76087c3708ffb07223c1c2fc867b0b5a15d442f88631166227c43387e10b2a09fc1264ffb804e0e746e84ff98b8e3fce31f867a9e2b0e7c66f48819282183c2af86f30e560094014844b1fe6337c4a288e10c763c5448c8375044a0b541cb83571016223c44085e71e0b102c21748b18e7a3c14458482d911e20b278ac2e3045e3c527fbc50d0e9d3fd601281449fe725041c8860f0d861cac470883712320dd411282d5100b0d5c3c3c78710092e4e2418b928943128435d4ff18c0610ba7f7c2ed0d753f6e3688fda9fdb1cc4112839306ad20de0128027106d3fae16e837d0615219617c8865111e1fd27f4c38f1b9d3f9e0128027057a08ac1394fe5849a218c44f87e09fc717e433f4fe18fd2202a44bc89f08b2225a75dcebb0d353f6e01382db06820c227e5c1a318853ef60f98c6699cb0a4414c836e971301045c48076906f08bc41b40d981b23bfa66fc6410ec5335631f85a6987725ec4bcc467092516162b3858490d721ac44f882a8b0b1b342e68584906f0e0413b444b8896009401488338bfe10ba3e1c4c909711e7644788648f1b00ac450879d01191a9e31985928d3f22743c6804088ab20dc0ba88110f85112e7ed869f0d4e25e42e885f508aa19fc7ef85c70c9a30ec225871d10663f2a664c0411f7a06925eec6bf0c1e157c1848307033e0dc42ba873d108b218c44f88aa9067323407d8cdf015e02f405b8bdd17fe014c015808d0f3a22843dd8ef08897337c34f86a71fbe30ec057872319ca101407e853d089620cc418889d114221143ce84c50986125c66a83f1077211fc6644cd599aa00bc081804f017a02dc5ee8bff00a602327edc69f0d4e25e42e885f508aa19fc7ef85c70c9a337c61d80af1fc21c8c67280fd0a7a3f8c1f98fdb016e3f127f1ccdf19ca101424b84c3108a2274419844c9fc3337c7f084cd009e02dc5ff8fdb086e12946744fe199be1cdc39a83f31fb6335405b8433009e33a426a85269fbf2dec5ba87229fbb13540274b75820e2dd244ac8a9112a1a6a7edccdf19aa10d45ff445592f2114c22a4fd98d3e1ac42474fd19fa2268c1ba899a9fa30ddc1bc8a4688ab1a9c34f84550e4617447e2478f8f1e01025c9cb8f01ba210e42187ab91461eaa5c7c40109892e26629878a96cf1efc0be445588a6174422a87370e6a013c266852719d21cd45c48b5596ce13fc280850316a92d9e7e88b670a162e4a5c4c7370e6a2e3c5cf8b570a222e225c7c7370e6a3f5c5afcb8f0a0a2d7a7ebc5070a122d427eacb351fa72c847e8c50d16293f3e5908fcd89ea2c1a77ac2b506761fae3fe87ea8f2f3bd43cb43df87be3bfa22ac4d508aa013a7e5c105009d3f265a4839714193f1e7628b4895871b843748ac28fef227c3fb4fc58206013a7e1c4530cfd3f063638fbf913e225e44b869a9f6b22744224fad8f763e96450879c9e2305d4422889d0f7d3b1656a8395154533b6373849b1e22164a629c8a30f2d2dee0848b7492f325e435385f50d3e19ec33c87211d8a0854062804f004e00a46768c530ae23322462c37706ea)) (q (ReplayFast.packedGroup 6 0x431a860c63b0ead4236169908ca13b08d484e50bf85c60e7c85f90c0a19b0da41b586ad0bf21d8a865c79b0f5d432602482cca18f0e6c862c23506dd42be37990aea1870d0485850c18df20e7c3b150bf8bf20dba85ec2e30d7542be36890aea17708741b650b983461b1c2ba50b78bca0d7a85ac375110942ce31d8754a1630b6c771488f8df2192444750af86821c8a856c2db06820c12855c22b04e942a611582a4a14f08ac30250a5814e01da851c1a305f1275e307861313ad4286376909f899e1c7a84ec37d1ddd422e1be908aa1370b742388eeea133083c16650978db63ab2825c6cd209542563768764a1271bbc2d5509185a61b0c846508f9e6a3c1a7c5cf8b062942362b086e91f7d422e16e83689d1b18f474650898dba1242843c23b06d542162d685a6a1071e4c4524f779eee05ca7aac45b1ea942063018274a0ff0b641ac507d841607b283dc6dd091d41e6232848ea0ef1b74183507587a6122a3f5c08702890ade3f582b6a0e70b74183502b870240aa838c7ab0f1141be0de906d8c421632835c61f07b53cf60938f3ca0d310448285067824e3aa2832c22105aa0d72831c62520c30e343a54eab870a3aaa82fc087085d41761178eeea0b708e482cc23b0595415e083804ea0ab1044273504b8dde412a3f7c5c50fdd414e37a86450ec1414631380870859413e3648fbea09b16b438f504b8b8a41062d285a90bd2191c7a2904103cd41263f3873ca08f191c2d25045832a06fa821c0b9054941060c88586a07f0ee41f64f7b85be3dec249503d8e7a3e1c1ac503b88ca122a81cc237012a0a9281bc817079540d610681e6a06718743698742a063225445a4f9d8c3a3e72817c6cb1e1d40b610c85d2a05708bc1b6502986fa0db2813c2150695409615282a7046607aa811c1f90d3d3d1e11a83668fdf187c7a342b58f161fbc15a501588ce401e1ec848a9f3b1b4c7564f8f87b2119426386d909153d8e30f8f629eff19247bec6ed0ec13dae30f86d91e8f0f647564f0f8c461d0a785c20f038d3b9e36587209d9f085c2e94eb58f161fbc15b482b90563a7641d849a9d1b087c43c4e8b87720fd2743c77b0efd37361758f7c97bb1cac5ee4ced8e6e3e72672c72d1f1d09f631e827c96eb0aec80a48b38ac233b2454c7371d0d228e0138ee691431b9c7bf489f8e723a2a44ec3951d69226e2b08e8c91331aac6e648938e6e401a447c7351e8d223639c8ce4910b1cc474e46a78ac21a9a441c21516e90c36081830c90ff189c787487587263c2a42dc72d10b5218605e8ece86b71cc41ad45738abe15ca2c9c5610b25022e015808a811f00ac047408d80560232049c02b01250246015809083a300b40e841d3805a074a0e7c02d039d075e01681d683ab00b40ea43e5805e0f921f3c02f07cd0f8e01783e287d300bc1f447538e5a1d4a2cac5610b291f7e45487de90bb22a4430479391661e4a006c8850019206e442881a8faf22143eb47cd910a1f323cdc8850f351fb644287ec8f4722143d14835910a20d2412c8851049206644e88749027227440c47d5913a1f523d6c89d0f59063e409818e8fcb204c3f2483f90ba20fa43cc88f1ed5218e447888c8fe7227c3f94855913e218a408c81110a9207e408881e90ef204443c4829902220a242cc85910ed1fbe42c87ee8fb321643ec47cf90b21f3a3bec8a30ef9205e45188168ef722843bd48579142215a3e8c8a10fa11a6e44d869a8f8b226434d479391261a6a2f3c8830bcd1e4643f85e6831f1f140c740418f2601023c5c79100811e263c580408eff1e24020400d8efe00323bec77d001940860cf8578909b22d4454884d09c13d663968f5886af1cc41ab435f8e620d7a1acc73106b10d76398835c8eaf1cb43ab44e18e5e13822bac55f0ae915de2af85768af3157c2bc4cdf8e6a337a66ac56919a93d7e3138f5e900f1864403444b8e66112a74cc7391d313e6639c8f989f4708ac7d147678e6a1d9a7b4c7351ed10a5e10482969e03081c7804f5b8e663d6a7a2c5671e890e0e11783829e5f18e47974f318e6e3cc2779c7371de53bbe39c8eee9dcb081c7724eeb841a3baa3b2c7350ec91d8e39a87628ec31cd43b047698e6a1da2741c7351d05070601381c089d71cdc27544e98e6e13a21b7c73906dd13be39b84ee89cf1cdc27344ed8e6e13b27c8c7371f211d1e3998746833b15b40ce43c38ad60f0a2d5c5690b55161e2b385868b17159c2c545a98ad216a22d3c5690b4d16962b485a4837f009c0df41c7804e071a0e1c0270385071601381c487b700a41ed43678e720d9a1b4c73906d10dae39c836a86db1ce41b64ea58e563a922c4c5670b1116362b3858c8e971ccc3a547498e661d223a2c7330e891d0e3998742974b1cac5d24f798e6e3de22c2c6150b093f9e30d8fe69f031cdc7c04e9380523a4a3bdc77b0019407e05680b11b0d40766ff864f1bf1406e5a28a0d055a26e21f8c3f10ad60efc35d44718bfa08ec11c86bb08df11bc2388022a03317f480c4b9381f22e4a80cc5fb00da3cca80bc16b065d3a363198594905f3a344175015845602e405f82a31d8609ca1dec3bd07dd404e35086a90e3d3fee2b481e51ff5404636685670b0e1c841089008a01f18440d1824c974b1cbc3968ba49767157c2b08bb2a01b1b3c2698722972b1b843718b949a7f) (ReplayFast.packedGroup 6 0x46b6162867ea34f159c2b58f0f07b543c68788c1ca27721643c5512d8ad215ac25283f4a1e316446154eeb99c6337429e8c389a870b0c10c867a9a43313c17a8c8a97ff455c2b94ae9987e15c46424ae58422070a111cc2105ea306a0e5c1690551063e11181cb03420b5c0c74ae38ace15a402685d292070f8466848f98cea4432460c38d0e531b4c3a547138a1a140c57245a395c6141c57445a18f16200476a44b38bd217c4152403397fe2ff4017802d1a8e34a4019859f0b42168c460871f0e4212ac89d4033806600b469484b3065a0ca419087290d9e00bc6a38bff07e112de3108eac896700b4694802f1a8e2ffc5fe871303d600740cc88c1096e12cc07948c18d9e00ca393c105095603ca389c02f1a8e01343898d4f09560fd400f80f28e2700b4694820b041a12ec3934033a1e21b440168d2900660c8469b90f1005e351c3898d4f1d261b343888d431df2240c6a94713805a34a401983211a6e43c446084830e26350a460c02d1a5223e417a8d210d9a3be2389d0f1005e3a4c6a34033a1e200bc6a380331d26350a019c02f1a8e3bac2558d4f096a354424b90f1005a34a424188c1006623e489691a70ade3be4690857105ea354c3898d36a25b14cc2988d1f1a9a0404061804f1dae081c69b82f51a4100ce2418005000600c401982ef225a037a8d5c81b079146a61dc83daa34f0014018803309820f348d2c81b108d3bae8d38d4f005e351c0168d291dd6354c8d491a501e546a6878802f1a8e007c00e83f5005e351c0168d290b421a743688e930d9a46646a18d21090615c44b051a7805e351c0168d291dd6354c87886d11d261c543668d431a6e3be4481cd2105ea15c448150f1805a34a40178d4717fe2ff487881050956469c079801f226e168c1fa51a7865a0ca419087212347167c1f8519d841a1c9a25bc4b1096e1aea878c02d1a5200bc6a38bff17fa43c425884b70d760ca40cc919d03d6083438f519d805e351c016919d1a5146860bd87bd0f56036a878c02d1a5200bc6a3919d005a34a401791a11a8d12ce02683f509660efc19690f0a343468c77591a1234b040c39351a3865a0c8439151a181e63bac00e8727233f082c0f5519d8b3e168c38f519b832206fa787c6d51e1d37861428de093c71b0c35f89e2a333070c77c82130b4d465e174823906cd40d62d590350b4946562c682131d59464e30f83d50b1946463138276a31f02f4062842aa31b1c1438786ba8cdf19bc3328604a317104427548a9826222a41b74f3b8d723cea454c603047208ec454518988be13828c3c6e51e45461610881c6a30718fc2e38678a3031e8c3dc4683a0921d3a340c6830bd21a02450c5611141139635c84e51d120dba8bfc8ad10c6194279dc4ef082e3cea7fbc6e31fed45f634f8b66a17b1bcc85e517b9ea204c4301836ea2f31114206843ca17b1ce485e5177901e22f47914ea78db23a9a8bacf230bbe0d5a1aac5e106aa22523e2c8790f8945ce28c8760a2e3084c0e3516f8b8a1c928b6c3e11e5e144445c882d087945ae1f088b2a2d31cd437c916785b61aea8b2c22106ad458e2818f82a2c316b41558652a2bf0f642c2515d8322079a82cc6b9226a41641b6515b878a10ba8acc3d30785455e42e888891231f94448515585c20c1a8a9c61f084e10bc75680bf0b9e013a8a8c27904ea06c41188022a29f119c83d514d8b5e15ca8a5c6ab0e49452636183750e793cae795874ea0430f148105147824e3de28a2c3d90925450e093909b88da3aa24e9c7392135273e795865093930eac07949c79392274c4e384f3139d274e27884f713a527462e88783009d27264e489d109ea27528a0c0d101a644fe38887070d7544f614281ce834b0bd40d2513b82061c7438a87090b4e0c8489cc0f3226f034c06886ba8f4f20a43d350938bd217dc2154431a126174a214c4310bde10a222ac0af08aa111a89ac2e904720db2899c0db22630cdc40087b0a25f0fdc1d980dd225b44541e4512b8b220742894c0af16cd449e0008072a24b02ac3bf45998b320fba891c5f10c0610b2334c107016a3ec232fc6690cbe1812788cf110981448636d858ca1ff19143b447c7a1fe1f1a88fce13087634ca88ec0bf08ad432602690c8a2370b3410a82170e4d3e462088f90a2331a74355848ea22f17a42fb842ca14f189c8535115903e1eca889c64f1cfd44460258456a21f0ff434f510d818a115a885c2db1c81442637e864703ca169a883c6d70e95441620d84230c09440e26b86cf0dde1aea880c48709121aea87fc7d103a143f63d687a0a1f715fc1ed40d581aa1aea87cc7b110020cf287bc195038543d62be81c2a1e71b342c34323895640fa18dc32306361aea878c3290d7543be06580dca1db12d41f647cf8f9e1ec2873c05321cd43ae629879ea1d3014c04750e7811a1e7c62980728ea31cc48728879101622e43a850e58d1e1a5c871cf2321c33a841ab50df841e070a86ec6dd060e0c2c86dc21103813906379832e97331ce43998b7d9fa229744dc837315a92dde5a08b9916fa13cc5bb4b9989ee13d45cc4d939c8e390429a8d92908b21142b946938d260d5a6c0c0a30142360286cc0570119435e05780a51a3131966668c650b22338286ac48101b917063c588590b81434e30986c10e7943460c681a4a19f09840e050c785c6))) (q (q (ReplayFast.packedGroup 6 0x1afc2ba52b18a364abe957812b09d213ac23a841700454abe239841509cd4ab620880870c4e10ba794c4111e514aae08d82dd205540862278087224610a4810887ea553114402751b98e6246e2953c21f201d3e16323910903ca16b47c2488191022012952c22b0c361812951c3ed1d09437e313919121be09d294fc379043e0ab4752900f0fcb1f944575049a0923c8a7c5c6e9039a3e2c94f52a1a2923e1c85a529f8b5e3c1a94ec2d506e6459293dc00d0f720452905c0f52415454e3669152a20715a48814dcd8d723732092c60b024947ee07a9276a34b10048d251f183f247ea8bbc0f523e144ce07b913288e31ce4238516d8dca45da0dec38703791c4e204927a8b471c4c2d145e38c7245b21aac5e306a9439636d91448bb7176c87248a3840e228a94ac2d9252940d63229034a30f18b48c3528787f64a1a93cc0f724f1471e07b91c6a49b02949265203814a480a904c0a52411475e0f991d6831f157c0c751ef816e47ba6a1c61b1a854a6e07a80dca1cf027c8734669843219a2895c1f9225506960fe81a4a1431dbc85052918dea4a42130c0bd04c149f6109927ca20f0e2c88350f5842643d292cc41324b14876059921c85fb084417e520d8a82483291dc20d247543460f990d091831874460510b8682442a450c635114143a604f90e8a19f083c8674d81814a360286bc0b121ad1fbe36687ee93af182c4eb50158db2405244dc6e111351a9e37086a690eb1cc443a4861842a218294cc775205d4576103915c80cb02dc0324033805600ca8dfc0b3237d43fe37a90fea0df1b6c83752978c463a3a225c5ed08953c060c88f009dcb009c7725177872a45dc786529584420e541ab50358dea40d2937c2e124dd3e6e79c8f97023e0db2092d049230d04860438567082233b42178605024204941ea8f9aa1570af4855526b8dda49aa8c9c18102fe013a0dec6db037a21fc8c98231045a008c170830aa52717542ec90e2a523149487f4fa7842a3e9a130c20f04c20b3a936c53724d94a3e92983daa51b1014058877ea517188c3a55289902e21ca943c49908660f8a84bc1bf212e0702942c1f90ae2069e0c681a6a5071bbc2d252818012023a93fc437012149f62bf81c2a1ab032c07c90d4a4f7081407f869e9de3186c33e43c990261a7c00283c89d2f3a5c22347978f2e3bc293cc2f501c51e363dd80070f1949de24291f0a44314bc9105275850247b2939c5e90bf209c23f6c7ed0f8149c605c809a80d7085c7c6406980d601a4302526f85be008a7d7c1011f5d49b61ff847f234b46941e4526b8eda3da2934c649075a1d8a76ed02b1dba499e091811f1e651a3635186ab0e450a9e2b585690d6a1aa41f784b8853f0a9c2fc829e8bcf1a3c34685e6a4cb0e7484552638b8a4422394c61d0e51498645e8754a4bf1b0c341506ba0d610b27a3c2e31e8d49762b5856707b54536304914c91531ae427288a8a4b7182c8a4525980fe08c403648b387c216bc459525789da053427352558a461d9206bc6150b0d035606b80d4a46b014c91a4ea78c3e3a9a929c61f0b0d096e12d8604a46310cc9185251831a073a927c3ff1ee946de8db8072a49b015c901524b90520102921c01f248549263868703226d491e29d8174a48b014c039427985ea0cf2137c26f0be209e2921c4ab07d900460848010a4830424900523f85c23b8a91ec57f092546968d284c0a477167c0f55239837e12dc0e1401180223eba2bec6d10af948de29c817ca46b027c039523380aa01ca918c3f907c548be10c804ea45b119c276522b84160d2a914c09f086e439a913c053013e0232912c1731ee73dcc19d52238f561ef40b9522189b62c8266fc76d19bd487e3de817ca43b0e848df521b8426013a90cc6f90ec9443e017910ea42f00440275215832a0bb2007c00f009d484e1fc8433088d0c5e024804b062e0bec1a552119d0208ac86442fd85fa070a907c02f07ee45f2030c0f521dd017e02f80610c09483608284a709ad482e0be87bd0f7e1eac34f800301b9482621b808ca40f0a14045519b840e466a902c7bf02e5480e21a808ca35b186c8d65201804a02ec02751ff85220a7430251fd819644be242912ea38f032c17a80da84a707dc8e3424b849617641294f1189023c422bec57d1df147ee01683fd0b221e2c3ec81d2a3f3012c1ed8021038547de23284c90d9e12428fac45723e71864217406580ca0a4404d51f182ea3bdc06e51ef852a07a400c809aa3db015c04551eb90ba21a2031c0631e6547a61a08ae4a3cf2b348f2c3951535478e06781191e6530fe8e48c3f05ee32028f0c0a117e9477e3278c2ca3bb03e46184ee19dc207aa830c6250d4241828edc59114c9476617980f701b5471e1888336a38b471466283ff19b53ef68e38fbd189d475e17b90d0a3ab009c0128276a3a7029c8e8c05500e1473e2b3856d21bd473605880a317e9472e0ab82a8a3930bcc17a8c42a38f07fc0fc8c3ca38b101c2018cbe9993063466451c3814e02bc5ea51c1805a00ac5f251bf80b6026a8ded1bd18f207d463351bd840607e462a51bb8cea40b25c9c0cb172546e643c880b06b92d2e2198499169546de3cb817495cb159c2b68ae49813302417a8c02a36b15c46144eb5815a3ad2535c48514d546ce2b3856d0426070a8d8ccc70906338a8d7c4831861) (ReplayFast.packedGroup 6 0x3b4639b8ed0a4ff029493f53c18dc64f029b3c80726cd4e0e3709382a6e31bdc9b8534b8bfa4d2a85cc6112171428636790a085fb065417e53f9870a049c1b686a527f2227a7bdc6a51ef5502e0c1851d27a121961b986112172068c43254098b863daaa03c0f50f1d501628f8f7ea80717dc27345a58dea1692a00c44f0cfd4ffe2d693f6a7fb2cac27a910716914fee30e935882434bc439b8120a7f317bc3a553f78c5e111432853f594b62764156899a9fdb0b647f653f3844a0d5a9f8cb070a062c129f7c5ef1d1d4fb615e8ef0a7d7047427653e9845a079a85bce9f1e7e42da25bc6d9096d472e0ac91caa7cf111432b53e58c5a19423f6c7ed02e53fc67f88f5ca16f42dc27053e3832249f29f0c5f7085d4f7e39882210c1a21e29eec5091eb14f6e1e28492933326641c389e8a7ab4f5452e53d988121a7a9ebc22b0c860af4150485188ca131c83d45dd901e22f4406885108be14343ab85dd09c14f561c389b8a7a7190c15153d1898e155a3e3c18d0f8e06a29e7c6390c5a2bf29e6caf72797140c57a53c98a222c4a9e1c22127854f1e31c850f0ead4f0631c85110ead4ede31d93c0a76b0b641ca92930e7a4ed49db53c584560a8a9e1c62d22d91bee2f785f70cf5098e37d86470b4d095612a82630c094f0631c8a1aa77f113c340431586620c529dec07d023205029ddc07d082610b29dcc61f1e72008c1ea8426a76f4a4c82453b5914a177c75b8f0ca72b102c3c8431583920c52090d39502414ece3168124a76308b493e53678c324d9a9d7c2d9274d4eb622b9116a58b18b431c8b629a8708848b64179842249cc6a1400d801a1f040bbc177006a05e241ed2c5107945861199160a757040c07953a9916e11ec7df53a784420ddc8698f8706ad4e962888af6a2f708340f64f3b8262148479d917a9d67148459049d39d663fda36bc6d706fe274a9d1c62d1fed438e1cb863b044a438a3e2c72d0ac218cc3e253a18c722bda9cfc6d707161d129b4c6430e6e18649b4463d881a18f274ece9d116d4e762fc8274a737110c21f53998c3609ca9cbc1e1065d4e562fc8f5ca70718cc2cb4ec186ee08843098ec08db71b6c9c183088b4308042d050d386ee434a841c2d5210645229c9c60910f147be10491eea4eb028c93a530785ca4c1a9c8c11d21354e3e3018415082e4754011538d8dee1aea9c5c2ff0d754e2674f869710f94e1e013830aa70b18ec8245383837606d40f445e18e5a17829c0c3851ea54dfe31d8f22a6fb1bf466a537b824e462a9bcc62d0c1641229bbc7370c863b4a34dc6a505a21d2c1b883568bc3176c34d8fbf101e22dc8ba45db8bc2176a7b2c6431ec94dd672484831c75499608d9264a54b190c952537384120b1a985c561081a4c2a9b8c5250ec94dbe1d586f90ec54ba629183a502624ba29b6c38726c54dae2919300a6d31044989cea91f0211cc23a93130c094d9e0148025008647d47d953658cee10aa9b1c2bd04563d720d8c38705ba08bc76e887f03623e6a9b0c1710279456e037915aa6bf0e147a3535da5ea10ba2d2c6450b494d4637b864926a14d6e2928768a6a314949a853598052009c2c65357874a4d229aac3a51f314d4e3249351875a1da29a7c08102894d362b08635081a21e29a5d26725854d2608d908aa68f0f6c21753458bf61aea9a1c6f10da20b742389028a6830e9c7c2533f870e4aea99ed26f0d754cee22d92fc8d2f178434b8356a2c3078c8b053398de61b441a08724a66f21642de53358ae20f2a999c02502794cc626a84cb01e54cbe3669194a2971a8c8a5502985ba40a2996c13125854cae1d0836aa6530b74960463d8c7a21e23ebc7d70f814c9e3018272a64b0e0479e5323832207a2990c37d1e794c7e046931d9f5a05d28dbc055014e46da98dc0cb01b5468606580f523414c6677b8174a62f187c2c453158c5e194a97ec56125f94ade17292b69fdf007c0108feea62708dc1198022a623078488550ad8da242b27b8c16f012e3dc2987c11d0a3613a2986c46d0d754c2e31a887aa61300841ea9194a60f0b9c01153058dfa16a2883c623220d092e448824aa2af455c32853038a364c0608e918aa5ff082c14f52fd8dce3efa842c80b0fd2218c14386530392421297bc08725f24bda97dc6450dea169a97cc38703121faa97bc6270bf2445c8c891d5036e4aa297ac5ef0c0609da979c23303c60672978c027004a09ba741c64907523a0a84ec3a121393b4630c8ed0a5df085416352ed836209da82ec37b20b94bae1d1823506d54ba61b785f90c061da435584eea5cf10742128604a18b0e8c86252e58f26217a971c5e90bee109a970c3c5084d4b7e3188652a5bb171496dc6ef0b4d3d1e1cd8f469ddf0e8477752538d9a171492943eb87d6008a96cc5f709dd4b5e77282a105524b5610792ca9c23110c2144d319a6210ec70852d38c8e078c0ce91710b4d11de06282ce87830f0423b48a7914e180c2754b978a162e5a968cf4503d14b3e214842d00523ce2966c72f08ba2252965c0b7059d4b2608d92c2a32b16348ca81bea58f046c86352c59f12165a961c2e3073a0dba960c23507420dba95fc79d10c615d41218652a2c3191c15091610b4d4af62d686529ddf08d477752bb810e060c0a052b9833e4aca95bc23303c2067295ace851f3e3b7c27652b38c1e)) (q (ReplayFast.packedGroup 6 0x2d1ca6d868b19d545960d189ba8d17159c2b4902c8a871aa435b85430d165304197916502a2511c59a4c7b98a231ec1228bdaa88f17ac3508743169230e429784f319ce2cac0af8f80a2cb17aca15856b0ace1aa4a2383db22ca538e2fd85eb084d459635486a10e46511c2fd86b50a82139c5a494e31621417e1068f4293af012c2e9468b8a86159c4eb85690b5a2d1c2fd85eb167a2d0c304862b0d16417c42a888b0ca2110c213505fa0c226ec2b38b3d0bd61a843a590b90716297a345cb470ace2cf430485690a86275c3ba8b3520c226ec2f586a10e960dc42d686a90d6e0f142e9820d065e0e4482f888b1112215474f90b90ae6297c345837f22ca2b5a82fc567167a18249fb8b0093af159c2a187170b5a1adc2b686a10ef2417ca418b4913ae2cf44dd86bf29ce0f142b9885511563a946e08a5f06e20c12a73c5fb0d6a17ac350848b1622109c2a284e729c713d4595505f96922d1c2a194e30ace17ec2f5860b167a417c35f85ad0bfa159c2f58569078a15cc2e98855042622aca348270a9cb15a42b583eea9c715a42b38ecf0a8553760958f80a9b7159c2b494db1679535e50782ad13750f1e2b38b3d16223bfc1e3925d19890f7e63c802f191615a407d80ad16860f7c58f45438d6e1a84a6f94dd0a86313ca6b89bb034653861848a5ea9bf159c59e54dd968e15a4a6dc5af168553663278c7aa9ab1aa42fd85eb0d421c8439287790a965352a6bc6a90bf617ac35090610e421c943bc854b099e535692e8426a9a715c459e454381d615b42b38543038a009c799807b004e159c2a186a90d6e3be419794cd29a3059c80c54cf8e421c942658778a99b1adc354949c8a871adc3508543060d532e35486b70ad215b40f4949ca9931aa435084cf0e49150e35486a10a861c82a63c5670ada097c9fec20f0381150e1c58542a3bf30dc8ef8c1e8a871aa435087250bf61ad43bc8543099e139c9fe8b10a98b17cc2fd86b70bd63b723fac2d50d8e08840d1900f0fea0be2a61c0072535018e0678062a983159c2b4820d0ba552fe2f885f90cf552f605394bb81ea05caa5cc23b025a4b0aa5bca03055a26baa5ac09d00e552ce70b8dd9048a344273ac53b0a7239d2a58c4c90e3d52be2e8804ea95b353421d8e68a95739e473684351aa152a62e39282a8b7184ca2d539b81124e6a974caa30726283290dc0272435490e921872681bf037c00581a8a5b304c497486ad0d724b62a53c6f3112524ae495804ea63f014c98f47f98c0617c43fc4ef584023bd26f8c8b51d3e22dc3f988b90fc61e74308822105aa0dcc36381a321723c3412682f928c215e420182031be14a0622f92fc9053010434f88290f424a041f242878c6e0a1aa52c68f10f1528e1bb822129430e5ca4fc63b1161177637185dca93b0574197435f8a1a117c2ee90b706be22d42ef87569e271b9c789533d8da21cdc2fd841726794d1639b934509dd526e22d86e30bc152663708756a92f4a74a4acea12781413e22e904ea727157c9c9549380fa10ba7a0c55f0c1e3d046e045e78bce4f1aa48c57910aa22ac6e050e18f3a42e2458c8b129221a2c87054919e461a14458548f86ee4a52a46c395230d522e1c58304a913182c39e51758dca45d2a43c68b06b93f8676f85aa850f0e4c7f681cd1fc20a1aa42c6d122ba079c1058304a907084c0e0423985d208e41b743d787ae124a789c6351e2552063708682a8ff1b8c341530d80ba008a3c3c73726191a6634c86890bbe17543c38356a0531b4401383089edf046c8144b5f96aa2d7a71cc4851c712aa627f850515513b26117837b1d9133260168cc88c8319047b75291963a4a445a0547d8c32109aa3dc40d15e14b6696c8768a8f34fdc57854778c4e3c62a3acf871b81517e2af945ea157186c855423d832608f2a39c619089e104421354718c06109aa37ce0d0ae23722a36c0b7052a4dcaa35c39707322a32a34c3711b81519e2878ac4a8cb3a447a654638a1e2bc2a30c25101520932a2fc6111d1951763f38754a76b0ddc9da545b843e21f2349c7550ea6177c34954598a464d4aa2bc2250c793da6227855a8ee31dc428f8f68a4e7186c939867ea8ab143c7ac54538c2221e23ffc7cd0ffd20f60e4883d093d3aee39682d91d763c32a28c62d0ea9513e2d788a0a8071b949da53838c863b420d8c62725ee06c28b9c02f005a4e0a7facff50f511466351869d0a32500c8b94f658c323d92a26c6390a1e1d3aa25c3a50a3e1d92a24c62f0c622872a23c4cf22771b3c39145bfa27616faa22c6f10e49273e31689cf1ed9510e06082cea883185ca1fc773285550f6283943b8dc63db2a1cc11d1d5150de08e8f78a86b0eac90c543388ce4c3aa18c5ad217120be372843d105e1d3a146c209032e0a340f3542f8dda1da2664c1f3199150b6029808aa8571b2c3a15429805202dc7d354278e2a128c35d5425878a1232a11c0bd059d508608d92c0a83f10449b3541d839a2d0a995c23502364caa7cbc61925821adc7cb8f64a837046c09f5419823640aa36ec37d0dba41caa0bc3d909195056086813ca8031864a004f5b87163d6a747c38b0c2e3a3aa09cf212336169aa08c9bb0346297aa07c38b0e5150361ba8a5e82f30b0c0bc47c783e61f1a985c72f26153d9639c8f64a66b100c99a4ed38e6e3b4a984c61f2611) (ReplayFast.packedGroup 6 0x2acea0e8aa493a303bc38c85f3280103be0778b348d17159c2b491ba81df03bc38c871d0ad201642b6821903d61a2c2f985fd05520a8435486b50d6e1a84a7288f91dd6472c0a4934509722742345c0ef0ad201642b6821903d617cc2fe868b156619d4574c16705452ace38c871d02a23baa4e8cb5f19cd264656b8393154903be077871d0a871ad4350848e81df15ac2b383db0e321c742b480590ada08640f58c690a8603bc8d88a288a871c7438c856b0ace0f6c02c91b1156503be2b4941c80b301642a186a90be617ac3b9894501de19eca798ee681df016483089bb128a159c2b685430d421dcc80081c10be617ac077867f1322401405f8c7a932317cc2f5854300b21dcc077867f128a1a843548723020a114ca5740ef8a8616b42b38b3d00b241844dd8611128a1a843b985eb0e8a0dc435480ef14be264480594ae9207159c2b693fc831f17ec2f5842c81df17ac9cf4059831e0dc45a48567167a183c4a2890301de01642a185f30bd60d041a294af0e32297c7e1899185560b1416089bb141e068c85c821f1fc9063e4a28b490ace2cf448180ef0a8647a41a08345295e297c4c882c5031d264607789030e3225142a18345295e17cc2f58fc2920715a45a180590ad603c458f83f512062c02493cb49281a2b5a483c0bd04ca04dc1c790c725dd23c61a2871913a10f7e1408c1c81df03bc35b86a106120f7a2d8c20d03d10f7e07783df0bfa17ac78c8a5f1692159c59e80591376139e85c885511563a921efc0ef0d6e1a841ef8305187e297a26fca5f128a17cc2fd86b70bd650341bc8ad71dba26ea1efc3df07021adc354854307be03bc13294f1065e0e4415e85fb0d6a15a426f90291322241c4c688f1124e405c078872b0d8642d416a84e712ea2024940897c87bf03bc35b86a10b620f7a2d9c2091e8516c62d885fd25861aa435b836324ce0cbc02193728b63150c2fd90c726ce499a1efc309071d0f1e1b7838e8737311417a8c8281df1aa435080ef0e4a159c2b6948323661adc1c3830681df03bc2a185f30bd60e6c33e81051f650e6e01386a90be6159c2b686a10ba2520c38b91ad2016013a077c54306720e6c07743398d521a8439286710e4503be2a1805901de0c3c35486b70d5e15a4350833919161c8407d867718f2251c10080ad078e13241ef83f119a10ce60cf856723662cf45a492b310aa22aca3482b78d6e1a8418340ef804e193418785670ada30dc61091b30cea1744a4182ef183e08fc10082b680b3150c35486a10b5a2d2402c87250e42537c5748677175e03bc19c439b804e1aa435b80c30212013c1038151065d0ce62a1864d0d521adc2b38569168616cc19c8ee507350ce6013830f047e16c417781b7056f04147d7804f1842307c04e82b7067116c635486b70ace3be41cdc32f23e2054487840ef8d5216b435087250a861c8433b864d0ace15a42b680ef0386071477c81f1047e47c45a189470b620e6c07d8eb518ad03be0cf86a90b5a1a8439285430e421afc30787770d6e0c1c1b88dc1115a1e743f18579078a03ba62bcc710b2231521cdcc570b22321a077c6b70d420c1c1b8819f0d52159c1c38ee5137603bc197806f04a2088410f8ad70736283a077c0270d521ad435b85670ada1a840e08ee5009a0cbca6694d101de124c26b4baf80b21a8435b8309175d063e0c789ba975f2ebc35485ad00b21a8439281050a861aa435085ad00b21c8457480c30cee251452f804f269630fc10d838f027253c25d7ca5f0d5216b402c86a10e4a041461f86a90b5a01643508ae90a861c8433b85fd0bd63c6435486a10b5a0164390872515d2150c3bb86b5071e2ebc24984d71f960094077807d1e653f2e2fd85eb085d2ebe014842124ce04f2574d4df0a861aa435085ad00b21c843bb87250be617ec35b85eb0cfa04148f88fb315d200a4184842d017a013c1618209065e0544a088bae9f6f14ec6654baf8ad2312c6248c3d1836164429d8bae9f67159c2b68027041e3edc0e04ae98be617ac2d685430cfa19342fd85690ada2ba410481e905823ecc0274ae995d216b48e2830f0d521adc19781511f9547c62b4856b09560fd27e5c205236a03ec457802d1f96312c62480af0b2216fa7e5c571031a32fc65e80af23e122be61e857118bd1fd6933836e89bf1aa435b82bd058609947a194cb065d063e1bc8fca80b316b42f585430be6016433e8543128a063a1dbc48309222c420c7c453200901664a28567167a150c5a483410fea0af4307834114be283ca628ad7281a45242b48b43115e063c4528eb7115622b431b89470d7e183c395855d05aa08941ae887900b2032c0788b1f25fa0edc26f927a8feb0aac19894df14be26ec1bc87f526962b5aa7ad26706d953ce2f985eb0cf2031480251b5a36a306aa65c5fd0bd609cc15e82c3299603aca6854f18bfa17ac13982bd05863d0aa74c2f5226516563738594a92717ec2f5949297432ebc2798ba0a9bb15b42b594dca88f17ac35087428a87150c1a08b4729d2150ca7690611692511c38c871b01e2536c2b494f119a23a2ca7354f1963e15a45a183e1160153be16a837505f153b652f8ae529b6159c59e89bb0346313c38c8c50a9d3150c5a38567288e1de4830834123d21c6459e94db137653a452f54eb8bd61a8409c874aa9d3068c62754478a86)))) (q (q (q (ReplayFast.packedGroup 6 0x9fc1cb8bf118de085405b87f502b60dba3fac919009d1fb63f6831f19620c3c3e991e9188e063489e816917e11fb60fc863719891ba601681f90f111a66016832118bd18de38c8cc68ae705440a78cb1025a2fc22aec15118510e6e050833582ce2fc215bc5670ad20acc0d08cc48567210c1fe91f119790a2e35b86a1298e0c1c8e741a1842e19cc2e9412d8ad215b413d828503de317a077c0ad0fda0aca066c0a1015a2f9a02cc93921722322007c39b066a03341c88059141e003c2f985fd0ad23b0c8e782a0801f0a2c19a82b701de033402c85fd0ace17ac2b4856d001e0c440968c4318b63b8431b412d866a157456b839b141e0a2c2fe85eb071e3c641458b490ace2cf43078335025a297a007c28b1692159c59e860f066a0adc52f855d15ae0e6c507800f19020e3c0d0812d85560af45a3925b1e5a04b22aec0cd072217f435b8f1e873703bc06683910bfa1adc1c98ad7128a1fd219ac0ef019a0e4400785fd0d6e40a419a83930fea2b5a19aca0f051603341c880590be617f42b483351d860a8448182bd05720aec2b9839b0e2e1de45718fb129ce2d221b3c6531e5a522219ac00f0d6e1a84184428b801e1aa435b85670ada1a84830833505161c84a418308866b0cd41b3838515ad0d9e06683910bfa1adc1b38ad688f7322c1888c66866b0a2c06680ef072641841c8800f0be617f435b85670d42283c3b992d729150a2e23d80ef80b22a92066c059154a03bc50780cd128a0cd2096c5691686536c09640cd8ad22d0c3748567167a2acc5a486bf0c1e1cac06682ab05160dc42ae8ad705b2370445688ab114a218c7df8eb70d320d5c11089bb057a2d1ca6d86528ae7003c35485670ad21a84767872089bf15a42b6820903d50e6e3bc800f07350cd635b8eea819b03345db8a5f001e016435b86a1066a0c221dac0e3005e0ff483840cd976e033435b89451dd62b5a1cdd4c929a903362fe85f3176e003c02c80cd066a348426f839a866b17cc2fe85691d860a8c199c167054103361a682ef15660a2c1c780cd176e0dc402c85f30bf6159c2f585690b5a2d2459e94db0d86183c5a3867d1b822dd4456879d0342067c1348579078a47d20d0c5fd0bd63c62066c0cd0b5a003c35486a129b61c843bb8b46819b0d341778ab305161cc41698bb706e215742b3856917721ddc5748333066a2d245a18b3d128e2d1c36186e90c1e3704315903d115a22ac452879d1f12218c7df8eb70aea15cc2c986510ca603341ab81a1076a0fdc05882291d0d2ba62fe85f3001e01646418c8b09bf137c5744bb995660a2c1c7800f0d5217f42f586a10e4246cc78c4bb781de283a559c28b071611ee2b48b430dd2297c2f586a10e8615b48308567038a1ad42ae82d3167a26ec31b86c70ee62edc5a394db189e42e438b885f189a123c3c9847b1621137e2b4856d041a07aa145c0ef0516137c648463794be459459e44df801e1adc350830709bd165e05083f10115137e52f800f19020cd40ae815102ce30346128bed014247b41f8cfa50f7605ca145c28b056e41844a28a5f13760dcc4e88ad6856f137c5a4428b801e0ada096c62b0ca503be02c85690ada09ec0f780ef075e31ec62e40ef80b209ec2fe86b7025a03bc1b694c70ad215b40f78567167a2acc61e837d20565042096c94524cd03be13d80590ad231ec07783710d6e04b4a0c856916861ba431b80590ace2cf413d856d03de31545dc89bb1942087c3b98b491b823d0445687e91f120a2c2cb8439160104b62b48b430ace2cf42b6800f0d521adc35087210b5a3c1c434885d025a26eca4190b929c104b635b941881df17f435b856d0ad60db40968129128a008a007c0ef001e0fc47ef925d099e404a650d4d7168d0fc61f89061001e469c7f2877319413f9688383f0974343c466548af9fca30aa1f8cb4901de17cc2f588af17420fc438d867887e3003c457925d005201647e180ef0d521adc35785690d420fc25d0c00f115e497401480591f8603bc35486b70d5e15a435091ad07e31de426483f129ba31a45d051ad8be617ac2298fa70e3619ea8cfc245171143c666d859118c53f9660e8591186d31a66348cea9fbf1c6c457c00f076f1ad4350848f24b9003e00783b706022b921dbc567076e2cf2421c403081233021dbc3b700b23f0c457856929ca210c2c88b429f8715a42b6919e98af0fbc65e4843997a15c4624400f81de1aa4350800f0e3e003c1db86b50d6e159c350849110860c2c5888c57167a3f0c62382f714bd3f0e2b884831899210e42185fb0ace17ac2b68fc30cee433c2154fc38ada159c10881c10bfa3d72007c10b108603bc2f985eb0ada15ac350871b0cf219ec3a28215018a485c0078783004531a6634859119a50ede0778ceb0e360eda775d26725810ede0778ce1198a1ad435083b69d6b1aa43509008908715b42b38eb5042207048308ae505de03bc7758cc519d61de438d852919c2100407c848301c6210c2624eeba9b62d1a75aceb51dd62d1c077871b29b63314670847f16213ece10a84769dd71ad4350871b09153b768da8c369d6b03bc2b38ceb198e534c6284ca1a9da2d1a63dcab3141d03be2b3856901de40b262bcca1090632525d7cb93180d27462fe86b729e903be4e8871904321aa435080ef128a3f7a077c9d10e321a2c077871d0ab5) (ReplayFast.packedGroup 6 0xff4061802b01123ebc080901901921e3c07b8bc91dae08445e28bc305020634047912b0fb21e922d9c4210052051c2d9888301ee2f222d9c4210fea09ec2d98bc5050a05445e747f5a4ba11e4210808900522efc02b80930f421eb480c80c901b90c2e3fa809f01460c2c210868b178d1fd63fa87990f4248d418584210d162f1c048827b0502417c5e247f5a1ce0c2c21087f50ce22f6a3fac7ad0ad6159c1ed84790ad2174c8168213179249e45e1430b97aa17ec2fe86b70ace15b43509051026653ac09c948306da0c2c64e869918951a2e2b385690d151fb6616842121ce2f02345c6751d9d0ade2fd8443015617f435b85670ada0adc345818f026653ac09c836d181a414492e90dd038a300c34cc2f71492299c1bb899c8d1730041298443031d0ade22180290bd615b42b580570d321a2c27993bb0046032415b92028d171ad42fd810d09da110c2b385eb0ada1a843458b5916ba4184883874b137e298c0e281a3183604e40c7468b8d3214dc35a85fb021a110c1fc80a50d6e159c2f585690ada1a84278868b089210b482887f516d22dac5a789c50b5e123c3fe81390fda437453381c523920b5436388648ffb30e438b8c368feb015c2b385eb0ada1a84883874329d607146188c1b24061e843d692790e3630823f6c5fd0d6e04e4a75836d15bd1a661fc80a5088e1a2e4188fa5249918de2b4859a8b8333aca6c8cdc8ae712045a5455d9fae3f4a262ccd7086a333a129c0cf04a50e6e21b843b199501c68758070856f460408a42b3850627ca13cc0a3050647b2129c56d0ad6009498640ab8156538a0eac209052a3d0a055c0ab190a03dc35b85690d420adc13c8c0f01960754177830901b60a2c3d48c6f1f4a094c5f89133061e3b0c93a8c5e84a709e460780cb0156321407b81d505de036c3d888010d6e1a8418482b70ad244cc1878ec318be094c0b38cb083ab09e460780cb0156321407b82b301b61ec440082b70156075464242f380aa02a403842b384f2303c0558c85056e03dc2b385690ada15ac17a82f3188e325414591b3038a09a46378cc5047e2f4405491d105661e6213cc5fb0bd610bc13c8133185109e613c80a701422f445f8833d804a018a13cc0ab190a03dc13c8172856f159c2b481f1040a08046628c6f0cea174a13cc0ab190a1efc0a48c47056e0bbc13c42b7815632141458c6f040203dc2b4856b23663314159d10f18ad09e60558c850292311c1458c6f04021efc3fe81d581ee0cf20a4c7bf0ffa03dc0fe82788157331c0558c6f029230a405680f507361c64662820305663dd4423871b1982120429c84c4839f080c8874149839e17ec2f58133085d02ae0e780ab0f56159c2b6814917a2009402e90cf026e311c64a82f7026630a407a80db01923cca0a4d4e30156314c0a482b717e2014c0ea8070856f056c0e74149839e029c04f8c2902922fc20eac23f0ab9073ea7180ab18a6303c0ea8bd1039e31bc2b9868b056e33122b9c0ab18a6303c0ea8bd101961eac2b980da856f02ac6298c0f03aa2f440e78c6f056e15ce01a9232839f02a40e791d0856f15cc61482ef15ca311c15b94e3181e07545e8839b0156314c2e0809f0fe917060ff91d1047e068c7d9864d0b810adea7185731852030c60781d517a202ac629803923a208fc0e78c6f042a0ada2b9cc0f03aa2f44a7180ab18a6474c11f81cf18de157610a80c5056f0b3c33b8cc683ab303c065839b29c602ac3d582b7185203d406d82ef15ca311c2ae81d503f607fc637868b19891576a71855d0e3a0acc662455d817e00944218cc5020648ba1cdc02d0d323f0c62f42b7856e31bc08394e3017e009405587c91dae3ebc62f8211188e04e464a824323ad0adea718025042a3eba0ead4e3181e032c05587ab185203d406d82ef15ca311c17b8c9503aa31bc10a868b10c219dc75a9447120d075661480f5181e02b434f87a103aa2fc48f682810506317c658831d1f85075661480f5015a1a7c3df8169198605d429981d5198d073e2b3856d047e091486d8c46815702ac096c3211f8502ae3cf80ab196204b40e782b718dd0cd604f942c856f0adc10a8103009e05440b3802518522fc45e8839b28590ade2b4856b016e031405e8bf1197e2f44874843518ad073e0558cb1039e02b42ae41cf98be02ac6588637198a0acc37480f50ab904b60558cb118be04b46378281066904b613d80ab1962073c3cf8215061a0bbc09682b70ebe331a15bc21518be1aa42f9876124d61c6415b871b059a3314660809d01f21ba2096c00f0ae6059c0b5815d18522fc46618c0f0736436428491a08157040c0e78c5f072202ac13d812d04fe2fc463780b70fda003c10a827b07224bbc1a5905d28d51fb610a8cdf059902ae6638c5f015631bc0fa802d0e32331415987ed0f1202b40518c290feb053c5f847ed81f2075638d8cc081570e4462f802d0d5217cc2fe82150156003c3b187690e320adc662871b03f21db466080f90f1202740e582cc8157331c10a83910206073c62f802d0fa615a438c82b7198a0d2c38d81f9198203e43c480ab197e19dc7d994e520ba32f42c881d5072a2b42055c6b70ace15b435080af015630a45e890cf1d8d073e62f87d3061e0c7c3f68637198a07e43fa81cf031a47a462347f599621aa42f98769001e040c2fe86b7050a)) (q (ReplayFast.packedGroup 6 0x1e643d680e305de473c2b98fa71a4115ce055925d08f201443cc87ad09be023c07a80e305de473c2f585fb034210b42b9867719a631440ff910e8ae717ac05583b70bf6068421680c524ba133c22b4051815606842b487b10c6e01442cd8bd280a31ec431b808f01560edc92e8479005215cc039805123e23ccc0678c108f6302ac2f585fb034210b4345925d08f2023c0148bd90ae648d460c806317f518de017808f01ea17ac05583b70bf6068421680c524ba11e401483fd0c6e1e243c787ab000e038c03982ef239e2f0c7d39279179118de2f580ab076e17ec0d0842d018a00a410281ff03f218dc5e48edb178918de2f585fb034210b4345808f246a429411f89031f7a07545f144df8c6e02aa224c44902be137a2b9c0a700c213e6865923289bf06849b0808e8893023c29785290bd617ec0d0842d018a339c185c67708ad068627c808f0a76023c055842108920c2c07a84f909be04dc2b68567219e0edc92e847918962fd4609852f0056335c66e912d03423edc66d81ff07fa1ba2224c08f01ea13e405e80ab08420edc92e84790052016c0ea8f33019204148f8804f0ae63edc0f8821708921e3c1fc83fd19b5112604780f501560edc92e84790052016c79980c901ba1ec440094290ada159c8678421015e112462582f5191113e626f81370156108492e8479011e241c057830b182601843d9881109f2136c0b48cd6920f02ac92e8479011e00a4483805b1e6603248bb490789be04dc05e856d0ace433c0558421076e497423c808f00523e9c48389c10ada159c86780ab076e02f40148fa709be04dc604842118261adc35083090ad204148f8804f042e08246028c11183210d48ed49c1819645da483c08f01ea02ac1db925d08f22fa45ef8bf517c607f48f88bf3005e0fe437444df817a02ac1db80291f4e023c483853b09bd26fe1fc8f7489bf023c07a856d0ace433c05583b7187e497423c80e30f62200448384490f5e10846448c4b0a5e07f419b8cd719ba0c3c89681a109be15cc6658cdb133b0ff47ba4449815610840478037015e0c2c64481d5066e318c18884491965241e055925d08f2023c07a856d0ace433c61f80e310cb1eac418c7bd02ed20a698c80e28ffb159c2b691bd219e3ef23fac7bb02e91fb667081ff18991e9609685728dd3032c3c745bf8ace15a42df469984323ec22dfc3390ba516ce2f985fd0ad215b410581e903d63b5c18e80c52085168e05680a7178d0ede1db80aa8ae700bc0168c60861702bc8f0418f886a1152047c30b029e0c2c0c7808f01561aa435a86a10b4615442a7854917ea18dc5fb848f17f212e42b98bf28b4716cc31b80290d5217cc2fe86b723c62f7c2df813902a240645f7836f01da054c0758bf90ed2136c00785a31fa60adc1ca8aa916a116fe5ef8bf30bfa1adc5f6836d028610845fa815102a62fbc5fc834f09b610cc56c45b38bf61ad492b44c58ce2115a0d0c5670ad20682185c0ab031e023c5f085670ad60c2c1ed86b50d421c5c247439b8d521a84392430b873610841854449853246fa1cdc30b073603dc07c8c210e3630c21cdc56b0ada00a402d8023019230b461b839b18361ad435b85670d4213140588c1f03aa30740c691bf04f6018c44685b301b61ea43e8912b089116ce60d82ef05ee088c612886104ca1dcc1c744c5986e0e6c60d81ff185a101c262856b0ada00a402d80230192497423c878e898b1ad42b386a1005e112661591a923e2123a1cdcc370bf617ac1cd84491842081414580f7085a02cc2628c3124ba30b460f80b123be30dc20380290ad213242698e8b009e30ac103802f115e16fa262c6a90d4212ec3924449986e0e6c2b3856d042207042fd9050873700a435a80b924ba0e6c1088ae5009e042c83d439b8ad2166c61583fd08422f0492e84790ace15b4610839b047e240c0e28ee5183e0bbc60e80a901ee038c3d586e88737308410285690b3630ac1fe802f08422f0414580f7183e02a45c4418f811e063c61c430b8052018c09e42b5a9b233aa0c7c14f17f9023e055808f031e02ac92e80ab056a15a42cd839b02a6131215ac0ab0d6a1a8424780c30a9a115c21081470ad2166c04480290bf61ad4276901902a60ad491a87951f4a1ed4076809f00a6054c0449019019249ac0078151285a0adc60b8cb5072e044a15bc5091fa50ad65e9843b17ad063e2b4859b185610d421d8c2d18661084099c15f0279023e0558569011e04cc2cd8c2a826702ac09984210c6e439c5e94133815615a42cd80ab056a17ec2b385fd0d6e15b43509051031e520c099813929d631247638c9906da1a6215ac2b50bfa1adc2b385690c6e33440c78133010e04e4a758c1119320db418582b716d62b441bb89c286172da44e0837715b50ade20380a50b5e11244188fa521b10ad62b482a58b36332a047c0ab056e1fb4185808f07ba17cc04485fd0ad2054465982b5020e0a9406085b31742318c1548285142d16ce0148ed6854b32cc66d80890be617f42b385eb0ad219f463982a50506285450b85af14310ad66598cdb07fa17cc044802b0bfa159c644820501ee16cc63982a5239a0a0c41482b50b5e28522d9cc8900521aa435b85690d420a2c625830905ea2994878820916f61c92047d0e708422f642d98bc7028e497423c842100522efc02b82030146) (ReplayFast.packedGroup 6 0x379c49546d38dde171c38f406380c600a42d186cf0da6245424984671226253427989168da724d440086e5005247dc367872d0da6243c45a88bb0f0a24444a686cf005230ec01491f712e6200422f80250052123421484bb088614fc0b89333021a046c492839505b242da488c55f00521afc6e084f306e2124c22c86b908ce22549c382d311f9243e400802923ee1b4c40086e50e9e18e449440638b46379c400890f0dca1b3c01491f7114a3a444888975127e18b43a7897900c5244640086d310021b943a78f830c72254a031c91100c525d6321802923ee00541f694a89223141c2868976921f00a48fb88a51d2220044888f2f121d25b675288f4929718b4305868291ab252c46a496b87223e124b4c6e51d752566752873d06ee23ca497c9291e5e24ba4abcddb1cfd25567c1893a8c4b010c312494f804e00a436c86150b192536021802500523c3c214877308ad21962af8fc090032004432894492973f9c4c348658dda219493493530a3e1dac498893509e625024a4c6070c1e182c9ac8986920f00a44bc49038d72124a446c69d0d56124a432c0290d9e25e2400c801128920466ba8daf0ae23682400c6ed24d24d4c28f94590ed6168c400897709ea2602400c4f709e225ea3e7c6cd20d91ec631382728cff0dfc757463787c23c222d1c045008e010c495437b86f63aba038c053013e01c4a16447b8abe21ec3ee900e889303c431b85a3009e13f474184490cfe11ea369c6d31296141c4a746d38a1214444b6467f89fa19fc7c889488cff13f42888f9112b118de2d1804f09fa3a0c4b4895701e211244ba897d0a0a119c98789828b4703c42d1462588ae00a401284288b47013c01484fd1d0618942d184490c6e255c4be850528e6260a31bc0290a0e14444a69473129d168e02785a30c4a005427e8e8325460fb422485d30c6e19fc369851112a616bc4aa46d3931e16bc4c6467f805219fc4ab898d07c2121472f467f89fa1444980894c8c6f262428889508c4b13f474184fd08924c044b545a3809e009c01485738d9a137e30f858c88f725ac288894c889311ec286844888f725d4287894a8893142c4ab43b78dfe1b4416d878686bf1b4c9fd42b7871a0ada19ec6d105b64e1a15bc22b0c4a475215ac12905d64b020d2c1a503ab1f3c8e34149814a493a039cc7101462fca031c2b7129500de053803700e6470c3458bd901422ef40ea8bc529ca2f4c2c882b500c6052215ac0510ace15a401382b51309052601b80a700e602845de81d5178a470c3458bd929ca2f4c2c885fd0d6e15a45df8149179a0db4568834f02ce2f3a15ac5711785052601b80a700e602845de81d5178a470c3458bd929ca2f4c2c880510ace15a4a638bc30ae22cda01bc037007301441e294e2806f01cc35486a10d160ad401b812d0e4900de0508149056a53945f9805100e61a2c5fd856d0ace433c5f18571007200dc35486a117ca16441cd85bd0e3e21cc33b87c91f6608fc94242b580a202840a494e517e60ecc039868b17f615b42b390cf17c615c4012809d020a013c1048be50b220a2c40e9334851700e401b933682930cf40a441cf8dca0b641af4149804a016c799807303aa15b42b390cf013a1aa435b856901360a64446814929ca05a407581cf26a630f46248c45001e16445688395153d073e0a480510ae2009402d8f33019200d401c81cf103e1ecc24280dc839f014424283d0829301cc02d809d01360a6413d80251e6603240ea868b0ada159c8678035006e319c6278cb919d619dc0a480db0f521ebc3e887cd24a2434423d823f1f6505262b68567219e313c17b8d2110c232a2066c52f02ed01ce05685a3019a094c6038073011e02ae4328060811f1214028407382d214bc63b40518156023c02880730b4610841454073811e03d40b987bd0156497423c808f0f56018403981cf0842094c0a4808f0a76304a0e7c149011e2efc297815f17ad052604780f500a202ac92e8479029210842d182b509be0edc3de87bf00e62f1c0e78bd2876f023c0558149084201442d18faa856b023c0558149084201442d180f5076e0ad490f808f015601442d180f524ba11e43d5807301c62f2417782f523662f0a15ac08f0156052421080510b4603d492e847905690ede04780ab076e052421080510b4603d492e84790e3a0ad65ec82a5a43e01ce62987ab298601ca0a4c0510bf617ac216828b02920ad41528cdb18f211241008c8a854b0ad402882a50ae608141018c6a854b02ac2b4840707fa0a922b9c28b0156497423c920b011d1126224802f07f2023c07a80ab24ba11e43748253183111261db91f119a10ad61db871b19ba15a405583b724ba132474585eb0e36133c08585f300a2052433e85fb085a00a415a8bab01063b5c6344149876e1c7414580ab076e49742b385690c6e174c26481f104263a2c0a4808f01ea02ac92e847902fa482c3de83f90f5615ca0a4cc8918960524224463780a20edc2f985eb0e2e19fa2b9c0ab24ba11e46249279190d11261458fab011d0a2e028808f015e02b463941a1815a05f2028c44901560edc2f585fb034210b4345925d011e1adc2b486a100a2029c0508bd9177a166c0ea942917a62f141458309179216445e182f5099e29f2028c08f01ea02ac1db85eb0bf60684216868b018a497423c802900a2))) (q (q (ReplayFast.packedGroup 6 0x10c0138047100218ec02284df059a1b2c49f80d907320e5c48589191fb60e0c464821f055a0cf206cc801008a137c49f86cb00b2010c02382cd0c761d343968025004e0364464821f055a0cf433f8fdb1232242c1d78d430492371a19ec35f127201640218047059a009c47a81a31b924a2c1b887410e890366400804509be4a6449a893f00b2010c02382cd004e0364978838311ea0dc448c8885101e22f4a2885091251049636587750e8d01160228941067a0dc4092433d8ee60e24400863b0fce23d419e837f1232350c7ed890a8fcf0d7c49c8389004e068c6e787e7070a24623f3c61710020e2410f863b072e4a743e7880b0dc21fa4440893a8f9f0b54871474586be009401488f512721844782847a8c4b0e140924389871201144a081258c2e1b2c0924389808a0e244a044df808a25021c4c38d11910cf630b86d1024b1dcc3a240d980b2010c0238389059a4bc2022c801024a0364022837d06790116022862d09be0ab4312473b804e00a498b46258c16009401484290886195c47d888889bf011432680d9100e232206cc1250c4a137c022860b01b220043f387cf0e76231a3e7c0450c1620043e7858912311f3e313812510021f9c022860b004a009c01488f30f060dc49ae458986ea1e0a06cc125061e189426f80450c1618b402c823f0b1222fc47388df06ee088486988ad11561e743f188630fe63f6c46d82d50f9e0abc158883711da068c85c85b701b20be241bc0130052187c99747cf80b2009c0148653201e16b498b88ec8b13049431284df008a182c316802700523b0415687e711e6256494f88ad1242218c30f92bd0b11049631284df008a20dc09288c31d820ab43e789089187049441b862509be016446f88d511b9049631280590052049447388c309ea4ab447441259216189426f80450c5a009401383990f9e0494155837104de232241bc0450c9a201c41b88c889bf1af436086bf09be257a41bc04510020ab448587cf808a182c316802500523d343e788b8900f01640218025004e011c313822f059a09ca3f3c0450c160cf41b889190f070e5c47746259bce011432686248e7723147a445a38dc6141c34140458fce168c3c1893f008a201ca0f88d0808b0114403941f106e0e641cb873b120120de02c88d28e7708bc485893509e64cb449840458c32011402180470e76175430788e5125601640228043008e253c40388ed12a225fc2848755116a3a7c467883712411cee39d880711fe13cca0f88fc8e77009401386c30e76235c45a87810e7a0dc497a93668e7700a439d80590dc61b841bd877711b247dc473895d12c64a8427985690c7e246c794895a91b300541f68971119b18fca5447838b461f9c46c802700521864368873b004a23341c392f125ea4d943c148d391d613cc47448cd919a241c40388d191a213cc46948ef844a527a46cc5a300b2010c02388d9059a1f9c4b280271d4e261c35f86d112920164477802504de3b241b88f491245168e3f388f7127e168c36880271fd6243c40389071201243e309837704425284400490586ee22c2480c91f09e6247247bc7e7008a010c023892b11ea00a475288a51d2247dc49748e591ee253c48048d780b24dfc791863911c9233e1cb90b48fcf1f9c49f480180b223823f3d41f09ea24c22b9c2d310c90dee30c878280c737c47c14059919e016446b837b1fce08ac7ed80631002242c49f8919128252343f38573004a009ca4483712321235e02c8fdb00c62004464890b0ae6233c4a0891111ab1b949da48cfa20e01622b9c6c50d8224e41af894089bf009c01484de89cf110c9f242b78c5a194a02cc027005223d415b80590ae624e202cc05908fb2504224c62309cd0166464856f0abe018c40080450086011c1bc8dc1115a22943ce8e9100b23a6c2d6847d12161124884895488fb1b2439686e505a611f43c944e7a53250fc31242b790020094009802704563f9c49f84e71272189c86f827306e20aac15b86090c5a00940148dc1115a1f3e4318e110cad139e01380290f9d0ade15b894080c7018c487891312821b3c01488d712f200a48fb84e70d9e235430588cf1fb624141b88f471fa208ac8ea8621127124166f3873d0d8623fc27988fc91af139c367802923ee3f6c02380450086112430788cf1b82379c1b8848d09263d1c35c846711ae15bc400874d004e00a40238fd11fce174c3bc852712ad235e88481e50e3a0e9c72048cf808e01140218449100222b445288631d223e0c46b89050c5a50eca2888cf072208ac7c249059ff624fa46bc80111ae25c47f3943b1315139e01491f7008e011402184491002139c4828f8312e23cbc4a949059fb622d447dc78112d9139e3098fdb008e0114021844910023fec93191090b5a139c45c88b50f023a9448289010c5a1afc95f8dc089cf24542738905287623ea48ac987287625ba489c90f00c63f6c02380450086112440088f712ce244c4668ea5115a22943ce8e911f06258c93191092862257a489c063121e259c4898fdb11ee1b0c023804500861124400822b1fce2594316860b0e7a1a0c45688a50dc2218c748896312d61d52489cfdb11ee0dc41ba8f471235243e2d192991299018e2d18063121e24e2488cffd1231243e0138ea691ab009c01488d50b0a163431088d880c70114021804700c6) (ReplayFast.packedGroup 6 0x2e7636883410e41260e20a898297131aec2458b7b878a01424a7c94f20f50d2e024834a96eb0b6c1a0830896d716bc85c412985d604a41b441e796d6079a5b6c63110f52dae105820d0e412da636482d529352d7e1098219061123661ce88d8929f0df44a74b5d85aa21925accffb1d892d46283850d17392d364c0934f009d2d2e18081be95d30eec1ed4ae584564fa2571c0cb29d1027e04f91d095bb14e407e91a4917b0dd445e4adba8d627ac1ca89f295b3159c36686ba956718848794aab85b60c1253ec0f5015a1dfa50cc95925fd203604f931d06691d4e1cb90c08937177c41f8e6507c2126a2efc50311761d4c28188bb0bbe1d5234dc6ef0b8a1b3439045df8dc61b9428188bb28a213cc53e8a67167e20342ef8639143213c4377856916da2aac5a98b4d0e661b2c9af862308ca2b7434d86ba9433140c45d945109e629f431c863b143129f655994411176140c53e4ab3a882140c45d8a67168129f67ac875510b629f2554c6cb0b8e3fe48c18ee70e3e042c1834a7da76e3fec5564a678c665262532c207264517260ef85c926f916762ce8ec294c70ab496f4a49884201f44be4a158b1651943ee49d188ca132480349c38ede3af24dfc1831ed1263e36784cf0ede1bb4391418784220d2a0c2c185030e013a4c6c8a11e6a3cba492c399124923ee0c992e68e8718743a187191f3920ae14188fa8b671b9c1f086350a16103422f882b0879004e00985b29317004c7d449898026499a4c3c01313a1261600994ae9307004c99e49818026464a0d8c013036125fe0098f9692fb004c9dc497b80264c1a4bcc0131e751b5e00986d692ef004c989497580264da24b9c013264925c6009934292df004c990496d80264d2a1f5c01307d525ae0098f7092cf004c954496580264aba4b1c0132561257e0098fae92bb004c7cd41bd802606f24adc01324dd25660098fa692af004c79e412b802604aa035c01300d5255600991e289cb004c2724953802645424a8c01320b5253e0099058929b004c8a9446f802611ba4a4c0131ef511c60098470928b004c80c49418026401249fc0131fb924ee0098b7a9107004c441493980263a2249ac01319d924c60098dcc925f004c79c42cb80260b2a495c0131e6524a60098ed68047004c011404f8026013a492c1cd123d248e35a93db00a1248639a938c923f3c4c79a93c0923b07b483e919c9237157c36382d311292466a2e9488922f192432281e8922b004c7c649138de2509a46dc02f11b52446397904e918b184c462490f8e56516a485c72b1e8124262948b5e920f1cbca2b414980560522480c5f71fc123fe3688eca83c319240f048fd81964762021c6ed008523ee05091ec91ef0e9496c48f58c5a5122479c6d120e523be3689168860b1b4418248ed8da243d2090c61f02411f1637087c491d708cc96948e98da22f72473c6d11d8d23962f7938e8c7b1cbc31e48e1870e4bda46fc013042e2dea46ed2090a6a4c7246dc0af137d22f63c08e9f05aa45242ec835680ff188436c83d91d4e06cc249801307b211ac1658f3900fe10ba0f0c3ab0466078445e82a891b3004c367934b2972046c85e8239059522a600988a891af438445c48d58d963c9a3a5c6cb0e95234e1c2872891a3119426487f8919340cc38b8f9c918f14dc6d648c584420ddca43873c91870c444f541a5831a0692184c6d1061122fe07e9236917b05a47414881885a19be05c8456893718e4284845f081a126c29b843c851b186446688050ad2112c7fc9183051a3b7c33743c98b923fca179c40108fe0f22123c24705e52096009922e87c702844e040098f462094046800907c50cde07b82f5066d21ae1d983f7079920de1a18e40900f1bcc39247c388ca1bc43e145938b2621ac21e480180261aac38f868d0432415a3fcc6cf091d1f9e05392328e8b0ffc2038e5e8e77498c825467f8de21b3ca58458b8c1a087c156824c88fb0dcc11082d503461b1c30888ad115622943ce87e30fe63adc74d824d28c253bc1ae8403040203dc37444498c4e08c403f8272871308d4150437f84de09d40c981c286f71ddc9df436780264aa4828435f8026013c7d382170e410c1e00980c500d63e9c39042778c8e4b748cd925280b318542e690f2808f004c7e24045814a10d4048402989561c9c00f83f4804f006c2099346804b004c368830722aa1ae47bd40158bd217e413b40138052009402280590026011c7ed81e706be0e244a288e112160b641c9802706623e2c49d92fb0e320052013c35f00b223840128fdb121611f4014802706060dc4a3a8fec86bf0d9c48c402986ce2464012802906be41bc49c435f804a009c014835f224224e21afc8c908fa0ddc0128fdb06ce1b4401380291272162c30a85c506be24fa00ac0590026005481a837f20a50d9e7fe802480871dbca2540258892250401288c900b2238447a80430b5a1cec1c4929f1271010e1bd893f100223d4224863112821b0c305802511920de41568366804b0164021804706f60b3401280270c4e1fe413944df9aa6396c1428dfe88f70ab495342f79b920bdc704438986f624fa1c1c5ad25f50dee2248045128a1db41bd435f80b2238446482ad06bd0dfe29283ec86bf0164470893b1232242c143c225050d0cf6318908484931b1c85140d98c2211ea022c72d00b2)) (q (ReplayFast.packedGroup 6 0x2ec0be85530486084460642439c8a090c6ec4553820e453c83d846b08ca054c0798553286a157473c48ef98ce0bbc23c845118d60ed41558bc1019603843d787cd034202ec09c817d11de39346ee82438486475c5e7901c98cf05f40d0813920f61ae476682110176011a5bdc6d121122dec35d43b5828e06862288c6b1b7a319c36882ef08f20684638864f076a14bc7348e79094a316a638c53b1cf506860d08dbc8eb71cd44e4875b226d31be8d08d6e98d7319c38d817c98d308447664c6782fa41ec235846518c74ce41a480f2876b080c05680f50769317e29d85391ce5114632684510186317c630c54d08ad317e22880c30c9a115c22891190da2154438f4c5d848a01da625c10b017e13e61a3804e88a305f4326845109f2115c05f813d02160d044688c4e89f31934228817d20f611ac232845700920d04079445190a205f42288c4b09f204f262dd03f07da0efe1df849298a34d4c04d44f9820613e2625c45110a205f43688421091a124c085846b185f011c19f80f2985726cc1568a0687e30fc404648ef8422490227cc047067e313a13cc73511de4924079417d98a209e432782ef08f205f46158c2f027204d468184f91ac130be368907705b61ab491f8c20985709e43278c5102fa0bbc23c8d87203e30ba4cec02f133905f661580c302fa30f261ac9b1055a2812615cc51185611e41778c351b1d30ae326817d18560e1c1c58c55223a04f432688d109a6312c16d8c4e98971b4449187790e6a1bb406a8c2c834303d40718ef7034105f60be818304f2193c628852905de11e46c3901f105105f60c1852918a20bbc23c8c4b18b605f46c7882981ea20a20becc5104f2312c62d852905de11e42a5817c98b702b40548cf482fb080c62d817d01ea03e46c4417d81c61ebc3d5879b0f7a05f46c48409224e3dd262dccf51a0a10249054c4b985614a417781371896363c6b280ad2341315e32782ab1a2239141238bc098ab1b4488c872498a311e41778279040630a2627c0cf01e5312e2a58c4988421232623c64d187531163558720987b193422b4c3b8186115a61bc4f3135d30b646886d10ef21bb439284d302be30844e49353293a43fc36d8bb6985741dc35c86d1028a1084249427984f230ac6c680ad08f203d41778c2c985303dc6144c35815a30be07a8c2da446038a610c72509a61324079427985de11e413c8c2b184204e409a8d071ac613e605480cb09f20382615c20108f203dc1778c29a1f2038a610c1010606081c0c0804e84f30bbc23c82791bd2308413f814f1a6a028c0a38d63019647b487e80e0982f2b6c5074279982e0bbc23c80f701c61ea47d2827902a237cc0a781471a7a49d46b442798622053c0a38d2704f2356260bc2ab18260bbc23c8c17173230860a88e22982f0aac60982ef08f20e445cc8de904fe305c61086f905b60cba610c9eb029e0a7a60ec7990f5a038260bc64d02020e4460b838b247e234488580f2982f060c3bc8e2c973303dc89880e294eb24bc4a64a718c421ba63668eac800b03d403086e90f5e00148d545ff94e229d22e8c5d10bfe14bc2968c2e8bff174461a853b19b117d6294855c8ba3174460b85ff0bda308409c842c8ba3307408087350e6614a42e8877901820dc43598883009e0b0c10783051731174639a85f50bda1ccc3bc867d0ba22602612c7350bea17b439987790e2e19f2610c52d1949307660b852d19d1306e02b8114982f305c66c4c198a0214245954c17982e140428487350e6e2caa60bccd90e6e4f2c39a8b009827304c60b820303ea37a260bcc131bbe07e47014c1383ee08141008de2982337ac0fa8e04981f0c7c9d5486ba22a21aa606c105009d30268438022980f3a14951903f00424652602c5f700d91e3e07b878e980734cc21a8e1297fb52ac21b84331a8d1d863b081590ec52fee36292cc96db08945b64bf987a6008a5fbc88b27ed2fd631a916a97e7016c49783c300452fc648d88b490eb2b5443a8aa297df1b442b486fd22cd2aa63778aa897db155c2a98be9820e030c4124905844224125f3ceb71d220b641ca917486273a9449b837311561fcc16a8249034603dc11088a51d6e0d5c45687e30f3a42e41028e9b0806184ca30855f08fa24441898efe97cb1034317890a97c718b45ed4bdf8da24e2a5eec61329452f6e110837722d92f668478f4c97af083c12f82ce97ab064c0df4bd38d4a1ae42454bd1840a03dc88743e5886a49343d383e481bf03dc17a80de979f041449442fd8afe0bf435d846515d12f360c882970afe3b94497825489230fb481f846909212f2608484d6978f1cac84148018d9e20043fc48958bc6193c4c6483987c2225441c8f0883d706640f54bc59baa0bd47144ab58dca1b843718ab4978702dc0274a838afe45c253dc20d009d29de0ca81c494e718c4317862b142d29c653985030a0e29c2539ca770a1a29ca53aca8314f613fc53a4bc19abe35c43278d7295db37c4a1e4a8f99fa48a468f49f79a9a0cd468849ef93de2bb455e8393147527be4f789f707322a3a4f7c397072a27ba5dfc28300e12d5637785c5282515765aa855c973f007c01082ec9213013426b455d8aba24245cf4a67916e299a5dec6c306ea500a5dcc6d120ee0c0c35682df29061c825dbd10b1dca2dd25d5c415082e008a5d0c51d0aad) (q (ReplayFast.packedGroup 6 0x56c2a946dd82b604f22a9c6dd0aa601e409e809505de193433482c9059e02743e647df8de62e723e6c27b027a057c3e68db1151e36ea3e6c2ef08f203d407187a91f4a20a429d89f68dbb154c03c864d08ee02546c2809505de11e407a80e30f5e1e6c69992351a0119a623c815f1b0a3874297817c8aa7154c03c8145071604f422881630da2248c326871b0ef2234426987030e6a03540e043e3954613cc54c41c1989e0b6c616417d87c6361203cc07908a20414218407988a20704085864d012a058c2a9807928460bbc23c817d0cb302fc02741c18c9a02540b184510aa601e4a118479038204dc054800582c6025436884790842124c35c8f6b06123b946c28e1f1c1a357c6998c130806028400240798da2248c32c838b0ef2234403c465b8a7614bc70a40798e6a134c36892490eb609e402780f308d201e48858b750322008a32cc71b038117562c88a168aa7133c22844919b02435c69741c1860641dc16f8f6b038111460b186d120f64464235846518c61c92218c0b3009d1096107821506110fae634907687c703d40718ef7049705d405380a119dd058e0b18387010e05140c2c1470285058e468816306820d2438e907b08d603ca0b1c8d102c6134c1258425030a04d409c816309a61c5c04a82ef0c9a2d7ca2184791c0a34046af80f700aa038c3d7879b296a013a0c2c16309a623440c28b5f04970b8416d80f2830b092c0b18717012a1b4417784790c9a061424986b906123b941f182c91c0a37940fb8c2887c7058c12586d1030a124c35c83091dca19342e9870711a2191c62d85aa830b234432680950da2248c0b184cf09a6121c1f182e105be0f4c0c243e38e2e44fc1848c7d04c211dc228424b8b9e058c26986d107b2124c35c846908d60c240da818580460fac0274163884a0e2c46886d10c9a41ec24691190e461ae45af83090afe3b942e98163030a092a0b1d07b0d720c24246857f16be19342e98ee50da244643918425071623440b1824b8ef219142a94163a0f61ae4184848d0afe2d7c32685d31dca446446885d50592092c02789670106031c2aa81630279092e07280490c9a1b4446886dd091a446483d86b9061215fc7728b5f0ba6520c00c85d50592263c294819f078a10941c583710b5a025423c83af092223d404d84310cb204f4037824b0cb619a49748d7d07c634b2334d2e91ab9092e30588450ca6092c4d9465986e2043409b91170886068444488871d3e1e043ef86590cb621d45208be713e1196e57789a713f6285454846598c1621144d988c50b1627e22eac6470aa740fc2d544258da20c0c83b86b905be124c2bf94828343196c2ea865882fb36140be818b8a76385a0becd331b0a028441440a99b0a385c29d8d331b0a0f8c6af4095855602a40d0871d012a0e1c83d846908d6021c3138952812b02540d080a90e3a453c0be8f5b0c9a109480d8801031630d427994b6884b0684054871d069202542468669043205f4155864d091a41ec23586b907b2174c32388012402030c89182a31dca078c47f892f00da0b2a04ac09505ff0e1c3f5409582fa3d6c0d080a90e3a12341e28349043216b432680952036182c02782ff06e22114a0b8c2a85ff020c0a24095834202a438e8553091a0d2435a86b90d620864155864d0f9a0c042128095282e174a04ac6b925e60bfc02782cb083e025406344258d621ae435a871d091a1f3418083d9084a0bfc81647cd828a3b342bf902d21ba191c47d4553834202a438e907a87d701e43e642ff8d724bcc2a9424387d60f0a0d0c0a904861ae45af898105fe134c12186b920ee0e1c0548309090e11ac0be8f5b0b5a2ee40d081b514e92ee612186b906120bfc05482ab0c9a2ee409e8c0500f202cc5e74c0589a62d7c0274bb985fe133c12186b920ee02a418484870556193409b81191772025c5e7c2cb032606d40c882a30c8e275a5dcc64d08ae10a22a9c6b50d62191c165805f00d204f2121c17d1eb602a42d686d10c9a154c1b8838709260f14121901b0c1621148728c2a96f70b7c1708949125e448c036445188a223be2f68fba84870bfc0548553048604d40848139055606044778b7b05c22522422cdc10d7e21125bdd21b061123be11b8181013229ec60282a28f9b046409e44518e0e2d7c8818ad90ba5090e05482ff02fa1b4417784791246090c09e8119022e11444a4913e84871b4424989230aa60e1c054817d1eb60bbc23c8451048e090a228c4511919154e0548303042626040a28087015205f418186d1247a2ee2228c20118510bfe0be86d10d1a123a0bec0a90e3202a438b817d070e0e2c05485ad0f9a0bfc22881a10afe1232228c17d0f9a0bfc2a9873501521c045bd83870c921194109864d091a15fc77284508f9b0c2435c907a8aa705f41c3838b015216b4326877910a241ec24686b906122d7c2bf8ee50ba606843238451a07e10c20d0c64d03410ed60518d1a848f0b8435c807d1291090e5af83090b5a19342bf81c10ba623ec32381a1a03623a4615417d815241dc35c871720f502a615582ef08f205f422883b518d62f040d082430c9e344406580a901c21ebc3cd8c5723a20c04a59424385de345405480cb01c21ebc3cd91d1048e09146ee83011c990686177847911de193c6358451076a0aac5e080cb01c21ebc3e681a10272) (ReplayFast.packedGroup 6 0x2b9e5bb879905ef0bdc70f415982b231aa3ccc64d0f3129de6c28d5f0a7646823accfcf16650f7e1ef8be08c9f2b9c09f42b38c4e09d20acc64d18ee001463e8c9508ae1bb493484d30d9e3c3c39a813f028623143b0815702b2021c64485e90bee43344fd8f63078a440453b864d08ae0aca17bcde50b22384a159c54f0c9a0acc3ac82f720363f443274c95810606040a04c7d89a61b3c3768c9508ae3c3c4628c7d02b20e94573cae7027931f639a87630bd217dc21393bb22020f4c63e4c958106060409e4c8d8c4e08b413944918bd24f821dac4910769322e4d8837914a90c9619282ed03360a8a159cd4d1ae239147298e17069e0aca3a3c6cb0e8d322605e835e990f086c0274c85a8de387a17dc6bb0e420bec8044c83816e0d7a640d1bf027931f689b897b01e531ee6de8d84983b231460e4c7989ee13c45944c778ede12dc6354c73a4ba538a638c4290036104c835464f8c9a193a635c10509ad01b6209806c98d33a9c7b1919b12010f0e4978bf9078530268cb81291811319e3a28b9d22f9318e1dd928e98bb041462749178322245a62bcbc90279315654a8a9909ea2a8a628c2671e29312e2f485f90be62f7c1394c2f842e2f0a616c20f21ee3be47204c2b8bd617f413a4c298bde4202610c5e927390f5e16583d6983b44042144c058e6a4bec2d28edf1dd12f9e313842c97cb08945f24bcf844246e25dcc217259512de38d84b696f708841bb8be487af1b641eb8022962f2c5c2d2464f8c9e406c4228c2a969b3f441b989b8962f129487f498f925e41423e6c6cf18b509ae3e6921515b1096e135825a916717bc993475ba22e1da23acca4d088a29522a7c60b0c122cea25bc717096e054c0a881470302153c39a86cf0e0650bc2f99249184219342f985f70bd21d640a1807d13f6263c88047598c9a04e49d646f9966e2c5c57c85b3164512de38d84b68787008c16583c2896f00143ad84a71166041438b815f0eb22d343af84b70df21dac7b58005038a3a643678b7a973b100c1fe8e5c91671c5c002875b02be1d645a6876b0d9e129c08288b301e611ac24948b38d9e23640af8105000a22cc5ce804f027a04fc040838e973b001410d81d916f7124c09e813f059601ec1c748b382be0414459804f017a04f2459c2091166405a5a6c735078a1224028813d027e44dc38b876b18422364573c087071d1be600e819501e61be41974a91a0062bfa547cd311c3507be194819903dd29d6a5d8ef700c1290671582f51bad28ae07880b2942f36b468d843b1b492856305917f13ed269e6c382f51ae91d6e4d3875b0c9a133ca1785e90bee27ee217911d084d27e650d8a2b147e16cc518475b934e132436781050eb61ad424949a78e06132436781050e6a0f1424380510d7644dc3ad80f3134e04f408c898e93ef1b0ca4449f195a22b9c56f85b315d5269e02d816f00ba263e1e9897a92a700bc016802b1a49248e8e7820f04be411435d479b84be0b2218cd23921ee1e6a0f5c20b063207aa481ce6707ee398a47fc1f103da304a47dc52f1a95236e29d852f1ced0c960cc832505d92316350892291671a9448148758be251c21f8c05707e102ce2b58fee80b702cc02d8c50896f466c25b8ef88e8b02bc0ba87bf0f821a7c46d8744892302b424843b5876a1242428c2f517310ed605883b48383100c2b881c118b920de3d587bd2975204e07d9224900300b47bb47cd94ee07143cdc56d0d751e66a5b901b09e630d2334c93722f90fae0fe83ea8aa729642d78a5688a3048c01143eb85ea30a21e8c0af248d0c0e31588b285ff1f240d442798412013a123c69f0f7e491a0e0c1c10f3107fe0af8d5e8383204c1e841ad83fe07e46e1407980a64822002c005070e06b483d86b907d601e483b8107038106b60d68079021200140e0c387169906b60028387036e0d1c181407985fe0016002814f00f1058e0b18e7b07fa39a20b1c40707f239ba03cc00500f2058c0d6907b08d611940bf933901e506b60c081ac80f300140c1864d222201e204acd3321ce340203cc079000a02540c240bb8f3648d204ac095017505f636883470e4902ee0b1834718a902560028183012902a691a8d32812b001409a807902c602541778479017602a45e08d331a02032c60e92348153013402586d1015102ee00281350c9a09e403c84250d722dea03cc00500f202ec09c81ad20f61ae40be9076835b0424027417d820e013a03cc0050272154a002c005027a056c002813d00f2114404a82ef08f219340d68247038214a42a5817c8383193403c8005027a05140d68247019e0e2c026845102c6025417786690e3623440e04247819e013421282db2222214407941ad800a114403c81ad099e051409e809505de193413c8668835b001409e80cf00f2058c10a84250d5a0b6c3e640a9884a1ab41af400580f2013402586d1000a016c12380a90842124c2358465059630bc070c1ad061102a603c8247084a154c09b845102c6025417784790c9a02a45e080cb01c21eb46c28e1701ea14ec89440a9884a20dc2a940058c9a114403c8553026e2004054887518960012054c09508f219340548837899e09e61c5804d0da2248c3bc8c2511a2492413c80f30eb61ae45ba8207106d21d62a5911c900301e412384248f9b1b446104553848e0faa03cc079027a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac26f873907420d8489f816284d70e9c46141efa05e02ce26486f1012a02cc135805b064902ce193826b0166025409c80330c9a05cc07384ad184a1de4386871726a60e9425585a5094612b46398921010e07bc1c7808317be321a192c64d01661de2135c0b30c9a14943bc40b389921dac1c584ab064e02541358c730e2e1bc439f8733016621d497191bf094603b40b386bb17e6066415040b38de21ccc1c6838501e2128c07680b3196509ae1938095027200cc38b86f1094e1cfc399817301e2128c076838b071a0e14059826b251e31cc97183250d750c9e326911d01290c961b08325064d055e2f68832812b132404a40b58dee4d6a04ac095029e16d204ac6f10eb6055c05a803321360dc409e91170ec210a44c0889923520f6c00f8021131e4b3c04a879917aa12cc461c3a109bd226636685cf0e411d6e05a8ca502af00cc0ab474582aa04f20abc64d187604f205ac5b50c9a30ec3a2815702aa02d437b875a816b16d43a280b502aa193461d870d0ef21d044c09123222e0d946388f450542026a3a2c5b50c9a30ec61287170e1a00cc3a2815301e212b425180ed128a1aec3ad877918c61d0446a921505da26040cc821a8e8b05442da4711a0a206e464e45b5806604f21b2c66f1102070664e842882e7129c0b7403382b613240e0803302ba4dc2019c11d038200cc0af8147095604dc0c78c67031e312c077c52f15ed025670b8c03012900ce0e0864d08ae447404e80c3006608fc0af815d09560cd45df80f502e603bc3de8c5300ee33c41418d0c866b387488f809481df05cc07787bb04023e9468483351a6d00ce0e0902f00661c44378837101e222641b284df8a3231544e385b518f218b46a18ac680671bc40e087210d9a1b44326902f08ae030c888911d02360e3c313898902ba03c4019829f04563be41394033847e00cc1398ae51826230c5df80f501de27bc69f4033813a3be48fc8c1311862efc07a803301de3ddc3a284de918737947058d331c0a0a1446149898c4e1b343688e93092227b42178ef9198107060ad8135023a0574256870d099a1c5c0e0864d026e031c0af80f109462554027811b026e445c477942f0d7626246318b9e838313240e04989822e04644aa80230d7606640ca821a86cb1ce41b289890d75070690681c093df27bc56d85b493db189c459842e920714643b4cc19197d092e12585090a062842125ca330a0228720e0c64d08ae255404e911d2222092c0ae81c08b6b2c442788b2a8383046c08b87030e2e1c3425580f10946332c2da87690c9a0dc46318c7711ea23fc3998a2b04d630d465094b7251e140c27881c08b6b34646c18d7f087631f2125c64d08ae255408d81170e061c5c386809d223a4444086815d095603c42518ccb049616d43b4c7350ed61da449089030f3116d6326837118ee16d44fa48ff938e0ab465e89ec8b6b14bc61a424b8e2e125c07a8cc50a5e092c3dd87bd0f7e215c6298cc713de1d343b58b170a2a07b45bb88ff151e254c2da869e99970a7c82390251e063c042488021251d331e67f92351a5933167078e011c3600bc10283fd1eed330e3dd94ba9983169c1de4cbfa79a2c0265eccbd09e213dc5184cbd945a13d451c49f58c9a30d4a5b8ca109e22b1c75889fe93db27b45148d4313e92efe68f8cfd177e367a65cc201102531de831877898df1b3c3904c679a3e439c67e435f9b620d7c6b84c6387161de2630ce7922263872625cd5121ce344a5ffd1570ae92ff636c914497ab0e9c2594a41a336411419749fb85760ae4027432782de0c9c1d749c981ee47f20e0cd8319f6368c6dc81c11aed1be65d5922c8cb714ec28c41b983722aca28ccb3513622b349e18a9a86c73cac32b43178c1218344d9415981863182068c105062e31dc0ac87350c9a1bb484a8f7d139205742f485f3003e034c068913728562b6436886cf07b64b8c1b18c4b0086193a0c7cbfd295a52aa0b1cc7b02c6146432d818e8d7b06cc2c645198ab21e621b1c54d22390d7e0568a7486b306ac64642fb8da21c741a3830118c60bea18bc6ed02b231dc84a8f7d0be60c5c3688735020a44dc4e44317862e193463b81591efa12441ac8f7f2192135c94c82c905560f142fb905314e61bb425d9051088603141af86bd0d9a14642a786f906c62ffc32a43638b5e2c2c59284f516810d660ac8c771efa0d6418b8a4102890d6663b81591efa12440ac8c771efa17e42f489fb2856425425d9053062e193452083c5088604f41b1838f04e6067c0868c4b06e20e443768735286a4c0c5ea83db077602cc35e835893f7056463b91171ef90d662a786f90af2217c75b89fb06b241fc16a8a4297ab15fc8084a419792153488b49fb95a22b1456485b315951d1620183fd1cc106b64fd81ad01ea1d124fdca4118dd0d7e26a835e862f056463b8f7d0c9a133c18b8c6702890c5e3268c7702b2414c37690951efa133c39a8bd50d9e17dc2f489fb275a0f6418b89d70e41319e88b80c327592f562f99101092116065ea85810c09312e75c8456969b3f445a68a5c920717e42f48273189648520acc15f0a3e05623a2c74522fa319c481418f9a66385c0c78e12996b03d48be4cb384d64a3a658d25d25cd32962148623206610b464ec40f07b532665878c9589e62c1263eccf321ce34625f0c10b09ad) (ReplayFast.packedGroup 6 0x73e48981ce922f1cc45ae49138c461d2a481cd9d0a72395247fc9ab06ee2b1a0d9c1b300b123ee119938289f30d2427c48f786920d1c46d48dd8d461aac38f4583930a1c7a296c52d0b05236e229804e918f14242838af2918708b401141cf839e226608e813e909b39d46db85371b61211636790748b0721144638db28627160c189452d8a5614bc2968daa908b14e429d8e709067432481343f181420fc2408c6bf0d051786206884d278d073ea0d81ce895b294c1bc89ae862736ec29c8e7c839f0c4c25683131022073a2eec55f0c1233922c1c52b0a5e36da0e7c51916522d2458e8b510dc6117c2c181cf14ba2d242ee877922be2cec2af82d50f9e1b1c50682a90bc22d645a0458396522c7422f8b490dc62d4428c8ba51066160c22f86e322be2cec42281cf827e04348618ec5039e2a8a422cb4d14ba4d8c16a8a0d10ca22dc3a948339eda001445b88b5169a297479f8627010e0b540a08865021a2cec27083d91e09204618984ad09e62cac27985191626141c37188110bba1de48af8b230c1e1afc3c186832806280c3198a991ff62c92408c3770fd626ba2eece490a72365a189c81106262c5459a8acd1642430c09f8a9b006604342ee907e862720445908b3314aa13d45838acd16662c5459a86e316421f3c50288330ef24d8c8af89b106262cb2419cfd50a4e392a408cacd16660ddc3f589b08f372ccc566837514a9196e330865a85bf11241e140e185be03823b2c66125c51d8621686610c091d6602883c5010e3f2a3a0c8b90f3a1c469ed8e9a8dbb106c32dc66b0c0916467368e7f0b2237f20b9c619277605ca2c1cb2709e62d1228ccc79193112b656a84f3159511f6028840307ee33421e3c80f24c10e3627b8b1085831dac6e242bf857e0b0402742c585860b14027438b872a2a821b2c5cd20210aa639686e120623e0a04bc643012e42a20e0c6190b9a2614229808303810a6e88b867c84cf099ca2084c927220a6614c8b0f160a13cc583429998f22ccc27a8b2084cf4e44264801b161a006c598801b09e22c9a131c4f3164d07ce5698397141506e67508752835b22b423e90e0834b13c45d1406589e62de200dc01b0bf617ac3ac92e100a100ce8f38b3480371324326803300360e340d287170e8206b496a8f2100ca04e41b24065894e006c01981ad034a1d04399864d071a0b248ff93910e2e51b413183bd25aa3c843b5871b07160e143ac80f10c9a0b2414e92d500ca0dc41b28137196207cc32d8903037107ce0f98d551b5a269c40884db14f107ce28c890311b62f142a941ad8c9a00cc00d81a50e2e1d043ac81ad018204e45eb8f210383070421641ad894e1d64019837100360e141c5838d0e661bc40d287410e2e1c6c3b581ad026e1b2c2168429081e4a3c2518582835b1934164827b0e6605bc09e80f105260a6c14784ab04c2508c65881f1035a146429d852d0373362c6ab8da71392368a0d6c95303e603d40dc81ad0142350468b91fd1a8907ce50b89a7149906e607a88db11f607cc050869f0f121e8440b91ed01163b646b641a5a05e006a0c7cdf51c4a37440d28d6a803713243ac80330c9a063c032801b05324d440a7864d0ef200cc36e813710c2021c5dc84ad0e421a9436883c6803702dc164809b059a099c0dc801b08260f6c213418f8eb200cc3268761031e03040848139275a10a4891827902a20aa44c088df0e220b223b0c0330c9a1de438b93510f360b248288265156607020c7c7590956129c3ad818f15ed1d6e3ad8db10a5e39e23adc52d0a7636ea2c1c9230b063c2a37bc6f70ec91d66326910d00651d0e147829b0c091cfe1258a128c6b34fc13f82831a510f961fc83e48c2f2b6c4c88c168bdb015c2c945358a6a05d22e0cee5070e3be22dac0a102e9164e05788dc89bf18b448c402780fa009a099c0f5026506c61c381b0899b1cbc9a644b38c1e21121f5c6cb0e850ed630b8aa886bf183453143378c164fda19ac1fd066d07ce2038b9c834f07cc0d3432784222d2a0dcc5cf03710bee103891684d7148c47b41ef874e25aa0b9c6b91291058e31a85928267029c98f40958e6e25da02dc60312b900ce019814f00b500ce04a805b00661c749c8813318f61b7409b8bc1094e4884630413380b6031e326866e812b1c6c019405b899200cc02d813902161c6c384871d0e2a311c9c88181125204cc2149123222e013c38882a30b4e084457383b9251d016e063805b0066042c38d871d0b8204dc0438173012a020c0278347071e1ce41b08912818f04f402d80c70066042c38d87090e3a170408d8095085223bc02789410e220bec1c74133812a00ca02dc64d223a00cc04a87150e3a1c2438d813d023a046c099816326e212ac078864d22220cd41b88ccb00b60e1c804416382ba04f2059ccbd1442289c2798a1e812b1c6c8174033899200ca02dc9c711fe0ab43168cbd145100ce04a81390de207bc05980950066426c0b185251efe4dc41d2805b0c9a44741da80870f32193c1778a771c2d058e0f780b3012a00cc1938163099a10c484d826b18f6363c1098d790eb231e41f5426ba1361d64135818a864b2cd457b850f164109ae29d8c7906bd058e019909b016607bc0b9809506e2021c0b18d8504d61e620b1c32703de00cc84d8c73016605cc04a808706e203d425380f10946)) (q (ReplayFast.packedGroup 6 0x24ac46280ed1211094e182801384e2004a111c00f00a20f142fd85eb027210ba01bc051188615c4654400f801e01441e28fcb04a604fa009cb7d1959003e009800f04ce01441e286a90bf617ac35088c518e63f2c8c7868b04ca00dc39086770a962424167403797c2113c4304013801e004c13388c518d5004e0078051078a004c2a594e28027003c26a84cf0a5215a42b5826707ea01441e286a90ace1a8401c82230e420c0423e87a5002646f424284a9006e32d2111c5f3001e00e4267871d2802319c35b83090a5215ac02883c50be617f42b694c12926008c19980c905460a9c11183df090a2772153c03701ea49dc02842678996099a007c00f054e0e6c19c80388a874a2c5be4477959a26c41bb8b32864f085433b847680e71d64039430180a20f1435486b50d5e159c350821106020c62153c2a7064e0a9c1298144864f17ac02883c50bf604dc21742a7827e0a9c49087190a8601441e285670ada1dd483083270b7e2fb476e8b088b7f150c02883c50ace00dc29c87ed182a338462684850196210c2b885be8eeb0a9c7c085430a3116fe4b0940689533b744578b80854f00e4631800f054e04fc09e8775288e1dcc350906300a20f1435485f30bfa12a42df8885292604b419982a28eeb02fc7c080370a8615a45bb8103025a20943fe94e500a21e946008c6508fe3bf22dfcb8f00a10a9e5c9805080e701441e285eb0ada084484b400f92aa00e429486a90bf61ad42fe86b70d4201cc391839b0b7e1dd43b7854503e22d7c106800f09de04f4327836f243a539415391c118022ebc5df8037186501ce09e94e518621ddc35486a1007204fc2548c47002e04b403983338be617f4199927080e730c438c80510eee14a409f8c47025a1ff406486a908fa1e9435084a918c6211c8978072988f01441e2856d0ad6524c0114c31807202fc35486a10e3e08640234c01988e01425c9cc31172630025d7cc63108d2e3e5d78c74908f01448be8f751862211c5c74c678ace15b48d9838729052e3e23f8b8e98c703d48ee4beda35e01422a8c2130ba50ce619c91110b7d096e2a8871f17da1c8a02fc25b00bd31864d78c5589e226aa628ce530a7a395a608c2cb091d285e50b8c109897198c6284c4787ee10046664c2987b6079a60fc20103f6372a00dc01b01a109d613793b104e930262288c08982f305c6144ba78ae22e9a51dc39913fd0f7e1ef8c1e851318ec1444a2d8c6a382c6f282851a651cfe2f88fe28b63167c2d8424b8e7e092c516850f1475305e13f8c5493a737b470382811a7109b66c98c47182d097612e826d0c0912a6132886113a6508a250c4a90941111e20284471f72312a62fc5c50dd11da61ea9092864b1da41924c558506348a625c4050985311e29985311b2131168fb859b0f8530e61d28cde98533784695434b80960d2a1bfc62706fd29b64928a6c84a3068c30882509467149c5194c25875e396231bc6e70c6d2fde78b85d717ed306622c83e10dce20ec24f43b58ee60ed2481c1311205305e721853d1b29304ea048a5a97ff1b3c8264bf987e637da1e3c397078e4fca5f9c93926592f7e7c18f2f15f52e965d28b4897af1cb431d821f1d292f56a5b8b26978f18245ff491988be24625e2c2ad13fd2f065e0850f0a1a2d4a5e0cb5b0a222e2a5dfcbbf0a1e14345794bbfa7922bd25dcc6eb0ae52ed60f1896a97571b3c84f4ba5941a0e645514ba38c263a32216c44f0c3210b25cec64725052e561568a00849f1834156821f049d265e1108225132d2e261ca8a92970f0e9c9884b59a5462cfa154c5610551180e2fb8603074e2d6496b92b717552d665ac8baa928b08cc4a24b85a19201aa561cac3172a2ed20eec1dd0b964b6a5bcc10322712dce1ca8a9896bb1b3438f4b59836a4ada538c5c514e2412a5a8c64703c616aa5a7c6c10d86293a5a6c3ed209520f6373883d22152b9e30f8ae6969706cc2c283d500452c5e234907495cf0f6436c919492db029474b90d8834b25b40d24ae589fa0e447b3416387c2058a56dc5ad13192ace0b693c493df1aa44f74ab18d8651fa554c6c3178d2a3e1e284b294e340fc5384a798dde1b348b74a778dd60b647df4885986a2cc20dcc397037222124a6c3d91299298e2858b629467157472541e7882247ca0ccc19903cd28ae880842e94532b3459a8397140917be2f785f70cf128863568720943f1a8c62243bf87ea3a2c1df4a1d98de242250bc1f7040237924face8105920e3c8639026834b1b3c85e82e313e9019603284f7034927d64a8836e89cb139427649ef8d421adc35a8b88837f08440df40498092115a4e9c2170e4901960328b8691ff23fc587467d8bde17dc33e406d846e01b24e4d03f1dbe47ca14dc6190535271e2f885f90cf9231e4638b1f0a0a2c020d5c1ab0339269e165907500451af67d690d88c43188435e49918c1e1afca48498f890238e24c4c62718523d742178231045a2fe2481d3ef245914ae29589028e1714dc29c8cf68e031c2c38086ba92ef2ad43a7496b8dde24024a9c9530a6e14e46cc495d9a1e14ec67c494998be36bc29b8db48a5714ac2978d9a847b2d3c4a48a2680bf181402f823c92a7394429d8d9a92932dcc5588925170925160f182a292473f34599492199c614e461c49198c5a274c27049138abe1cc416a92e51d35) (ReplayFast.packedGroup 6 0x32c26d87a90f6a053c60d8d3284fb03d42f640a99c3214e407e848102b634cc05091770152001c70b815f0b263872054ce19023602a424081371c1214e40b8882905de057c2ab84230e921e6a054ce190a7203f468080a702ea1ef4629815b015108be05780a11c2e262c6994189814205060b48d32824705a470e405b80b60e042ad405b80b60bac08f902a80b70e0402d8f5f0c4e1ce40918e990bfa0b32091c087070208bc86f814100b63c6c43f8f5f041e189c091827d00464d8c1ea910d085505061c0805b1e3608bc43f8f5f041e021c1b38189092205041ea865e84fb047c091827d004619943b442cd8702016c043822f21be3c6c43f8f5f041e189ca0c82eb04fa1994828427d80b60b34060918f02760f5422841e3a53229740f18a4f260613d452942418fca270a0f1d43314a609042328a510916297c28681e314b23e0c45c801f14b609f47c48a5914ae513c526427d9ed616b44c68a4c83c74a6452e81e313b209f4307860b1826295a0f1c6472866294c120846514a2122c52f850d0dc611ac23486b90d624a6452e8a4d25461034a268a43116a3cfc74f9189021a4b04523948f133612bc4b581e3125d09f6120846514a2122c52f846b0d561a8ca198a53253229740c1827b0c763fdc45c88b50f3a1e0413e84d514ae1afc6e08371277a0b2c22790211fa2156e08d9134889f296c120846514a2122c52f943314a6293420682a3021a113a26acf6307b231a4310892e889f4a6452e872b14ae1adc6e08371257509f631d8ff71172218c416850d0886113c52d8a4d0ca2103413e85ad0bba3dac52b42418482297c245c76f0a3e50cc529818320a63af49e8855914b212ec52884430b662932120c4cf0d9e122c1e2943314a64a6452e872b003e296c305862d09aa22e445a879d0f02293420683d914ae1afc6e093930af20dc410e819f048221fc4cd44d5a74629440788a430dca5134526442da3364c12213c1831741007e3bb801f137e133c26a81c086f71bb43b8401f83060dec3bb844f0bde10b405e855b09aa09e42ac893f12b2007c37990010d4a405a00fc37b089e1ddc2ad85ef085a186421384cf017a24fc10790f307b6007c99848c389ea26aa460c2672889229e32487628983120426045978506165a3f2c4cb01a104ce21b81328e7b1cac5d1424d8c261cf43f2824c90f71dac81745db8de215aa098c13117e5149628e887b258a148429284fd069a176c4538af716622cb44608779166613d458384c90d9e001433f903b0f3616b454748c18abe1034365906313624f7c45c88c11eb1224e6a18892914f147475945db9642176ca0788a6918303c48f248a79662001449145db9662229c52a88c1258a0d343cd85db23ca28a459992630d86182ca408b2e8bb70b5413286cd28a2176c45b88b5117a28e446189d116fd230e22e86c912220aa43728bad24c62aea457c3d92075229e52a92c5136208841b9916d112703c454d487b8a3a149459a45c38b8633548cd80d690c311b44c18f308be34fe42f888d4908f047495a439987321b949c248458ede147c84a4843a15e209607284d68ffb1bc436787ed88ca0e6a3d2c29f0c2d1e1e7ca816b20a51cf6309873c8eeb1b8c7fb850d08be3a723b0c62f10f51d6620682a28e9708c44614419883e10641e3474395960ddc4d747018d821afc5c146b78d6e266a36eca3b15291aee5b98aca8d6f29344ec945f14ad1ad61cb8a028cbf047c22841638dce058a007c00f0cbd1abe0078c4a8943003c250425d801e0972354c00f16f11a860078a2a8d17003c47d4677801e4e0a32dc00f0e011906007865a8c0b003c8c6405f801e017a2fec00f0e8517ee00786dc8be7003c3b04581801e16022f5c00f227116fe0078bcc85fb003c17e4571801e3d9212ac00f04a90c6e007831a876f003c1db456d801e529a2b5c00f0f0d15a6007937680d3003c0344567801e3b4a2a5c00f1da1151e00792a481ab003c06a44e5801e4922262c00f226d12be00790a68953003c8a0449b801e440223fc00f220911f6007889287eb003c77d43df801e12ba1e3c00f0c090e6e00786ba867316b4320433387660f9a193c64327d90c66501839915310c2e4508a2e860b465c60443018d861afc52b42cf801e0b748c688f2854f2e544d642a38a1a2462132c63b078d096e27288a684a71b1c48942238cea2e120eec4691089025e15e8096838b191c4a2412d8c8e0772076c0fd1e21037e0568cb8811f184c482407383fa037a028c47f15b900e60fe8ae2806f1b9c24d4013818a2562007c00f0072030c039854d011e0c2c039808f0e2e088c0098039001e15342f5874b0d6e3b8c462898700a217f42b385eb01da09c461f8b7d006e29aa047c223130e004c0078073021200e4061804f0bd61d2c35485fd0d6e1a8418387210426094a009c00f00e6042401c80c3009e088c2f5874b0bfa1c6c27c8883002501ce00780390186071412d8073098a0e6a039c25b007201cc3ac832680e700e400781070186209411185eb0e9601cc4c386af13de01441e285f30bfa1adc2b385eb04e23f2c0a788e7011e2df40968151006e324460b82a31445096e01c800f0d521a8438f8be90e45071601c800f0d521a842a3825a802708444c3801281db01441e286a90d6a1abc2b3856d0d42071418c8c2b00f6))) (q (q (ReplayFast.packedGroup 6 0x1cbc206876088e312d494c8470896b2c442788b3489171de417944719692114627a8b1086cb0894485432b86ca352429d8d1c824b0e1494b81250c4a2c32092c319024a234c58442c18c9a0b240058235978a26aa092c125162226ac326876b05820b2419589fe824b2c140928503046a22e47ab943d152a03c45814235824a2c1422889ab0b5e2c2c377862d0c12157c39988630c4608d44ff821f0c7a2bc211ac235056a0e843239161125e0f1a22bc6cb070a4a2a228c5030c1251e4445888710aa3a447b69451287a1b7c1c884510dae2c0a228c9ab2172293a092c125160d113e22286e10a12273a0ecc45f0a1a0aa20d5c1d90355113622d85610dce20e2215c97b0935108e1b88b68883708b4976433f867e06dc5554403907618da1ffc11d10c10e0e0cf8ef907064aca1f8c6d105ba11c47b743cb919a1bbc2e386d10da61c8425289091d720d24027424d86ee088412643c98b9e06ec87943b38e7e2fa4a5f41b18362016a1d8c10512290d9e1b981b886af0b641ab43658a7214dc68d43638e1625721adc62d06c504961c2812486570ab400543198d96418a17bc62f27cd0bce1648ca100150b3608d8eaa853f067c12642478da2256c1cd422f8592002a0ffc005158d0636364933a824304840c6418b8b5e2f1a090cb7d0a520dc408e84110c4e021c8348121031624d20c6c79b06e2060c44c418b8cca30820c4c57d073505de52e81e309e61e6a0a4c61506c90486834808722224434090837e828313741ad41238c5611149858f4e822b31446cf411389920342036c07d00d903fe80d800a81b71934a2140bb890a21ac06e40a9805a408a028cf9507e500a66298830803b1264076400b80a234cc0b48e1d003a361400580a9005238642998176805300746c28029020a08ba054c00b003a52ec6c2400b80a234cc0ad8d5f0f7a1eac07f80511a66056c6af801d1b0a1eac030847900160414077801d00a234cc0ad8029020a10c409d4051803a361405d8d5f0152057c70e80510f7a314c0898e090f561eec7d280f5020a046c00581450a5e045400380db05de1d1c3cd41158052482432c8e168227028409b92451a0102a605d8d5f003a02a205dc01d1b0a028441b801d1b0a03d405d83f081df099c26b40bb803a361405094bb003a36140308479021a032c02b80890f761ed408a84d901760e440b780ef1806385c90680ffa1aa3862077c00b096a149c3c383f28177015c06587bb0f6a0454705816b0175014600e8d85014252ea014c01d0052357c02880a98152361205dc4db1c39024e2798a52805300a4028c093001612ac3e68908805300a40f8800b1c3203fc00e8d8501de340402880bb0a721efc1798e0d0842385c202866881df00746c287970fcd02ee00e8d8500a222fa049ce13001600746c280931abe056c0af8d331c3a10ec0774093803a361401480fb03e20144049852f0a72062c70e8e19241a11e453a4093803a36148db81751a021eec3e08fa5106a483c70684211c2e493490981231a650146086801d1b0a002c05780a70312385c6808e1d083614bc26d84eb164100a6702801d1b0a014470b80af043200a4049804b009a24a46f2802d03e203d412340519c0a08640148093003a3614108804b009a24a40f8800b08423834642911d084619341e480bb07de0fcc1d8849700a212ac70c40bb9c3e384c17b83b30b764a241e540939c3e101c2018e1708423832014ce05003a04f40ae801d1b0a340405382111b92012c02689291bca063401682191c3e07c470580291a6605a470e80351c3202ec07a80928177100c1fe8e0d0646384a049c0a71002379201ac0fd081214cc8be4029814e37940168e1f00a60a1490387a10faa44f40e8830f0b1e0bdc0148e1901fa4f6200ec1510016053c69981011c1600740a381531abe38740658057030202ec704834f02261edc3dc87ad0f4623f47028035086e385c5f4845712521d9ca5f829f06d6185a01ac05721b2024c01a828526363794177922a8177357c02b80cb0272340426d811501761ee200ec00b02a603c470e9219118e2c549d28b34802f0c64595400b8016060c07a8d84801714a40ff8e19020a060c6c2800b1abe057c70e815b1a6602842da87bb0f7a3e943d5815d023a382c00b8c4f286a0074046cbbf1656142c58f401d8122489c04682851a02001c6f28137064238248ec8e04802f002c6af815d1c16060c6c2811b03fe38640af8e1d0a52056c69985b50f76215c7d280a1092e12ac0788e1308760244a358514801714a40c18d8503fe3864005801d002e34ca00ec0a10d7a16d2005c1ff1c32002c00bc4cb03fe38640a085411c3a136c08282cd01e6007400b896524e250140a442cd83fe38640a08105131607c405c830f1282060c6c285291c0a3dcc0bb4149977e2caa005c1ff1c3205042a08e1d09b604340c18d850a5234cc0b780570b6a10ec3dd8e130f6a1f4425583f3248604542c7830f06560c7c0058de5142e074a0a0c1831b0a07fc70c85291c2e156405783d1094e1eec3de87c11f4a205c41a814102d605a47058d33180647b41f6903f04f60a1401083b11c1a37940a483ff079616c422685b91c3d05060c18d851c2e0f443dd8fa5015e156486c814083ff12ec2948481059a36142ab818922ee032c0ff42cd82a638740a38d5f21aa) (ReplayFast.packedGroup 6 0x24ec07c820f18b231040a8814f191e2fac17a82850f8d01062b0855f04e2038c1458826807b0304080803918fe326c018840504f2013c62c81f1042e00b465380cd10ee0104052803c8073085401c804680eb327c64d853d015e05a400e8ca28073326c06080b7017a308c5f58bcb00ea00e464f407580a600c42b185610b26328c0af84a718160f94039d03f192d00e605e8bcb016e2fac0608c23013a040c64d80030a7a04cc651902705de057c8d08c0a800700c40018c9f007231640398103063e323c03a8c9301d207c40fc81f5194e31b47d8806b018202dc05e8c9b18462fac5e5853d050a2032074c073007231640168003193e0c3c01885650ac2074c3ec80e90422062463681a71936101412a878a834f0314023418980e603a4108830f0aca158401c8c5903a61f443dd802d0006327c018928d1936257c0238c23017e52f45e540e9861e15942b0803918b2074c3e987c900ea324c03981030006327c2af8c41034e03a420284091936329c0358c6d084209145e540e9861e15942b0803918b2074c2af80730fb621dc3ec80751926040c01680310f16027434c85bd194d01d60018c9f080201cc18f8c8f0072316418780310aca1584241809f103a207c3ec87b303ae0a145f5815b056501ce01c8c590006327c18785650ac231fc0fb81d30fa6205c0398c930802027a039cc7f007231640fb830f0aca15840e987d30f92017462090b10006327c3ed8877019a329c3d58c5300622a0c2bf927d047e00841ed8479010e03745e5800700e901762b2855f05ea06a201cc039064231fc19683290006327c18790b100ba1fec43980731926033465393e3066a3102066c5610abe081420485bc80e7000ca12803880bb11e463f8bbb0abe1eac3e480731882064477c86d907360b2c64f90d51816051c02e814480730c8463f8003193e0c3c01885610abe00e46538205081216f443b88030675027e2b1855f013d00e61908c7f065a0ca41878bbb0aca157c01c8189065a0ca45dd86a305fe0a5c0748c6d007208341908c7f0006327c1878031005e0fec1978c9b0162033464983bb21f6310417a85a0865f000c64f83fb005e00c44af8c23015a033464983bb21f61084620919f17950bfe0748c6d007208340018c9f0062158c2b084970962325c01783fb07ce208453e928d1846257c64d40e981e200e41908c7f065a0ca41878bbb0aca157c0748189873615f462082f503521f243fd833481d30cb41948bbb0d46034c0c480e9052f468c64b4255815e029401e8c22831302740728a7a81d3000c64f83fb005e00e41908c7f00622eec2b2855f019a324c2df8c410f120bd417f40cd8006327c1fd802f0062158c2af8041103e027e24183cc80730c8463f8329177606240fe820101a6310463681910b7e0a5c649809f0072228a04fc003193e00c42b1849701d201ac9368c9a8073095447283c080072eec0828003007231641908c7f2162062410281fd04021a8c0698ca7188231b453d8ef9233606442df82bb0af6317c9684039800607dc0fc8c7f0e3a329a001c003020a0c3c2b28561007231640e987d10f76027c61180f1019a2fac26b8529006216d2066c09f019908260578534819b056c09f409f861e15942b0803918b2074c3e9802d0ac6051c60580cb0bda1df201cc30f064231fc85880cd1846051c60580cb0aca158c0a7803917d6310401580572336081c3bd823f24821e5404f8bca8077121401d40f9841224ea071c4ab192e00bc018827107fa492a066c32118fe04141878813015e02b464d8c6d04122452001c30f177615942b0847901f2308c0018489090e0c6c63f90b103122e6417a8c41019a074c2f78c5927c6329a066c7d30fa21eac3dd80611816057c0668ca280070f3c649800301c603e46118479061e15942b08c7f03120f4434e86a50db2124c62c832f03a61f4c3d5806102ba302a249c30f1df2214462043d19926000c2494189977607dc10281fd18b2329c6208329065a0622001c0f9184611e408280310ac6157c1e78c7f000607c401f8201079a31b440b89150f7a0f4464d4003894611a407c8c2308f200c42b1855f0bfa0f3440b881f0f66018494d8c0b0006056c3c480a117d517f61fb83ed192d0f3e38d8caa81c711e418780310aca158c2b0855f05de42c41908c5901c61ea43d787d11036074c01f83cc81f3430c23c830f00622eec2b2855f079e329c46f8c6d0bfa207c01d8c930912121c07c831b1882307c63f82f503521ffc76a45fd88f217f21e7c3cf08f217bc649803b103e17f63d985fd028e302a2fec03121dd17be1878bbb0aca15842448487063631fc10281d318b20ca4196839a879f11e401887d30f56051c159d0ef181509c62b18561092e12ac64b819387fa0f9a07cc8df24fa2a0c109819324820aca01dc5630abe0f3a018c03101ea308a018c14704e2302c07c8c9f019600c42b28563007621c43bd85ed80ae00f60a78bea80771c74653803d007615842af85bc84e303dc63f41b78c5a18bc580416592a60594296408593f608ac31382b304e202140db804e8b9f1bf4173839a8b770f6446445b19e462b943a7458f8de2533a2bcc4cb0aa9156e5f78e8501e212522a0c47500450c1609483048a770bdc26a88868a2b021c9eb8ef909b9142608d897e89bb0af4115939889ab)) (q (ReplayFast.packedGroup 6 0x391402480f2803b00e46cb80351c9614bc00e80f101ce00e46cb80f5006a392c583802b095600ec71f8d3b0866391401780b9131619bc0ba81f1130a1f044ce8e4c80571204724401d806a11e401e801d20a6311200ec0f101ce125c01c8d97007e392400e80751c89007601c8d97006a392c017801d01da45dc71f84090056032c1f78e4d1ace167c035815d02b6046c3d28e36807f03c401c8d97006a392c255803b1c7e34ec219815b1c8a359c4e0802f995e02b405380a11c12342c69d802f237d00f601c8d97006a14bc72540398306051c01c803502a21bdc77983251c9500e60808035007203cca1a9301146500ee01a8e4b0876490c71f403981a6051c6b380351c96054407581291c6e13a426d86bb212a2caa01ac15302be04fa018c7090d52125418d401d8a660fec00e402f853a0a4423f402b87f6100471f83b91c75000e133854d1791000600181471816000464985650ac6032c0a78beb0056015c3bd88150075000e2b285631846000c651816902be2fac605802b0142015c065877b1985000e001852f1845000e0178c0b02b62fac0008c930006327c2008c230062027c40b87bd0b6900be0008c930006327c2008c230906027c88a806080070414001802f01e603240008c93008200c42af80ba805f000464985630ac2157c24b84ab192e0fdc19990371045000601c8c6d006a326c0588031000200bc0a3815b02ba057c6118beb191e328c1368283263a49fa017c001193e00e46368035193602c40188c0b005e328c0a9816902d6308c5f58c8f0a7a4c74415402f981600d464d8001193e1014298802f029e2fac21b896c805f00bc64b80351936000464f85310072308c64d840518da02c4018817b0f7e3ed42618497207d00be01a8c9b0002327c29884050062158c9438499104221042614001805e0004605402f806a326c01c8c6d0006158c0af80cf02ba31740ad8ca30e4e323c24b8beb192e0a0c91887a70089000601e8c23020a00e46368035193602c4018802f0002015c02a8beb179610c40f88f7707f20c8c64b402f819600f461180351936000c01885650ac600fc5f58169194608243dd877b005e01069218c96807f00d464d803918da00c413e8597194605ac647403d806a326c01c8c6d000615942b18561028e05440a9814f1816323c6518beb07ca0a0c0158057192e49fc393879f01921df201ac03918da00d4611895f028e07c46058151029e323c5f582830146015c04587a10f961f5403c8c590416081c63f805d188100d601a8c9f020a000c5dd803d008e00d464f84a70a5e328a01ec03d192e00bc01c8c6d015a00d464f8105000600c40ba87bb10421f440208479241a328c01f8c4f016e302c2108055179500fe08285630ac2125c13883e707d2329c01f843b00f22fac62c820d1315010601881750f7a1eac3dd8821020a000c2b1856122ee01840648c0b01e6057c0ad849719462fac21d83e8807b00d41918c9e806b01046538409007231b4101804d007a308c05680bd192e0ee48768ca307da039c02780b917d600ac01a4041807a308c01c8c6d00062eec039804118b2029464b80bd040207ec63f8c4102060644476859d05fa17aa05ec02f015a00c47bb40a58772166420f80a4808307d40204073807231b401e8c23015a000c0188bbb007e0fec64b83b921da166420f8ca30a66029462c807300f1029691d859f032e0ef41e340798aca1584052404d807231b401e8c23015a00c42b28561009601340f88079194e29ec62c804107f6325c1dc90ed194614cc0bd87bb0fa202960e8827f0502323c0b38bea80f307c405680310812010462c820b18fe033440c9204808302b401885650ac201045f5816902ce328c647853304fe0744039c7d702f5010601685650ac20a040e887d10efd00f64af80c3028e302c0f88101007231b42b2856102a2053c6478beb01460a0c8f687a10faa20640e88c59041629ec63f80cd194d00e62b28561007203140398c7f007a308c080895f00d609e40f88ca718b2010464f80cd10e21f440e9831102a2323a020c10100062eec020804781e61394655403d807201cc63f8003007a01e464f83b118ba07c41078c0b008e310203cc039006214e424084211796029c152403d807201cc63f8041193e14e401e4041820a0ec403581f10082329a039c215034d00f601c8497007a01cc2048ca701ce01aa039c031098100f625d8039092e2eec4248859019a329c0358675007a0fec64b83b90b32484420c403d82e200e403980a708422f2a01cc03d00f200e424b8c231936327c29e8075880a02bc0764073993e308c0188f10807300f46118c9b00f2327c29e80af006215942b1807317d600ac01c80c9019e302c02b80a4807301cc5f5802b007a308c64d8079193e14f420280af007231fc0188b6700622eec389869f194e07f40fb8c410b7e3162039c03d1846326c03c8c9f080a01d403940b78aca158c07980c9014b1dec3fa4079807a308c01c8c7f1936000c5dd8105014a329c10b8c2f1f622fac05e8bcb00f212a407940798ac6125c25384ab1946325c03c87a72461029608280af000600c42b28563040a101c0528c41041e013c5e180bd17d62f2c015912500a6038c3bd80c901e50296102800301c63174605804783aa017201ec03918fe15842af803d193e) (q (ReplayFast.packedGroup 6 0x2b4c4d18ac9158a1834a1e84450dc622e445b81f910c620ec15693f713e616b4374903f0e762b4444a83e1081604bc9168ac684bb4a6412e84d90a4e097418c929904f226c413e84c918a909f694c83191362136436588af18c106fe37886cb0e6617141368f2107be12940ca81bf14f109e612e82d504860c64177837304f2234427e929904ca09f459784f1161509f61da82770a4a13c44ff42798d96274411082d50c3a13f4a1586e10ac21dcc7c188b712222c34578860d02650976121831904ba4e444d78af506e618e46a1827181e22a6212ec2d52532149c81786cb05de0c64984824309fa50dca1c83ed08b21aac136825d15e22bec36482a884bb1dcc12184fd2532095459f8b2f163250f437188b710760972136c5c50b52466c790425da5322cbc7aa8b0a84ab11647c182a9116e1b2460c8b02848b50f47c18b188487091412194371655090e1219299048a1b2c26c83d90b7640ec29342459622091459592990969091636482430c3a4a6459a84fd0d960c6417785f127222b5c58f8b010e620b5425e844d16861bbc2e28c5f207e3c84216904084874a6418c89bb166a13f41778b3d0c22090c5888471165617c49c8944115ae2c7c5808b4706e6116c25e83031686188ca1c80270dde1ae42398475004623ac5078ca108f6224417b424388f2090c2f8812484874a64a208b47063226ec59e8ad7048609142328526848b0c644dd9441168e2b5c1218b2b04421cc4308855f0d96082c106cb01036e0832121c2210e6218442af86cb023a119c0db922d04164e52116c9171365085e1ca92951d42216a107c46504150836206879081473a9c98480a281631b5439982f90662223405883f5125e188c217420b90aa1c42104c55f116e225c3a042078d6a2b2a102c6ff0fd9080e15689f2840310340b141df8c72077a050c62f09aa02820fec2c917aa002a0fdc691109613820fcc6e30a220d6a0fbc09900d907d6287813283e332040b741df84421034396929d2712203c45a85e683af513c8f58b6a802b192484c801483ab008c237824283a300243fc41c78de221820ddc4c701a106ae0cc8b268353001452341a7960613d45894199800a294a0c8c387067e4be4313808712ce106c9674189982e274a0b3c13f027a059c246417b8bf20bec8f7827282eb18c431789da82e708d45864167883a09720adc07d078504ce26688b91f0504a61b9800127bd041e8ad825082034aac02d40ff9d4a26ca07ed051010e22ca07aca0f01ea27ac3728f230c7227f207ac0f501e2280428889fc81eb3d644fe40ed8d9e1814379865b0e4903a632e8667078d038e0dd804e81bf11e4481812481a70d2447940cd8192033457f80cf89e62bd2066c0cd162613cc58e40cd819a2d242798b2a819b0f8c0668a0309e62832066c925168213cc59240c995362cd45028b2f15ee249458a40bd930a1a0205dc1bd161102e62f88b20816f193402440b185ca4e5a057c107030d02b60568b5b09fe2d4a056c5050a022e2a055c617184902a61ec861f1ec6447421740a58c222042051d19b00d502864438654813f10444a684d3202902763768b5c81230b2407f408b871e2df4003407987ba1dd203ac63907c21dd2039c5370bc501ae1f685aa80c32b4c1c58b4680bb1a9451040558ade0e0a029c6a5033101363988a76808f1cc45b64045a6da1452020c739059d00fe1a68fc6807b021c4c4403b8cc217ea01cc2e102e500d60258a18806324e444f402f881e4562015c22d035500762c081c68013134c0274007805600e46cb80091c9203f401e801d000e00ec69d85b50f1a45da015c039005e365a004c03d003a002401c8d97005631740558d66805b2efc580402b807a002401c8d97195e00ac190871d12821c546f78e4d013a00c401681f91c7e0ff465a402b8de60c3c01e801d0072365c71080fb01be382401586d10d9a00bc414917710da032c616815d1acd00ae08280391b2e00d47258307190632247228d3b1a16014c2c9401d8072365c01a8e4b0a5e11e400484811c92041426b801d00560ee42428e3a805700241f6401d807200d471f85590072365c01784811c9200fc72683fd003a00aa01fc105001200e46cb8caf0e3a01ac2548e21001603cc18780de8057120472480090072365c0ba87bf007e3174015403f820a00e46cb830f007e1c740358e2101be002a01fce4d17a202a471083211bdd00be057802f1c890026004804126ea00d472580391b2e00247248533007e2c1c2468041806a392c01c8d97001239242998497000e010472284210289010607e80af088d002601c8d97006a392c00e852f0072365c0208e45005e01040048e44808312ac71f83f9000e00e422a8d96807f00fc01a80390ab100fe01c80350aae00e46cb802f0a52002608284ab1c7e125c004801d807203d46cb4009800e00e46cb80351c9605d43dd87c11f4a215c28984db1ace05740ad8e371a76002404883fd050639340358e08800f00d47258007003a12ac71f843b1a7600ee0ad802a803b00e400e80350aad001e00e85290072365c07a80351c9600ac0ae815b1c6e34ec05084370876391471f903f07e616d471d87bb1f4a155c62e91fb000e051490380bf1bde077c606402b807204fa00ec039027e007401a8e4b02ba033c0ad811d1a7628cc21b94350ece) (ReplayFast.packedGroup 6 0x1d60398063063201d498089ae80eb018c0588f9100c60254039807506e602c406f944106320bbc4998b13164e1b8c9e1943d0f9e2a646f88a030de62c8c1d38ea707b22b9c0d783eb1481037ea20939101bd02c603980b1012a4e441b9944101bf2c9c9e182708163018c03980b126022c4a058c6e3012a018c03980750a0e0d9c177944101be041c9e780b0820f116422d90551609037e18c855f0ac24c045018b2304ee2c92058c063012a01cc03a85070dc60b543989301160a1d3c364903080eb4a649808b2080e7025418c9299020e510403989b116620dcc3168075165e02c44498b1481634a6418c89b128822cc430682210a1a04cc57b4075a5320c644d89441166224dc1778075162a1b8c2868367140a191c5aa8227165901d694c831913625104598860d06e603c48f281df15ed01ce0df9441020e025403183190a0601cc4db862d00ea26d414888b9116e20b405887c307ba45e44d440b1863226b43f786e308be08b203ac107063206fca208073136e140c04a80630dc23e0c45c88b71f1201d44d6845f122e26cc7b58adb135101d618c87c307ba037c35385af136501ce0838503288202541b9819301622cfc0eb944116362bf4206807300e902c60c9809506e608840838503037e510416a873106320bbc0fc8b1b0dc6117c0dc8a0b0c8e2d5459c855f0d8e068c432825312d21e4c3f083c515421fc412883a700de02c20fcd44103af03c410b8aa0832702541b98221037e041c39886cb0c1a18b49e181f90326119407881d71526157c206820b0f21064e3f782d50a060dcc13293c3288240bc1018193040208a2101ca9d140e080688492a30e2e07720fcc1f9012a0dcc08393c30c1a140c0df893d153e03c412288b91be2218c59b8afb27fe3daa0fcc107012a140c316860d044206fca2092990ac209740998f8311724f7c20580a915f1075e07880df153906fe18c9299037e31544d841bfa53213641929441020e025416a834d06320bbc1108373037e075c364845d03f22cb457b8b31081a18343e281df165e09dc51441f986324a6426c832509e2075e1108b09161a2bc4306813304ca2c2c13b89fe837f0dcc110855f0c22085c0df84f1161a24b454a8df101e250f458141bfa5322a6c57b8b31081a3394092c0f11629041ea208319137602545a3847108f2041c59e855f0c1a0dcc110894705aa1cc458081b7041a103442a87f301b22f3c85c8249055e0ac408785b70f1d041e23880df08e24a645a38b3509b22c7c2fa87ef1ed62c045a185ad088a080206fc7290d96099c83c40b99282230204ac09515ae17c41c28b2b01be11c204ad299012a02e459688d3159902e604a810711a6025403180b9020e136409284f1158d0496a2087ef04fa2b4205cc45726022b2a04ac095017204942f89381053a2a62092c0b90632268c565829d03ae2a3205cd29901722b3204ad29909b20c9494c82790d960c641778125012a0dc42a14095824a02542788ac728822b4c12e8ad10d8e1cb436581bf041e0b4c3728208837f06fc45c943d01e22b220dfc1a30f3a1f8c85c858b0b5a44244f9412589b2049204ac4d906324a644d881251345018e18c8243037e018c04a81f9134617c44d7812589e204920fcc243037e025412a929900c6041c14b81d7a70218449c8811d28822b245628ad303ae111456881f9256a080a12ac10700c6095414e8a8d0be22a6214ec4570dca1cb4565902f272250e43b98ac908b22b4c5f8943c84ab13f40838063041e13c437282d30d8e1cb4365902f08ae1dcc5638ad3041308247ab420f88ae2a32083c457159d02560df824309fa1b2c94c928b06e2025410b810709b2083c14b8a9c841f1b2c945810709b24a642938243037e025427e8371205e085c110877300c61cb42af8611052e2a84549862d09e2103454a820f0f2108a65008a0b11c6089e6f893a283272a844868aed152d041e27e82430d964a2c1b8809504420b540df81071f0622e445a8f891d3e45cc1ae8df1021a2c8c7bc8ea92136095457c410789fa090c365928b06e2025410b82d504ca188c0df831905de4a641139391286e50e401386b90d5611cc23a80230452041c0c94229940e23ac59b4227a5320a5c54c41939626280454b88471631041e363855f04420b5439684970dc6149ca1c841108b21e4c12987dd020d025612182d50d964a2c1b884fd205e09943b98623037e018c18c89b3136e264c0c989af27220474a1b9439082202544d689a91356116432384bd060626d20c9c319205e1dcc4db81bf136618241218063032616bc22789a8832713641219299063240bc3b989b70c5a06fc4d986090d964a2c1b884fd1196018c3968291117222dc45a882d10c63a7c14b89a10dca3c342b985e50452089c230846308be1df44d48823088a10f40c993f6852f03c42934291a87a3e4c145c9ad01e2268212ec6e116d63ffc7b640f78346184440588090fc61fcc8079461049203dc77a406389fa0c6494c893713622cb422b8acd1be2018c59783b50a4a2cc4a1d8b1480c74a6418c89b1126e018a0dfd29904ba06fc13cc457159906fe177831904f206fc12e828b11a62b42145d44104f24e4412e824311a609f65628acb0632268c569860d089e13c42d68f6b158d09e612e861d048613f418c92990a4e17c408e9441159a))))) (q (q (q (ReplayFast.packedGroup 6 0x26da001c883000648342518147029e0544277803506d6185c1b98189049638ca201c72d0a0e063453343e984420fa2163ceb9058d10060c1811b06fa04fa1fecdc113650fe636683d107f21c8a1fdc12b1d510fe62e6831081970014045405780ae032a08fc11f027d0fde4ef89e109e60aca0bbc17714a50fd66a7853d1a990fbe50090c7152d0b1e48482c681bf157c06f43eb98be40fc825404d8abe1afc02643e9872a5254786439f85b615b44214357864e1084855433d917a22d41ba86931f0e3a8a117c17903fa0b24117800a853b140c283829c83d31a543488e94818b0e4c19e83568097012c06281e91459005600a8c208207010c081826b067311e414c41a59916075a081c11b073e010c0d2810305eb2c1458384f304110b9e08d90be84a7094c17a82e704fa117c2d98bf508860ce21f3c4f309ee2c12039c11d00e50f9646883ec87c7233436784c918b50f7e060911a87a31c9400c871e879f4eec4be40b98d9a173405c40ad8aba034493580ad1736298c5c841f98de607e21e6c17903fa08be279888482f30c8c117406984de49cc0bc8658804b186483b80250d6600e403e866100d2050a1e0c62f0f3a218c2ba8651262a067c22182ab01f900ae3138087085e10a4497802b12cd0ef6085804e831729cc0c543bb89e2075a00cd3010e1e1c1400c83410e6e148435442478e6e15041234081868e260200cc081003222a42368475181d0d8639590908033020439b80190c0a0d84066c11d020500de01b80cc877300dc2c743b5806e122a1d8c037124d048601b812082ef00dc0bb4397806e2b0a14cc03705310e3e01b8476871700dc7e44385806e2e9201fc037007d0e0e01b89f480cb00dc032423d806e08f21b9c03716f90d9e01b879a86c700dc28c40b3806e02ca1aec03715210d6e01b8798867f00dc327433b806e27c219ac0370a9d0cce01b89f8866300dc478432f806e4a42196c037276d0cae01b93d4865300dc4cc4323806e406a18fc03717650c6e01b9002863300dc7624311806e1de2181c03717510bfe01b8b3a85fb00dc4dc42f9806e250a17ac037157d0bb601b8aa285cf00dc55c42e1806e28c2167c037147d0b3601b8a0c856700dc4f442b1806e2b7a157c03717610aa601b8a4a854b00dc575429d806e2e3214bc037144d0a4601b8a80851300dc5a0427d806e2ab213cc03715a909de01b8b6484db00dc51c4265806e2bfa12ec0371435095601b8aee84a700dc5604251806e2d22124c0371689091601b838e848700dc545422d806e2a22114c03714b9089e01b89c4841f00dc4ea420d806e28f2105c037150d082601b8b0e840700dc5704081810250e20a9c037141a13dc4ff4081a60200dc2398019071e11d43a586b90e6e047438c85230a36138c3bc86410a8e1abc778863f0102054c09e40818e9609a4040807b004606744a0907c8337061c915819c820724e411c825b06de105420b803185d6008a00cc11d0032462c29180370ef2152409f4019803200c404dc343130100c600c871b01e21db43bb81ce8033066c38c80190206049c33e80308033066c39b87050e1e1c6400c80d50136220c09f409b88ea19f42764019840619dc01b82030242066c3b687370e0a1c3c38c83af0c2e082400c82ed0ad61aa200cce351c620d2c01080190a9618fc04d907d07de34e46f681891c5e10d42ea420984061cdc331866d08220f1a101c19b0e32271c081c103204d066e101870f0e0a1cdc35482030cd61cdc3308411078e1c3c2ed819b1e623d445cf812a840703c44a080c30eee1db438d81ce84030d041c390b083af00dc59941bf806e2ca2015c2e5005506be4b78a02835700dc47f41938c86261415f867a82cf1bcc806898503f1022e01b808a828300dc58e40a38db2028a048c0370ef20242031c2cb048d00de0a08037220e018c52888d1149d050688381af09e2064c0318a528267046c4b840dd8bca0502065c0cb1fea037201bc1bf00c6064c01b910714a613c4527403780c6064c01b81ab1d1e294a01bc0370266059c3b58f0e826700147ad8e8f0ed62d1a01bd10700c6293401b839102660b34523413380c6293401b8319133608841ca83971486276403183191336293437184ff0daa125c311944d116a04cc306944103ad04ce0318a4d0c7210343978319026621f452c855f180e295a01bc639081a018c18c899b0dc61cbc36a8037278e296445c88b51d3e4a2c1b883850fde291c52b86970442514a0fcc94118dd07ce41d812e80e30d8c038832a83af018c52d4193a722018c0c9910714a1064e36581930dc606fc283849728820c6408e81f9040207cc7b688b9116e218c41d94372516441c1b881d7042e18340318a4305ee293c9fa84bd0c6e4ad452c41d7a20e075a0f9d441286e2c340c981f91e5e22dc41d88b90fd250e423984750d561ae4365928b06e2441ca1b8623040217c418c86e3037e141ca20872d097a18dc0978b3f07ba09b4013802311d6265c0f98b6927ea267c54289e7051210e4a2f42018be2441c0318a4683f3441c0318a4c83bf100c45b41d780c60c644cd41bfa20e06be94c806314a9064e9b5910702cf018c52f4107820a17aa06fc45b0d8a0132058cac513fa0e4c54940958d762caa03acfd902cd01ce2b682e705ca1be2031c87b00c601cc03a93011655) (ReplayFast.packedGroup 6 0x2ac453740a58492184c34180a50d86040a0acc057022a143c31c80c3028a0924309840d028e028c3958b0d1636282c267909d20f605cc569846904420fa43c88aa118322d620a2c23f028e09241b88035029e282c7778ad28187015c0a380c30a3a1f0c36784cb2076166c07381831e96259c0968a0a80af030c0ac8b1b028e05640b4811509b2051402b82490c2610343718bd702e7157c0248b3882d305145a3415981462344586414f86f2078a0a3c115049213cc5984145899e270a08acb27286e030a081c0491509030e0518b0c817f04740e340a3849213dc05140b182060c4411740a396624c0c59384f504910276093825a813730ec5f3404980fe0f644338f6b00923a9c10983d9091a002404184291876051409e811b0489019637a86450145015e5e08b9716dd012675381b51ed6084c1ec861f17fa1234235892f1ec610bc05f804f09a20122006c565001a309a028c5c520964b74538903f23364c5a025c04b26e242544228b150a4605042798b1280974dc4376909509fa030c0d1804b00ca014402b83e102b239ac2d685af097a1c7c04e86cf1611015e66f86ed114e1d8c02b804b215e030c2fc9095108a02c41a6816901360bec08a910d03d50456a3b808a8163015c1738ac48137012c061809b0dda229c66f8845145a44341ef8263022a0a140c440578096068c061809b0dda229c84a8f95123a02c40e68dfb1bea12fc25e839302be05a46ad80571a5102c60d180b107c22a4a058c04b0dda229c7ca891d00ca068c061809b26e2425405881471bee39ac0e684bd041e2a9a058c4fd02b216b42d7809d153a07345fc406580961bb44538f9500ca24740d180c301364dc466f8051041e2bf41f08e6b1bee12f40e68aae80cb012c0d180c326e21bb43b188a719be3e54422805100ca02c40a78e6a80cb17dc26c84f300ca05e4367808701524eb44eb871e8163068c9b88cdf029e4dc4028804b215e393c06184bd0096026c9b886ed0ec6229c66f8f95108a0144058800b07be44346d4853d1cd102c6376827f02f637dc045817303fa3c7423e404b8dda1d8c2fc804b25921bb492a8f9526e20fcc06884bb0346030c04d909509fa229c66f884503da2bf41f0820d1bed012e37692551f2a4dc41f980d10976068c061809b212a13f44538cdf108a012c0f680b1041b073412984f3156d012e376925526e203440618cdf00ca1bb404d8763114e337c7ca88450e6a012c16d87df0682442c5af86db0ba5012e04585f70bd2021c3508be7275a2204172804a83db45ec83e8a1d03d902c66fa8df707c202c20d1cf9519be4dc40d180d1167d068e06186ed114e337c42281a30d9e1c7c12e820d0015098e1fa8d1e84bb068c10786ed2276026c84a832102d218d2107c6ed22761b3c9b887350d51083647c81eb87be21320d1c0c31f2a0a2427b8b0a831337ec6fc853d1af5030e4228f95165e026c9b886ed0ec618a484a84fd114e337c7ca884501860abc13b80d107c2051c72781890b5a22844378f171cca222c1af820f02f6194c2eb860908820c0c14286cd1bee1c8c190917a82f717a413f82831bee351c8df817a831339bc04e85af0605051e9b880508187211457b8147212a13f406181890dce0f84450886f107e1fe422c849e8313211484a84fd01862c1c22d84f5031212045fa4189a12a21142918b56828f030c9b8909509fa337c42284bb01a22d8c5fa845f0a462e6a061c72b01364dc43768763212a13f466f8f95108a1cd42d680c307c20fcc7278147097603440c4805d1c4e31bc3908a1f15b22c1c38086d1089a0bc453f418981a21cd437683f30bd21c540858189160e068c6fb81eb05f6126c2c68dd3174e39820d1c27f050a002c6418d46831311e45f041478b5a1bb438f8e6b0d9e120458340c38b5a2d8c06885af013a2d8204dd3710136034437688450186229c3b185e90bee09b47ca8a371426051c450886910ba4254314860b1e2e222c3288443031228d466f80a90a4602ca0c4c6bf25c245320a3c5ad0b5e027451a40c3a6e2026c06886ed0ec618a484a84fd114e3e5406189f3028e06240d181590b5a16bc04e871f041a1b3c27b8a228347111416789e509ee0dd45128bff142906260a386ed114e4dc404d80d1212a13f47ca86d10e3e16b45048159888a058c5fb88a0828f1bb4453909504ba13cc2918a108187026c37688a7019a030c2228a1109e60972061c0cd26e2026c06886ed212a13f44538f950186051c2798a10828f13dc0a385ad0e3e1b3c64a4147866e222c78b84f30615030e167825d05c213c4206829717fe058a04dc6ed114e337c505408188e22caa034c22905fa068c17f401383c613cc52a400383060204061871b0e2a1c244a080030026112c354401382b20202001c08102b2054438d937101022fa433f82670186250427c8109009e0844494801307661bec03480028103026c08481510e360624133814711061a04040800b0cfe061c13193910712021c04543899f324cac0fe817309e22212131c00b04de022c4bc932b0799092e1c5827883131c6c0a381890d0203044ac418984962f240c4871b1106002c0a88109030200144c08929042203f41ad808b26560e2409c911683130624125cbc91ef205347c841898492098c598414f96360f8457e4147843206041de403586ee)) (q (ReplayFast.packedGroup 6 0xadc2d683211591068620080cf819e05cc0058c3509ee0014160416d855a268a09dc06101b603141d0813b02e6032c09fcacd09ee2b1a09dd30301b60e84030800501e72b2c03bc4f5158d018606d8061074209e2030c0c501b6024409d8183027e0e74030807701e504fe06d827882771bc41f8827881b703141c88235027e02441d3816d01b6080c0eb40db82e6002c36882510c5a07144d086e5230e0b6445c88630cae06842ec8607062e4a4c2d6889d0b0e0f241b8810d0426036c09d41c58c5a183432b88871d22461c176416d818a04fc11a82ab01220e9c1a68173019607a49c893012872047427e816d0d5611cc0fb8247038a0e5c0eb8251041209940a08bdf063607cc45b41e9869a05cc06581d7050e082209fc235018a094412682210c1a08d439883910c5a4c0c0df8265081a143ca2a875103d222d41b88f3f03061384086813e849b0bf411ac0c507220934147862d011e001411a89a107020e44062824d051e18b40478005135613dc4d84235800a0e9c11a829309ee30d2149c005074e08d414783910d820d341bd862d0c16412437180f1054d0a3e1c894d7074e00144dd8b11275e2a92126c0c5054a26ec06282a5000a0e441c1800b05e60a3c14983a716221b049d384f709ea093416882d9157a2cac0cf819d12c50e0e0028b1102e613d49818b2a854b18b41c8808f0c160d3400282a513620e0c4d083a707120e2c1bdc4f506f50e2e316808f0c161e0c4c94389869a06ac3c18994870718b4047838193560d3436084f527660dee9818742854b13dc4d540c5875a0eac1bd81790ebe1d7400293010189080e2228264818b010c37681790ede075c17e80c5054a13c410140c583d60e0416680c505d90e060d5828789e206fa062c2210c1a0a1c062828886f74dac002824106d70f9c7e742758c4e021c13a8ff086d31b8c28686c312950d7e5958acb177a2a62014d3d300510d6e61c80288087193402140b18c9a02c204dc64d01350246326809086af142401440158c9a005205cc0b900510cde1ab802886630f8c014432fa8fa00a2012c025005105e6326817882cf059c0144327864e00a20c9c193005103a607480288153193405443238c9a154205ec0bd0051007e00f8028864319341dc43118c9a0ed2185c3cb005101160228028860b137401442f38c9a0bca181c5c300510bee1bd8028801f003c01442f1985200a2175c64d10650ba6326860285cf2d2c01441e783ce00a2172c9c900510b86326838285370a6c01441b3836600a2167c68b00510b2647b8028858b47cc01442c39f4200a215fc58300510af646d80288293052401442af8eca00a214bc2bf005107060e08028812f025c014403b807600a201cc03900510a36162802880af015c01442858b9200a2141c28d0051016602c802884ff15c40144277a97e00a206bc0d7005109b6198802884d726140144263919a00a2130d3d7005109764ba802884b715a40144253a6c600a2124d36d005108ee2a58028845f49ac01442138c9a0982107d15f00510836326910c83fb193486441ed9ff600a20f5c64d064507363268ece835f161401441a399be00a20c4c805005105ee7d1802882ef173401441738c9a0c420b4c5c7005105663b6802882a71ddc01441478ce600a20a2c6710051048e3308028823f197401441158c8600a2081c63f005103fe30d802881eb186401440d38c9a192a067c64d0591030e15e8028816b114c01440b3858600a2032c6790051012e02582cd02360192025c04b003e2812032c4f309ee280c7bc89fe8097012c9a4804b00ca033450140658086283c01482cd13b2046c0258e9913263a944528e912746280407889eb0dca51344fe404b808600a41c882cd01ea22d43c0804b13b23a9402d899280970b3400289ff09ea06ba018c2e90061010e1358043009600a41d1806500360a6408d81f712624312025c04b005202cc08981dd074a0c141c08029009602cc08981dd074a0c141ad89fd059a28141be80c280cb465c422804b0052046c975836b06d217e411d86a505d602d406889a702a62812025c02900ca0ab4025876f04f609ac9aa8885186e0c8a032c065074a09ac014804b0ede4d5c9aa811b0472033c52a89b1253e0a645738b2c819f033c061c60b05ee22243c084f3135e3a94529406580961dbc014826b074a4d5c9aa81d704ca06fc17e821f0c1a048c29d84f1065e0a242af8209092e019417f404b874a012a052c50f0bc1028e090817680ef0df408f40538d5a014a030c37d01a500be234802e80af18642f940498c3e06d41e740358f021cac48d80fe80532bf40518b0d028e012402b940b0052147c5a38061006900a60a38057030601244db940b0a5200a408a850b163500a60438dbb1a26029c01480768093012402b8061820226da024c14700ae030c01a81150ede0124a2a80f100c1012601a851d022a18e4287840d014622e441681830af2110c21e83dd0f862c3201ac115049218e4287840d0146040c45a8781014a27344d2803500920ff2081c639022a3fdc58d40a5814602940248b0c814b2c6c08a82491fee22d479f9189021a4aec1b88dc11671015e0a380a500ae030e3b78b4680af029402b8147141650145a340a580ae051406181590492184c08a850f0c72040c05286e31635040e051824916e2) (ReplayFast.packedGroup 6 0x4e440df4159805a094431681590e9e1b940b6c0f105d905661c8802d04a218b445c88b5105a3cfc0ac81d711a2082422e8265081a138408681830a3a036c9cd816e82af00b4128815707223e64078831882c7075c0acc4f102b1055e9c881bf005a0944316813b02ae075a0afc50f04c90566468820882af060c06d84430a3a132c378808704ca10342878f59117222d44168f3f087a0f7425c8459282a138209dd39111a20d8a016c02d04124dac0df8241077502862d6813a805b2344021936b037e044c002814102ae01fc19a82ff0abe08a44e181d708be1b3c58b82790e620994317840d0a1601a42228163051219140168ef900d60aac0508655044a222c1668bb925460bb20abc11326d606fc132850b02ae270c0eb4157800a010c1b98245000209e417e82210c1a08a49b581bf04ca01a4222840d09aa058c42f828921721fbc17f414d89fa143498081be82974c0c0df40698b5a125c034825101a23dac17f85af051207741f685a480d3052c36785ad00d20f4437782890b5e3dac17f40698d9e1b8c3a6872d04ca18bc2d68005045211e40df845f081a3dac17f86c70b5e16e414486ef0e4a1c7c0b9874f0546177429488b7116a13ec086821d06aa2ee4432885304f20bb416882d70faa016c963836f06da074c1708069230a07ac18e8dbe829712ec267943703ae50f445b883b0dc612740df413ba7ee099209acf6b0fde16b4144835d0d4d04b627a8af0820f05640a98b21037e2cac1ab81071596014c529835f03da2c9409683251f0504b60df88b50f023a9427b8dc1135e2c1403f8b22820f2c840df8acb04921d0c4d78107116a1e048698dc1160a083c59141079656041c35d93dd15e9041e59581ed164a03c42fa8f8281fb075c1449163037d03ee0a084bd041103e6278820881d31b0c1ba872d1d4a088430988ad294a1a0a06bc24105f5035636881b501ad031e39180e90e49030e55982608177230429340af96be05f2053c7350c9212ba051c6ad0d66099c083408d8822189c49a40718a2e4c02035c08708923234608405386ea028a023c0c3278900b637a806a805708a4144818d0281008605d89aa802b02340164011848a0dcc719400b8ae60bfa003c0870016001c1e2842910ce0832003c00706e205b400885ad096608a2008c00b0022005401082b90576002436780fb0e3d008600580150d9e021c31381fd004200ac00d8721060e0bac8288429277623bc207842a8043004400582ab000e0dc402d816d0b5a088c828840b11ea0082015c05b001607f400880150d9e1c9438f8215110605cc4b3855502be0cfa008c0070016095c155837102da189c00888d102ea1824015865311121e046e08228805716b42d78c0514b10086304855f0966194c15482b3008e221a008c0070016095c089873504be0054367807f010e08fc32484af082649a43b780110e4a09ec2468c111ec210640ce8883052a01c452a401188261b3c0e688d1176a3042005c00b002a001c1b8816d0c1201fc0438627002208ac096864704e6070c87b819f0b8200845a885a70b5a00ac1e289910aee215444580530e6a23bc273824280a71ff41f6402b810e055c3fe806a8023002c00a800706e205b4367807f010e189c00885c1005612442178157233216ac4808195094240ea015c19f078a02ba008c05b0d9e021c4f687b1191a03f422483d30c021d2c16585cf01aa0e6c247833f0036004400180530b96086a005c0150d9e021c00589ed0f620f4c30084c50e95002e00a800700b605b4367807f010e189c11f819f0b82096419180a701f212442178429255a055c2058413081e110c4bd839b0ffa11ac005801b0e4a0d140158173018e0ea415040c782ea031c19489e303162792063c371148e0d94195401b896e133c0b9400b8d9e2eac38f800b0036031c29385ff278a35446fe828107ed03e61e28007033e0dc40b680af932208a2053c07f0646001c0cf801506e205b436780a72142044c392834b015e30f424683c513220a4409d8948814f005403f832301f2029c46e80fb83c605ca07cc3230ff2029e36784cf09a605cc0c38720802b50dc0f191190de21bb402d8173002a0aac37786f3000e01fc38380a70c2e0ebc2a98e5a814f17fc03f80870c4e08ac139852707e617042c88a58802b1bb437986ab000e016c367823f002a04d4247810900061c0c005825f13f603e430b83af031d005637786ed0de6001c02d816d010e08fc00a81730016097c88c84d30e121c1c4fd8617075e3afc6fa8d0d1c4a367c72d8dd101f6029c2db8cc8802b133c88c400780b600540f18173000d00f6043803d022e050a00ac6cf00fe021c3768113002a09d4137837f04221c9200ac7eb010e030400a814302960534a17416d80fe295a003c0a3000d04ee11685af0415033e0bc80cf258e022a067c179258e0bf413c82210c1a05e4447825100c2099406781bf03ea143c144855b0c8e079430081cb19d1033e0bc83b7019e0e7a06dc51d0af103160628ac7162226ac5f18a94818b031407880cf160a06ac5638b1113562c0c316850d0dc63fdc4a588b90d0e51ec9ef40cf8a364c3c08e84eb08ea0ba2062c1ff0c1600144ff81ab0f062c42030c0c501b6018409d80cf03420ebc4f9816d03fe2b5c36083410da20dec305839126f2522437188ad10c6))) (q (q (ReplayFast.packedGroup 6 0x1489d867f04320c3200dc001000e004c5958391002a2c4c23c842705310056000862d0016023c4d786e31e4a22dc45a88bd14a606640de90af160a2c8c06f8a988027002c305800726d600040098199229222b4002847912662bd43178015135e032c12281ad0ede04a4591840b01510056431879d001600040cc86c3000a182c03f8b23078216b42d790a10d9e044c5928b2100aa0bdc155806a80274dac0424007800e0004565800b260604fa003c001286e2b2a000c0010122004c566800715ae01c40058001002601da003c015001618b4048800100262b34003860b00362b2437184f50d062b1c1b8800506e64aec562810d0eb1006e048800100262b340c18015001618b426c851d01b6110c562840d01e61f0c07883dd105e2a3200ac00128ce004e00988d10042016c00580150c5a004c048860b169e03c400d8b0713562a540a786e528c61a0a00ac015004304cc00940158086024459a81b11376002c52f8ea50086024459a8013001622b43ce8a5f036226ec39c84d90996005459e80811d361ff41e28bd2802b3e3c228401380860244005872b036e004c5808b35081a06c44dd802114be1b0c1bc84f51622005450794d7043e036459e829f1d4d005602180130016136400a8b0101222cd40d889bb0042297c58f845f081a1cac75288ab114a212c270810d218e2a941b08bb916862cf432380508043010c00980a10015004e26c80910016004c00281a709ea04b4583840d03620a8c08680612115004e02d80130042078c0058043036e3fdc45a87811172117c27a86e300b61cac75289f7135226ac1b8840d0546043489a8ae7006a26cc4d0939305c642ea010c05b0016010c26c8015036e2bcc4d68a51081a1b0c7528379014a22b44a5810d0d1e1b9439e83ee8027002c0488b15034a0da452a400780161b0436181a9158d000600584f3002603140448021069a002c305862f081a001c11f824500024f7c45691490055001e06780890042004c005800701ae26c403f8b2d014e2f9450240a78026035c03f8b2d0abe002c3059351014e2c54209840f08be034454d86eb155103469a880d10c921cd40f0936f12f60b2c0764007800e266a067c01309b20212062c0d715ed0246279800a8113004c26c8005010b035c14c40218016004c1a68053000a006c27980d7160d006e27a800a80270d3400580210026014c002812c8027002c00d823f010a1b0400940858042002c048940329122a4c4528e9127460222010c00b0122006c11f81b70c16103428784f5010a0294009948909be252c45283530d1e1352009c00b0d7e1b0c00980050041029605286890d0a3cdc27040a5a912252c0fd88a4810b002c04880a50c1613d400d823f069a13641b88053000a0a6401092f90abe241c04289fe814b143c206884f115a22e4a2694550d221a14270834f29110246005834d01220ec4050c00508a102460058451001613cc59a8b010036182c002800700fe1b3c26786c313ee2cf458b88ad0abe0f0448385ad0b5e283c5a183e51739006e005809116020d344dd8b7b167a13d458880cb07b2006c2464091869a002c048837700a600144614091801613d400584f3069a02440b980cb160d024600581b7069a024457880c51356103428780e9149d024600581b7069a0014009824513ee2ef400088a51d224e8c145800b13ee229474893a30c16088404784d5171202260788af280e306ec4e1406d9642168c58940698016182c8a488a51d2222b44318589140618b49a08b251f0600b607880148057078c52a400b80da050401682510016075ca1e88b91f1222dc371872d005606fc22f8069000a04d411482ff122e15cc13c82ed00b605ba034c00b053100ae0368141005a094400581d7287a22dc41d85070dc601a4104802b00df0d74097406980da050401682510016075ca1e88b90a0e01a2015c41127d600b4128806d02821b8c00581d7287a22dc41d8507041204bc1ee8173001a0cd445c8863014211cc5ce83db255a0242006c6ef013e1b342e2869b17c21c7a005c14b00e200b4128806d028218b47fb88b90fc622dc22f814d0dc60994052810d00d2082400682290016040495d842304f1002e114826500da0504016825105fa525c13c800b073a01ba005c229005a094403681410dc61cb4176800b05a61b349848b4d00550036016825100da05043168ff71172099422f86e300e20294086840d030614a417c933f00c20bf49a48279021e04449ef8563001901a61328f890f3a01b40a0802d04a20014034813504520bfc19a86c721720f0417e4071805a094403681410c5a3fdc45c88b708be099420682a3021a00b4128806d02821b8c396807105da0c641c281b1265207dca1082290d4a00c4984800a80e304341c88f890fc600b4128806d02820534316872d00de09e4125835306a24e4c17f813524c60824144835d107a00aa037c18303623d4c96492c705fa033c1b882cd03e2093c2a2806f224501b6016825100da04ec0eb807102be06fa036d39100da234414c406da72206fc0ac815705fa1834378802d04a218b426581830a3a1554a288443117220b443186570ca207ac2d688d104ca03c4104840d087a0bb422e843f01ce0f7437280a50112259c25c8eed021a01b40be846f229608cc0cd416f805a05cc067415982b2) (ReplayFast.packedGroup 6 0xb8c256806d0d061ff427b93f080e30bfc17e822911ae03f2032c0430005013e75289bc807f00041c387eb007a0304059888312760744012868c806f0c6401f8036800f0d141a186cf057a001c00c871b009e03d49dd8b1712f614a404188ef0536081406080430a59001e07a800700ca020c88b406b80e603c40264015840e0142009c015002501a600a80ba80c300541af405d802a0fe202ac0150495014600a8b2a809b00542fa404b802a0e1201fc015007d011e00a81ce808b00541d74043802a149a01bc01504a900d600a825080670054588400380064c0414c400d802a00d2001c00100561b3c001831302fe060488c82be80074c0400080f500561324269800d015a000c05a8007032600ca001c01509a600043ad81810006260405e8007032602cc2128035875e185c0084033802a02aa018c115008d00b603f8044805700540158001005a2cd401889b100660e9c0f68261165e2bdc0e4891f024900ce00a8031136200ac0008357159a2cd40eb8a9b177a092452a4031802a00ac0008357159a00b459a81d72742023a016c015005a2c8459a81d7005600040188acd006607b459780351362184c11081f515ed00d600a8035000200c40198391005a00ac00a826103b6025c12980450172149c4c081ee806b00041c8802b0232045c01a82e7008900d600a810d166a00c4019800100562b341ca8391005a09ec4d8838f04420a641078b2d176e295416a80f720c900c6015800106ad00b60158001023a0972015c02b27220054018802d019100c60188131005500c600a81d7166a28145668031002a28145668b35005a2cbc370802b006a0d9c52a81b909fa4c0201ac015005600b408e8201038e0322016c00100560474081808d002a00b45668a05166a075c018cbdd136100b6000802b12e626c40168b2d0abe00540eb8613140a087c015811d166a18ec3958031115a229443c8e91081616c479886e3162900c60eb802b1d4a25bc52a402d8dde0624016805924ca4572016c6cd060500ae0158b2103ae13d44688b06805700ac0168acd020226c2015c02b002a0d3451481d7162a2c8450286e308be143431d8757116e22d474f88cf14aa00c41c781bd04022cb40268a9a80633a7c0eb8fed0d2e2a6c10089b101ba243a016c015000200ac11f80050c76075c5668613023600b41b881a524ca44d416e948503120322016c02b16422c5428686e303ae00b492f8a54805b13d4583800d0236253a015cb35002b000400a401f8002042c00f84d6802b00540d1402186c614a426b81091131006e0438358802b00040b5822e800706040018014802f12b40df400d80020d6c006401584d60172006c001001a054c00a88d910490056000800d02a612ec1ab804b002a032459a8b151642098c31d8078802b0034386800106ae054c1b1803718b6098a006c10100160034000924304c600041ab800b0202003401b4013965613cc128400d80020d5c46c92c9058e3ae4072826b04ed002e000801e800f059c13681f8800b012c4f9400180160014021800700260004208914712ae4dec04e9303169e0dc427e83910742137c1884001800a001c009811b00860004005860b165626bc316800d15321b942568a530d863a943419049115a0e4400b879d047207dca1082b5125e1a94018930916462dac74d8b25078a07545df401380c24d22006c00500860004595862d000e002c30580f124ca4b1c0588b1303c612b437186c3177e1a0a003c101000b0014003808708220474981809b0279001e00280150116001c1db80cb2606210a003c00b001a0054065862d000e004c4d58bdb1529004e00988b50f02002c002800721a613dc98189b08027002c006862d000a001ca4689a1011e4e4454b8f2f1711003600a80130016006c59a800d0042032c1c64021800a004c0db80210d5650e2010c01300360054002800b20d24ab404385670456110c1e280b7041a3084a3b8371070e067c52f8991142a2cf42d6809f0d9a03bc38f400d8026006c00a80050622047400680d3011900369569437272250e40068ae880374c0c0024015800a004c9818172800b004c00380010016182c595862d000a05cc57a80150d762a641af808f0dca523416c8a53033226bc45c88b70da22c140de88e10fee1b0459183c101be16b42d78b13164a0c8418a92da802b0004005862d15ea182c00d8a530682005435a8a03011e1e0c4d78371247e064200ac015074e03c445c910b16263e240e481e51e262c9200dd149114a3a4457a80159e5e0052002c01300022cac31680070016001400d808f135e008445c88b7116a1e7445e8a53033206f41c38b05164613dc0158b211532132c06f8b1280571f7c2d692b9215900860008b2b28a23c943718b1309960c9200dc01300022cac31680070016182c1c880950d6a00b400d943b0029006e45c88b51f121e048a48a5322161f7c07881c903ca16b458985951649001600980011656001c00280950d6a42bc529808b045601a200ac0f116250016002800100262cac003800b0e5632ec72b8015160a1b0400d8a990dca523416c93a88037002c000800700262cac0028015160a1b04316860b215e014c5298783209222c445e8a030dc208744448f8516490056000801511a22c4a002c00100262cac0038391002a2c4c378801b160a)) (q (ReplayFast.packedGroup 6 0x391c29b8e431892061200dc001066e1232006c001000e0454008800900460064122800d060a04e409b8074801b001c0048023048a0064134800d000200b40aa81610279003600080ff02f600c41d38ef907d63b0a003c023004201540088009000a00ac00c80030026010c006824500021b3c04382e50036001c295401b80021b3c0bf848f13020a34235914b0422006c16f400d800200440048019008e05fc00e800c800f001c022400d800200140218023001e00ac010829d000600643678013001a001e00388068023008c004801106e6091400c8005001e00ac010829d0086007c1f9835d1c79007e00083308023000400880190006134c38d84bb00120014009801f064e0004269828d000208ac107802d010e0b9415e947700363be41e18029022e1d1200fc001051a008c0018019003e021c0008005001e00ac010829d00460154001832d0eaa22ec3c2801305ca0a6c1318443066614fc19d8eb102e25052008c1190022009403d874524b100960118009048a046403e814280230084011801909a600940008009000a003c0158021053a000c008807b004e010c0338cb70462015a008c023000a003c0158021053a010c008402782324962012c0010722015414b823701320b0a004c0010046008400c8003000a004c0048391006e015499c820116ea2edc08a8b87020a03ac1eb80e3052e40e2004c0010032000c3678005002600ac0128387041e00cc381871b001203840138285176e057407583bf02a2056c09e4027800600ac00280130032009401986cf0146000400c800300560014009800f0042008c0138025070e00cc38d87030012038410783710bbe399414e86cf06121704034818918b601440178639081a00d4221835d087900d600080f52776174403140098002134c15e80090072020c4778c1c8067000483d8f612232452c05784f90592260404181650279009600080190006009438d83471302011a013c005004206fa011c0010042008c1ab82cc8047003c01081410dc6001408082fd037e00ac14e80190c76087c3a788b91f1204d417f855f0c2218f41324021800200640018005001e00ac0398021020201345898107140626bc371863b0e9e22d43c08ea514a60df402089511edd00860398019000a00843a1803f00a62b2a010c0010032000c1078073000a003c000810714062b2c7f48b22802b00040838014803f00041b8802506e60076146803c80330064002833880330bd4002c001001e1cb400e8411286e00641a6896f0262419c9bd805b04fe001422c8f9f09fa1b748598263116e22d411e8781003e00845348a6d1489008675286c3134242344e5401f809e298200cc001000650dc00c94390d7211d401084d70212047412e833f027a019400f830908420122010c0010822000c00c87370d461aac239914b00ba031c0a283db10e900760008003003211e400e86f3023a00840d780010e6e000c07a84111d52462c15780270d7211cc23a83c70046065c80b402180020474001801d0de6017c23c801923163aa412e80330d461ae423983db060601645329016803b11e4a1c8473003a0f6c956805f006a048423c943908e600741ed802b048a11e4010898e806b000c23c943908e600741ed8001024e1cdc20882c5065e24e401d401d800250e435586a300be11e400180190e6e003c01581af00b20174208802112122f2401a81b3048a0074181937b0c522ad427e8977116e20ec27b806f0281017e23c805f00cb50e400080f5004e25bc00186b90d5611cc12382cf07b6007a02fc00108f2000c00c81af02ee03541ea83fb025611d48a58a4918ad0146158827d042e089a01ac47308ea04ac524813c8067000483481230119007e00080f50e6e0064208830903ce0abc02f400f806a00ac00f9437001d007e01a803309ee00aa007c4f300a1000e0368065000650dc007811d0a420004754801f0d1a0d240e0406d801e1b4400180650a420474a1b8ea909ae1aac805400f80da01c400180650a4250dc1ce8001023a1cdc208906712721aac00f823b001e052457492e280e30194066806d8116000400180650a420474a1b80711d5205dc00f406580da00ac1f388d100c901b6036806500ef058c0df404b81f200aa01bc001006e0d5c025401f91ba007c50f40718002021ca1c847305e101b6a1b811d00020824036822912de09e401a802b213609748c5814101f60b3427e830b0dc61d4c13281df051101b6036823f05de022c038813105d901c6015800105a60c3c0938035228609747bc82830282012c1048403051101b6177803505fa000c290814100da50dc02d8209024209e402a8b6880db000412d40138002054c01580130002054c015871902d205dc38b85ad00da01c403b82ff051203f437088b9116a1e7403c836305de123483b8309078a0cac0cf86110aed01e6000816902ee0bfc18f814505a22fec01c820880e3000408381bf16462c945018bd915320b6c474406d800205a40bb8147023e16b4036800102a601c40808077063e0bfc114828901fa09e436386e1117222d416a8f89259a0764353889b041205041ee81c90f8601e406182cc80f32f640b640778002054c039c4f3005501c601584f300e101b600081530056041c0df8b2314a62c941808a030c1e18cc370858917b22b2c54c87390202) (q (ReplayFast.packedGroup 2 0x144688005000e02fc1b58007000a1bc41ff800d80ee0012003c009000e06fc003804b11a20012004d3910009001e0029391000e003c001802b001201cc00a8061067a01ac1f34009812600aa003c00500e64e4456540058012008c002800f0056008414e80030032004c008800700860034023801b06e6) (ReplayFast.packedGroup 1 0x16001400386f107e2000400780090022000c0838a03001a00140038101135e184c52980170d860e64138401180e60036004800c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31323 : (runProg 6 (evenMask 217) (s31323,get4 s31323 0) p31323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h46 h64 h74 h75 h78 h79 h96 h100 h102 h103 h110 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have good : Claims4 f s31323 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3586,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R (R Z5238 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z6234,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),Z7640,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3806,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1135,Z5401,Z1135,Z1135⟩,⟨(R u46 (R u10 Z2149 10) 46),Z6494,(R u46 (R u10 Z2149 10) 46),(R u46 (R u10 Z2149 10) 46)⟩,Z2910⟩,⟨⟨(R u75 (R u68 Z577 68) 75),Z4290,(R u75 (R u68 Z577 68) 75),(R u75 (R u68 Z577 68) 75)⟩,⟨Z1325,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1325,Z1325⟩,⟨Z2403,(R Z6828 u64 64),Z2403,Z2403⟩,(R u124 Z3083 124)⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4666,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u78 Z1534 78),Z5774,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2605,Z7428,Z2605,Z2605⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),Z5270,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1963 102),Z6306,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2786 117),(R Z7696 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3866,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,(R (R Z5439 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2217,Z6550,Z2217,Z2217⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z632 78),Z4398,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u75 Z1375 75),(R (R Z5625 u32 32) u96 96),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u79 Z2440 79),(R Z6958 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,(R u124 Z3100 124)⟩,⟨⟨Z873,(R (R Z5089 u32 32) u96 96),Z873,Z873⟩,⟨(R u79 Z1593 79),Z5831,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2658,Z7462,Z2658,Z2658⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3725,(R u4 (R Z158 u2 2) 4),(R u4 (R Z158 u2 2) 4)⟩,⟨Z1081,Z5312,Z1081,Z1081⟩,⟨Z2003,Z6361,Z2003,Z2003⟩,⟨(R u117 Z2834 117),Z7754,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3935,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1218,Z5504,Z1218,Z1218⟩,⟨Z2264,Z6610,Z2264,Z2264⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4462 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u124 Z1424 124),(R (R Z5645 u32 32) u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2485,Z7010,Z2485,Z2485⟩,Z3199⟩,⟨⟨Z913,(R Z5142 u103 103),Z913,Z913⟩,⟨(R u65 Z1703 65),Z5970,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2692 u60 60),Z7492,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3776,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1114,(R Z5363 u103 103),Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z6422,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2893,(R Z7802 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R u10 (R Z465 u2 2) 10) u14 14),(R (R Z4202 u32 32) u96 96),(R (R u10 (R Z465 u2 2) 10) u14 14),(R (R u10 (R Z465 u2 2) 10) u14 14)⟩,⟨(R u121 Z1271 121),Z5549,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2321,Z6682,Z2321,Z2321⟩,(R u57 Z3010 57)⟩,⟨⟨(R u79 Z745 79),Z4567,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1474,(R Z5732 u103 103),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7347,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3258⟩,⟨⟨Z954,Z5201,Z954,Z954⟩,⟨Z1782,Z6042,Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z7568,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z6250,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R Z7651 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z281,Z3827,Z281,Z281⟩,⟨Z1153,Z5410,Z1153,Z1153⟩,⟨Z2176,Z6510,Z2176,Z2176⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z590 68),Z4314,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1338 u74 74),(R (R Z5611 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2409,(R Z6838 u64 64),Z2409,Z2409⟩,(R u124 Z3088 124)⟩,⟨⟨(R u78 Z797 78),Z4690,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1544,Z5789,Z1544,Z1544⟩,⟨Z2609,Z7439,Z2609,Z2609⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),Z5276,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6318,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2806,Z7720,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z3875,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,(R Z5456 u103 103),Z1181,Z1181⟩,⟨Z2223,Z6562,Z2223,Z2223⟩,(R u121 Z2936 121)⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u75 Z1381 75),(R (R Z5630 u32 32) u96 96),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2454,(R Z6970 u64 64),Z2454,Z2454⟩,(R u124 Z3104 124)⟩,⟨⟨(R Z888 u2 2),(R (R (R Z5116 u32 32) u96 96) u103 103),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1597,Z5841,Z1597,Z1597⟩,⟨Z2663,(R Z7473 u64 64),Z2663,Z2663⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3730,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1093,(R Z5329 u103 103),Z1093,Z1093⟩,⟨(R Z2053 u38 38),Z6374,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2847 117),(R Z7762 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,(R (R Z4138 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1230 u96 96),(R (R Z5512 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u124 Z2271 124),(R Z6628 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u79 Z733 79),(R Z4514 u103 103),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u124 Z1436 124),(R (R Z5652 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2490,Z7022,Z2490,Z2490⟩,(R Z3208 u110 110)⟩,⟨⟨Z917,Z5150,Z917,Z917⟩,⟨(R (R Z1734 u2 2) u38 38),Z5986,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2699,(R Z7511 u64 64),Z2699,Z2699⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3786,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1119,Z5373,Z1119,Z1119⟩,⟨(R u121 Z2117 121),(R Z6446 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2897,(R Z7822 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u75 Z529 75),Z4222,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u121 Z1279 121),Z5559,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2344 u110 110),(R Z6708 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u79 (R u75 Z749 75) 79),Z4586,(R u79 (R u75 Z749 75) 79),(R u79 (R u75 Z749 75) 79)⟩,⟨Z1496,(R Z5741 u103 103),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7368,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3263⟩,⟨⟨(R Z966 u67 67),Z5206,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1791,Z6058,Z1791,Z1791⟩,⟨(R u117 Z2737 117),Z7586,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z5260 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6266,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2760 53),Z7671,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3832,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1158,Z5429,Z1158,Z1158⟩,⟨(R Z2186 u74 74),Z6534,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u57 Z2921 57)⟩,⟨⟨Z619,Z4334,Z619,Z619⟩,⟨Z1346,(R (R Z5616 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2418,(R Z6873 u64 64),Z2418,Z2418⟩,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z840 65),Z4730,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5798,Z1553,Z1553⟩,⟨Z2623,Z7447,Z2623,Z2623⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3689,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),Z5290,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6330,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2810 53),Z7735,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3880,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1198,Z5471,Z1198,Z1198⟩,⟨(R u75 Z2230 75),Z6570,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u79 Z641 79),(R (R Z4438 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1394,(R (R Z5634 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2459,Z6980,Z2459,Z2459⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z895,(R (R Z5120 u32 32) u96 96),Z895,Z895⟩,⟨Z1659,Z5848,Z1659,Z1659⟩,⟨Z2669,(R Z7478 u64 64),Z2669,Z2669⟩,Z3418⟩⟩,⟨⟨⟨Z175,Z3739,Z175,Z175⟩,⟨Z1101,(R (R Z5343 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u102 Z2071 102),(R Z6398 u64 64),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2880 u64 64),Z7782,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4158,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1235,(R (R Z5516 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2281,Z6646,Z2281,Z2281⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u79 (R u75 Z737 75) 79),(R Z4530 u103 103),(R u79 (R u75 Z737 75) 79),(R u79 (R u75 Z737 75) 79)⟩,⟨Z1459,(R Z5717 u103 103),Z1459,Z1459⟩,⟨Z2500,(R Z7035 u64 64),Z2500,Z2500⟩,(R Z3233 u64 64)⟩,⟨⟨Z940,Z5165,Z940,Z940⟩,⟨(R (R Z1738 u2 2) u38 38),Z5998,(R (R Z1738 u2 2) u38 38),(R (R Z1738 u2 2) u38 38)⟩,⟨(R u124 Z2710 124),(R Z7538 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3793,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1124,Z5382,Z1124,Z1124⟩,⟨(R u121 Z2125 121),Z6466,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2902,Z7834,Z2902,Z2902⟩⟩,⟨⟨(R u79 (R u75 Z538 75) 79),Z4250,(R u79 (R u75 Z538 75) 79),(R u79 (R u75 Z538 75) 79)⟩,⟨(R u10 Z1291 10),(R (R (R Z5598 u32 32) u96 96) u103 103),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨(R u46 Z2349 46),(R Z6730 u64 64),(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z758,Z4602,Z758,Z758⟩,⟨Z1500,Z5757,Z1500,Z1500⟩,⟨Z2576,(R Z7387 u64 64),Z2576,Z2576⟩,Z3298⟩,⟨⟨Z970,Z5220,Z970,Z970⟩,⟨(R (R Z1815 u67 67) u100 100),Z6070,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u117 Z2741 117),Z7597,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z5264 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1951 102),Z6286,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7681 u64 64),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3839,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1163,(R (R Z5435 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2194,Z6542,Z2194,Z2194⟩,(R u57 Z2928 57)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4370 u32 32) u96 96),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1369,(R (R Z5620 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2430,Z6934,Z2430,Z2430⟩,(R u124 Z3096 124)⟩,⟨⟨(R u65 Z851 65),Z5071,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1571,Z5818,Z1571,Z1571⟩,⟨Z2645,Z7455,Z2645,Z2645⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3718,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z5296,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,(R Z6346 u64 64),Z1990,Z1990⟩,⟨(R u53 Z2820 53),Z7743,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3884,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1209,Z5486,Z1209,Z1209⟩,⟨Z2236,Z6594,Z2236,Z2236⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z692 78),(R (R Z4446 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1416 u32 32) u60 60),(R (R Z5639 u32 32) u96 96),(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R u46 Z2467 46),Z6992,(R u46 Z2467 46),(R u46 Z2467 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z903,(R (R Z5125 u32 32) u96 96),Z903,Z903⟩,⟨(R u65 Z1689 65),Z5903,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,Z7486,Z2679,Z2679⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3756,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1107,(R (R Z5347 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2083,Z6409,Z2083,Z2083⟩,⟨(R Z2884 u64 64),(R Z7795 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u10 Z456 10),Z4174,(R u10 Z456 10),(R u10 Z456 10)⟩,⟨(R u57 Z1248 57),(R Z5534 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z6664,Z2295,Z2295⟩,(R u121 Z2980 121)⟩,⟨⟨(R u79 Z741 79),Z4554,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1470,(R Z5726 u103 103),Z1470,Z1470⟩,⟨(R Z2504 u110 110),Z7330,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3243⟩,⟨⟨Z945,(R (R Z5195 u32 32) u96 96),Z945,Z945⟩,⟨(R u102 Z1755 102),Z6022,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u53 Z2725 53),(R Z7556 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3505⟩⟩,⟨⟨⟨(R u78 Z256 78),Z3800,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1128,Z5391,Z1128,Z1128⟩,⟨Z2136,Z6486,Z2136,Z2136⟩,⟨Z2906,(R Z7841 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),Z4275,(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,⟨Z1310,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1310,Z1310⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),Z6788,(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,(R u121 Z3038 121)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4626,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1518,Z5764,Z1518,Z1518⟩,⟨Z2585,(R Z7410 u64 64),Z2585,Z2585⟩,(R Z3314 u96 96)⟩,⟨⟨(R u4 Z980 4),Z5229,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z6090,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),(R Z7622 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3587,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R (R Z5239 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z6238,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z7641,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3809,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1137,Z5402,Z1137,Z1137⟩,⟨(R u10 Z2151 10),Z6498,(R u10 Z2151 10),(R u10 Z2151 10)⟩,Z2911⟩,⟨⟨(R u75 (R u68 Z580 68) 75),Z4291,(R u75 (R u68 Z580 68) 75),(R u75 (R u68 Z580 68) 75)⟩,⟨(R Z1335 u74 74),(R (R Z5608 u32 32) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2404,Z6833,Z2404,Z2404⟩,(R u124 Z3084 124)⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4670,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1535,Z5775,Z1535,Z1535⟩,⟨Z2606,Z7431,Z2606,Z2606⟩,Z3335⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3644,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u53 Z1036 53),Z5271,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u102 Z1966 102),Z6309,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7703,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3868,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R (R Z5441 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u75 Z2219 75),Z6557,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z633 78),Z4406,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u75 Z1377 75),(R (R Z5626 u32 32) u96 96),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u79 Z2443 79),Z6961,(R u79 Z2443 79),(R u79 Z2443 79)⟩,(R u124 Z3101 124)⟩,⟨⟨Z882,(R (R Z5102 u32 32) u96 96),Z882,Z882⟩,⟨Z1594,Z5833,Z1594,Z1594⟩,⟨Z2659,Z7465,Z2659,Z2659⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3726,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1087,(R (R Z5314 u32 32) u96 96),Z1087,Z1087⟩,⟨Z2030,Z6362,Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z7756,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4122,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1221,Z5508,Z1221,Z1221⟩,⟨(R Z2267 u60 60),Z6618,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z4463 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R u124 Z1429 124),(R (R Z5646 u32 32) u96 96),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2486,(R Z7015 u64 64),Z2486,Z2486⟩,(R Z3205 u110 110)⟩,⟨⟨Z914,(R Z5143 u103 103),Z914,Z914⟩,⟨Z1706,Z5974,Z1706,Z1706⟩,⟨Z2693,Z7495,Z2693,Z2693⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3778,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1115,(R Z5365 u103 103),Z1115,Z1115⟩,⟨(R u57 Z2102 57),Z6426,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2894,Z7806,Z2894,Z2894⟩⟩,⟨⟨(R (R u10 (R Z466 u2 2) 10) u14 14),(R (R Z4203 u32 32) u96 96),(R (R u10 (R Z466 u2 2) 10) u14 14),(R (R u10 (R Z466 u2 2) 10) u14 14)⟩,⟨(R u121 Z1274 121),Z5551,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2332,(R Z6686 u64 64),Z2332,Z2332⟩,(R u57 Z3011 57)⟩,⟨⟨(R u79 Z746 79),Z4570,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1476,(R Z5734 u103 103),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7351,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3259⟩,⟨⟨Z956,Z5202,Z956,Z956⟩,⟨Z1787,Z6046,Z1787,Z1787⟩,⟨(R u53 Z2734 53),Z7576,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R (R Z5243 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z6253,Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R Z7659 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3828,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1155,Z5417,Z1155,Z1155⟩,⟨(R Z2183 u110 110),Z6526,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z4318 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1339 u74 74),(R (R Z5612 u32 32) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2412,(R Z6847 u64 64),Z2412,Z2412⟩,(R u124 Z3089 124)⟩,⟨⟨(R u78 Z799 78),Z4694,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u78 Z1545 78),Z5792,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2610,Z7441,Z2610,Z2610⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3683,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),Z5283,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1973 102),Z6322,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2807 53),Z7721,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3876,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,(R Z5460 u103 103),Z1182,Z1182⟩,⟨(R u75 Z2224 75),(R Z6565 u64 64),(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u79 Z638 79),(R (R Z4430 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u75 Z1384 75),(R (R Z5631 u32 32) u96 96),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u46 Z2455 46),Z6972,(R u46 Z2455 46),(R u46 Z2455 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z891,(R (R Z5117 u32 32) u96 96),Z891,Z891⟩,⟨(R u79 Z1598 79),Z5843,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2665,Z7474,Z2665,Z2665⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3733,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1097,Z5338,Z1097,Z1097⟩,⟨Z2055,Z6378,Z2055,Z2055⟩,⟨(R Z2857 u103 103),(R Z7767 u64 64),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R (R Z4139 u32 32) u96 96),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R Z1232 u96 96),(R (R Z5513 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u124 Z2274 124),Z6630,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u79 Z734 79),(R Z4518 u103 103),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1441 u96 96),(R Z5708 u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2497,Z7024,Z2497,Z2497⟩,(R Z3209 u110 110)⟩,⟨⟨Z930,Z5152,Z930,Z930⟩,⟨(R (R Z1735 u2 2) u38 38),Z5989,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u124 Z2701 124),Z7512,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3787,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1121,Z5376,Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z6450,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2899,(R Z7826 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u79 (R u75 Z531 75) 79),Z4226,(R u79 (R u75 Z531 75) 79),(R u79 (R u75 Z531 75) 79)⟩,⟨(R u121 Z1280 121),Z5564,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2345 u110 110),(R Z6710 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u79 (R u75 Z750 75) 79),Z4590,(R u79 (R u75 Z750 75) 79),(R u79 (R u75 Z750 75) 79)⟩,⟨Z1497,(R Z5745 u103 103),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z967 u67 67),(R (R Z5209 u32 32) u96 96),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1805,Z6061,Z1805,Z1805⟩,⟨(R u117 Z2738 117),(R Z7587 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z5261 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6270,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2762 53),(R Z7672 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3833,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1160,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1160,Z1160⟩,⟨(R (R Z2187 u74 74) u110 110),Z6537,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4338,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1348,(R (R Z5617 u32 32) u96 96),Z1348,Z1348⟩,⟨(R Z2423 u15 15),(R Z6882 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z5060 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,Z5801,Z1564,Z1564⟩,⟨Z2634,Z7448,Z2634,Z2634⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3691,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),Z5291,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1982,Z6338,Z1982,Z1982⟩,⟨(R u53 Z2817 53),Z7738,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3881,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),Z5472,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2232,Z6578,Z2232,Z2232⟩,(R u121 Z2941 121)⟩,⟨⟨(R u78 Z680 78),(R (R Z4439 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1396,(R (R Z5636 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2461,(R Z6981 u64 64),Z2461,Z2461⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z897,(R (R Z5121 u32 32) u96 96),Z897,Z897⟩,⟨(R u1 Z1663 1),Z5855,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,Z7480,Z2670,Z2670⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3745,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1102,(R (R Z5344 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u102 Z2072 102),(R Z6400 u64 64),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2881 u64 64),(R Z7786 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4162,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u57 Z1239 57),(R (R Z5517 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2284 124),(R Z6650 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u79 (R u75 Z738 75) 79),(R Z4534 u103 103),(R u79 (R u75 Z738 75) 79),(R u79 (R u75 Z738 75) 79)⟩,⟨Z1461,(R Z5721 u103 103),Z1461,Z1461⟩,⟨(R Z2501 u110 110),(R Z7036 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩,(R Z3234 u64 64)⟩,⟨⟨Z941,Z5170,Z941,Z941⟩,⟨(R u102 Z1743 102),Z6002,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2715 u100 100),(R Z7551 u64 64),(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z3500⟩⟩,⟨⟨⟨(R (R (R Z250 u2 2) u14 14) u38 38),Z3794,(R (R (R Z250 u2 2) u14 14) u38 38),(R (R (R Z250 u2 2) u14 14) u38 38)⟩,⟨Z1125,Z5383,Z1125,Z1125⟩,⟨(R u121 Z2126 121),Z6470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2903,Z7835,Z2903,Z2903⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4258,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u10 Z1300 10),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R u46 Z2351 46),Z6781,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4614,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1505,Z5759,Z1505,Z1505⟩,⟨Z2581,(R Z7397 u64 64),Z2581,Z2581⟩,(R u124 Z3301 124)⟩,⟨⟨(R u4 Z973 4),(R (R Z5222 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6074,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u117 Z2742 117),Z7603,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R Z5266 u103 103),Z1018,Z1018⟩,⟨(R u102 Z1954 102),Z6294,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2783 117),Z7685,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z330 u67 67) u103 103),Z3841,(R (R Z330 u67 67) u103 103),(R (R Z330 u67 67) u103 103)⟩,⟨Z1164,(R (R Z5436 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2210,Z6545,Z2210,Z2210⟩,(R u57 Z2929 57)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4382,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u75 Z1370 75),(R (R Z5621 u32 32) u96 96),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u79 Z2431 79),Z6940,(R u79 Z2431 79),(R u79 Z2431 79)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u65 Z854 65),(R (R Z5075 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1590,Z5819,Z1590,Z1590⟩,⟨Z2646,Z7456,Z2646,Z2646⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),Z5297,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,(R Z6348 u64 64),Z1995,Z1995⟩,⟨(R u53 Z2821 53),(R Z7747 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3885,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1211,Z5492,Z1211,Z1211⟩,⟨Z2242,(R Z6597 u64 64),Z2242,Z2242⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R Z4450 u32 32) u96 96),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5641 u32 32) u96 96),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u46 Z2469 46),(R Z7000 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3158⟩,⟨⟨Z905,(R (R Z5126 u32 32) u96 96),Z905,Z905⟩,⟨(R u65 Z1694 65),Z5914,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2689,(R Z7487 u64 64),Z2689,Z2689⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3762,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1108,(R (R Z5348 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6410,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2885 u64 64),(R Z7796 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R u10 (R Z461 u2 2) 10) u14 14),Z4190,(R (R u10 (R Z461 u2 2) 10) u14 14),(R (R u10 (R Z461 u2 2) 10) u14 14)⟩,⟨(R u121 Z1265 121),(R Z5536 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2299 46),Z6666,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u79 (R u75 Z742 75) 79),Z4558,(R u79 (R u75 Z742 75) 79),(R u79 (R u75 Z742 75) 79)⟩,⟨Z1471,(R Z5728 u103 103),Z1471,Z1471⟩,⟨(R Z2506 u110 110),(R Z7331 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3244⟩,⟨⟨Z948,(R Z5197 u103 103),Z948,Z948⟩,⟨(R Z1762 u100 100),(R Z6026 u64 64),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u53 Z2726 53),(R Z7565 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3506⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3801,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1129,Z5396,Z1129,Z1129⟩,⟨(R u46 Z2137 46),(R Z6490 u64 64),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2907,(R Z7842 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z563 4),Z4278,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1315,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1315,Z1315⟩,⟨(R u46 (R (R Z2374 u14 14) u38 38) 46),Z6790,(R u46 (R (R Z2374 u14 14) u38 38) 46),(R u46 (R (R Z2374 u14 14) u38 38) 46)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4642,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1531,Z5768,Z1531,Z1531⟩,⟨Z2599,(R Z7422 u64 64),Z2599,Z2599⟩,Z3317⟩,⟨⟨(R u4 Z982 4),Z5233,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z6094,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z7626 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),(R (R Z5240 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z6242,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R Z7642 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u102 Z270 102),Z3823,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1146,Z5404,Z1146,Z1146⟩,⟨(R u46 (R u10 Z2154 10) 46),Z6502,(R u46 (R u10 Z2154 10) 46),(R u46 (R u10 Z2154 10) 46)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u75 (R u68 Z581 68) 75),Z4298,(R u75 (R u68 Z581 68) 75),(R u75 (R u68 Z581 68) 75)⟩,⟨Z1336,(R (R Z5609 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2406,Z6834,Z2406,Z2406⟩,(R u124 Z3085 124)⟩,⟨⟨(R u79 Z791 79),Z4674,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u78 Z1536 78),Z5781,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2607,(R Z7433 u64 64),Z2607,Z2607⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3647,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),Z5272,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1969 102),Z6310,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2788 117),(R Z7704 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3873,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,(R (R Z5442 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2220,Z6560,Z2220,Z2220⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z634 78),Z4414,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1378,(R (R Z5627 u32 32) u96 96),Z1378,Z1378⟩,⟨(R u79 Z2446 79),Z6964,(R u79 Z2446 79),(R u79 Z2446 79)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z885 u2 2),Z5111,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u79 Z1595 79),Z5837,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2660,Z7468,Z2660,Z2660⟩,Z3388⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3727,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,Z5317,Z1088,Z1088⟩,⟨Z2038,Z6366,Z2038,Z2038⟩,⟨(R u117 Z2843 117),(R Z7758 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4126,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1224,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1224,Z1224⟩,⟨(R Z2268 u60 60),Z6622,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z4466 u32 32) u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u124 Z1430 124),(R (R Z5648 u32 32) u96 96),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2488,Z7016,Z2488,Z2488⟩,Z3206⟩,⟨⟨Z915,(R Z5146 u103 103),Z915,Z915⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u124 Z2694 124),(R Z7500 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3486⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3780,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1116,(R Z5368 u103 103),Z1116,Z1116⟩,⟨(R u121 Z2112 121),Z6430,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2895,(R Z7816 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u79 (R u75 Z525 75) 79),(R Z4210 u103 103),(R u79 (R u75 Z525 75) 79),(R u79 (R u75 Z525 75) 79)⟩,⟨(R u121 Z1276 121),Z5552,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,(R Z6688 u64 64),Z2334,Z2334⟩,(R u57 Z3012 57)⟩,⟨⟨(R u79 Z747 79),Z4574,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1479,(R Z5736 u103 103),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7352 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3260⟩,⟨⟨Z961,Z5203,Z961,Z961⟩,⟨Z1788,Z6050,Z1788,Z1788⟩,⟨(R u53 Z2735 53),(R Z7577 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3595,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u68 Z1006 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z6254,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2757 53),(R Z7666 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3829,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1156,(R (R Z5418 u32 32) u96 96),Z1156,Z1156⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6532 u64 64),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,(R u57 Z2919 57)⟩,⟨⟨Z599,(R (R Z4319 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1340 u74 74),(R (R Z5613 u32 32) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2413,(R Z6855 u64 64),Z2413,Z2413⟩,(R u124 Z3090 124)⟩,⟨⟨(R u1 Z814 1),Z4706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1546 78),Z5794,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2611,Z7442,Z2611,Z2611⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),Z5285,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6326,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2808 53),(R Z7732 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3877,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1186,(R Z5462 u103 103),Z1186,Z1186⟩,⟨(R u75 Z2225 75),(R Z6566 u64 64),(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z639 79),(R (R Z4431 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u75 Z1387 75),(R (R Z5632 u32 32) u96 96),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u46 Z2456 46),Z6973,(R u46 Z2456 46),(R u46 Z2456 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z892,(R (R Z5118 u32 32) u96 96),Z892,Z892⟩,⟨(R u79 Z1599 79),Z5845,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2666,Z7476,Z2666,Z2666⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3735,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1098,Z1098⟩,⟨(R Z2056 u38 38),Z6382,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2859,(R Z7768 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z405 1),Z4150,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1233 u96 96),(R (R Z5514 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u124 Z2278 124),Z6634,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u79 Z735 79),(R Z4522 u103 103),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1447,(R Z5713 u103 103),Z1447,Z1447⟩,⟨Z2498,(R Z7026 u64 64),Z2498,Z2498⟩,Z3211⟩,⟨⟨Z935,Z5153,Z935,Z935⟩,⟨(R Z1736 u2 2),Z5990,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u124 Z2703 124),(R Z7521 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3493⟩⟩,⟨⟨⟨Z225,Z3789,Z225,Z225⟩,⟨Z1122,Z5377,Z1122,Z1122⟩,⟨(R u121 Z2121 121),Z6453,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2900,(R Z7831 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u79 (R u75 Z532 75) 79),Z4230,(R u79 (R u75 Z532 75) 79),(R u79 (R u75 Z532 75) 79)⟩,⟨Z1282,Z5571,Z1282,Z1282⟩,⟨(R Z2346 u110 110),(R Z6712 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u79 Z751 79),Z4594,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1498,(R Z5748 u103 103),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7371,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z968 u67 67),Z5212,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6062,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u117 Z2739 117),Z7588,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R Z5262 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),Z6274,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2780 117),Z7675,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z310,Z3835,Z310,Z310⟩,⟨Z1161,(R (R Z5433 u32 32) u96 96),Z1161,Z1161⟩,⟨(R (R Z2188 u74 74) u110 110),Z6538,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4342,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1363,(R (R Z5618 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2426 u15 15),(R Z6883 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z845 65),Z5063,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1566,Z5809,Z1566,Z1566⟩,⟨Z2635,Z7450,Z2635,Z2635⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3692,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),Z5292,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z6340,Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z7739,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3882,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1207 u32 32),Z5476,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u75 Z2233 75),Z6590,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z681 78),(R (R Z4442 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1397,(R (R Z5637 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2463,Z6990,Z2463,Z2463⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z899,(R (R Z5122 u32 32) u96 96),Z899,Z899⟩,⟨(R u1 Z1668 1),Z5868,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2672,Z7481,Z2672,Z2672⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3749,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1103,(R (R Z5345 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2076,Z6402,Z2076,Z2076⟩,⟨Z2882,Z7788,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z430 65),Z4166,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z5519 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2287 124),(R Z6652 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u79 Z739 79),(R Z4538 u103 103),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1464,(R Z5724 u103 103),Z1464,Z1464⟩,⟨(R Z2502 u110 110),Z7301,(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R Z3235 u64 64)⟩,⟨⟨Z942,Z5176,Z942,Z942⟩,⟨(R u102 Z1744 102),Z6006,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2721 53),Z7554,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3501⟩⟩,⟨⟨⟨(R (R (R Z253 u2 2) u14 14) u38 38),Z3795,(R (R (R Z253 u2 2) u14 14) u38 38),(R (R (R Z253 u2 2) u14 14) u38 38)⟩,⟨Z1126,Z5389,Z1126,Z1126⟩,⟨(R u121 Z2128 121),Z6474,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2904,(R Z7836 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),(R (R Z4262 u32 32) u96 96),(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨(R u10 Z1302 10),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R u46 Z2354 46),Z6782,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4618,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1507,Z5762,Z1507,Z1507⟩,⟨Z2582,Z7405,Z2582,Z2582⟩,(R u124 Z3302 124)⟩,⟨⟨(R u4 Z976 4),Z5225,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6078,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u117 Z2743 117),(R Z7604 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5267 u103 103),Z1023,Z1023⟩,⟨(R u102 Z1957 102),Z6298,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2784 117),(R Z7686 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨Z1165,(R (R Z5437 u32 32) u96 96),Z1165,Z1165⟩,⟨(R Z2212 u11 11),Z6546,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4390,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1372,(R (R Z5623 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u79 Z2434 79),Z6941,(R u79 Z2434 79),(R u79 Z2434 79)⟩,(R u124 Z3098 124)⟩,⟨⟨Z859,(R Z5077 u103 103),Z859,Z859⟩,⟨(R u79 Z1591 79),Z5821,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2648,Z7458,Z2648,Z2648⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3721,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1070,Z5301,Z1070,Z1070⟩,⟨Z1998,Z6350,Z1998,Z1998⟩,⟨(R u53 Z2822 53),Z7751,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3886,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1212,Z5493,Z1212,Z1212⟩,⟨Z2243,Z6602,Z2243,Z2243⟩,Z2946⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R Z4451 u32 32) u96 96),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5642 u32 32) u96 96),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2472,Z7007,Z2472,Z2472⟩,(R Z3180 u64 64)⟩,⟨⟨Z908,(R Z5138 u103 103),Z908,Z908⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2690 u60 60),(R Z7488 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3763,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1110,(R (R Z5350 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u57 Z2089 57),Z6414,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2890,Z7797,Z2890,Z2890⟩⟩,⟨⟨(R (R u10 (R Z462 u2 2) 10) u14 14),Z4194,(R (R u10 (R Z462 u2 2) 10) u14 14),(R (R u10 (R Z462 u2 2) 10) u14 14)⟩,⟨(R u121 Z1268 121),(R Z5538 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2304 46),(R Z6670 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u79 (R u75 Z743 75) 79),Z4562,(R u79 (R u75 Z743 75) 79),(R u79 (R u75 Z743 75) 79)⟩,⟨Z1472,(R Z5730 u103 103),Z1472,Z1472⟩,⟨Z2507,Z7334,Z2507,Z2507⟩,Z3246⟩,⟨⟨Z950,Z5198,Z950,Z950⟩,⟨Z1765,(R Z6028 u64 64),Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R Z7566 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3527⟩⟩,⟨⟨⟨(R u102 (R u78 Z263 78) 102),Z3803,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1132,Z5398,Z1132,Z1132⟩,⟨(R u10 Z2145 10),(R Z6492 u64 64),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z2908,(R Z7847 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z564 4),Z4282,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1316,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1316,Z1316⟩,⟨Z2401,(R Z6792 u64 64),Z2401,Z2401⟩,(R u121 Z3040 121)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4646,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1532 78),Z5769,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2601,Z7425,Z2601,Z2601⟩,Z3319⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R Z6098 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R Z7631 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R (R Z5241 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z6246,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z7643,Z2753,Z2753⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3826,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1151,Z5406,Z1151,Z1151⟩,⟨Z2164,Z6506,Z2164,Z2164⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z589 68),Z4310,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1337 u74 74),(R (R Z5610 u32 32) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2407,Z6837,Z2407,Z2407⟩,(R u124 Z3086 124)⟩,⟨⟨(R u79 Z793 79),Z4678,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u78 Z1543 78),Z5784,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2608,Z7438,Z2608,Z2608⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3649,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),Z5275,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6313,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z7717 u64 64),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3874,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,(R Z5454 u103 103),Z1180,Z1180⟩,⟨(R u75 Z2222 75),Z6561,(R u75 Z2222 75),(R u75 Z2222 75)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z635 78),Z4418,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u75 Z1379 75),(R (R Z5628 u32 32) u96 96),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R Z2448 u103 103),Z6969,(R Z2448 u103 103),(R Z2448 u103 103)⟩,(R u124 Z3103 124)⟩,⟨⟨(R Z887 u2 2),Z5113,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u79 Z1596 79),Z5839,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2661,Z7471,Z2661,Z2661⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3729,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1090,(R (R Z5327 u32 32) u96 96),Z1090,Z1090⟩,⟨(R Z2052 u38 38),Z6370,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2845 117),Z7760,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z384,Z4134,Z384,Z384⟩,⟨(R Z1229 u96 96),(R (R Z5511 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2269,(R Z6626 u64 64),Z2269,Z2269⟩,(R u57 Z2955 57)⟩,⟨⟨(R u79 (R u75 Z732 75) 79),(R (R Z4467 u32 32) u96 96),(R u79 (R u75 Z732 75) 79),(R u79 (R u75 Z732 75) 79)⟩,⟨(R u124 Z1435 124),(R (R Z5649 u32 32) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2489,(R Z7021 u64 64),Z2489,Z2489⟩,(R Z3207 u110 110)⟩,⟨⟨Z916,Z5149,Z916,Z916⟩,⟨Z1726,Z5982,Z1726,Z1726⟩,⟨(R u124 Z2697 124),Z7503,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3784,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1117,(R Z5371 u103 103),Z1117,Z1117⟩,⟨(R u121 Z2115 121),Z6442,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2896,Z7821,Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u75 Z526 75) 79),Z4214,(R u79 (R u75 Z526 75) 79),(R u79 (R u75 Z526 75) 79)⟩,⟨(R u121 Z1277 121),Z5557,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2342 u110 110),(R Z6706 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u79 (R u75 Z748 75) 79),Z4582,(R u79 (R u75 Z748 75) 79),(R u79 (R u75 Z748 75) 79)⟩,⟨Z1495,(R Z5737 u103 103),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7361 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3261⟩,⟨⟨(R Z964 u67 67),Z5204,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1789,Z6054,Z1789,Z1789⟩,⟨(R u53 Z2736 53),Z7579,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6262,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2758 53),Z7670,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z304,Z3830,Z304,Z304⟩,⟨Z1157,Z5424,Z1157,Z1157⟩,⟨(R (R Z2185 u74 74) u110 110),Z6533,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,(R u57 Z2920 57)⟩,⟨⟨Z618,(R Z4326 u103 103),Z618,Z618⟩,⟨Z1341,(R (R Z5615 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2415,Z6869,Z2415,Z2415⟩,(R u124 Z3091 124)⟩,⟨⟨Z833,Z4718,Z833,Z833⟩,⟨(R Z1548 u96 96),Z5795,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2613,(R Z7443 u64 64),Z2613,Z2613⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3686,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),Z5287,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6328,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2809 53),Z7734,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3879,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1195,Z5469,Z1195,Z1195⟩,⟨Z2226,(R Z6568 u64 64),Z2226,Z2226⟩,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z640 79),(R (R Z4434 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1389,(R (R Z5633 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u46 Z2458 46),Z6976,(R u46 Z2458 46),(R u46 Z2458 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z894,(R (R Z5119 u32 32) u96 96),Z894,Z894⟩,⟨(R Z1601 u96 96),Z5846,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2667,Z7477,Z2667,Z2667⟩,Z3417⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u67 67) 68) u100 100),Z3738,(R (R u68 (R Z174 u67 67) 68) u100 100),(R (R u68 (R Z174 u67 67) 68) u100 100)⟩,⟨Z1100,(R (R Z5342 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u102 Z2070 102),Z6394,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2878,(R Z7781 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4154,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1234 u96 96),(R (R Z5515 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u124 Z2280 124),Z6642,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨(R u79 (R u75 Z736 75) 79),(R Z4526 u103 103),(R u79 (R u75 Z736 75) 79),(R u79 (R u75 Z736 75) 79)⟩,⟨Z1450,(R Z5715 u103 103),Z1450,Z1450⟩,⟨Z2499,(R Z7030 u64 64),Z2499,Z2499⟩,(R Z3232 u64 64)⟩,⟨⟨Z938,Z5155,Z938,Z938⟩,⟨(R (R Z1737 u2 2) u38 38),Z5994,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u124 Z2707 124),(R Z7530 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3495⟩⟩,⟨⟨⟨Z228,Z3791,Z228,Z228⟩,⟨Z1123,Z5378,Z1123,Z1123⟩,⟨(R u121 Z2123 121),Z6462,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2901,(R Z7832 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u75 Z535 75),Z4238,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1288,Z5586,Z1288,Z1288⟩,⟨Z2347,Z6719,Z2347,Z2347⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u79 Z755 79),Z4598,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1499,(R Z5749 u103 103),Z1499,Z1499⟩,⟨Z2560,Z7386,Z2560,Z2560⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z969 u67 67),Z5215,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6066,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u117 Z2740 117),(R Z7596 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z5263 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),Z6282,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2781 117),(R Z7677 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3837,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1162,(R (R Z5434 u32 32) u96 96),Z1162,Z1162⟩,⟨Z2189,Z6541,Z2189,Z2189⟩,(R u57 Z2927 57)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4362,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1368,(R (R Z5619 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2428,Z6926,Z2428,Z2428⟩,(R u124 Z3095 124)⟩,⟨⟨(R u65 Z849 65),Z5069,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,Z5813,Z1568,Z1568⟩,⟨Z2639,(R Z7452 u64 64),Z2639,Z2639⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3696,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),Z5293,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1986,Z6342,Z1986,Z1986⟩,⟨(R u53 Z2819 53),(R Z7740 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3883,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1208 u32 32),Z5484,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u75 Z2235 75),Z6592,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z686 78),(R (R Z4443 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1415 u32 32),(R (R Z5638 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2465 46),(R Z6991 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z901,(R (R Z5123 u32 32) u96 96),Z901,Z901⟩,⟨(R u1 Z1677 1),Z5899,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2678,(R Z7482 u64 64),Z2678,Z2678⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3750,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1104,(R (R Z5346 u32 32) u96 96),Z1104,Z1104⟩,⟨(R (R Z2081 u100 100) u103 103),Z6406,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R Z2883 u64 64),(R Z7790 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4170,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R (R Z5520 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2290 u100 100),Z6662,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u79 Z740 79),(R Z4550 u103 103),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1469,(R Z5725 u103 103),Z1469,Z1469⟩,⟨(R Z2503 u110 110),Z7304,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3237⟩,⟨⟨Z943,Z5179,Z943,Z943⟩,⟨Z1746,Z6018,Z1746,Z1746⟩,⟨(R u53 Z2724 53),Z7555,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3503⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u14 14) u38 38),Z3799,(R (R (R Z254 u2 2) u14 14) u38 38),(R (R (R Z254 u2 2) u14 14) u38 38)⟩,⟨Z1127,Z5390,Z1127,Z1127⟩,⟨Z2131,Z6482,Z2131,Z2131⟩,⟨Z2905,Z7840,Z2905,Z2905⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),Z4274,(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨(R u10 Z1305 10),(R (R (R Z5601 u32 32) u96 96) u103 103),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R u46 Z2360 46),Z6787,(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4622,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1509,Z5763,Z1509,Z1509⟩,⟨Z2583,Z7408,Z2583,Z2583⟩,(R u124 Z3307 124)⟩,⟨⟨(R u4 Z978 4),Z5228,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z6082,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R Z7617 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),Z5269,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1962 102),Z6302,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7687 u64 64),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R (R Z5438 u32 32) u96 96),Z1176,Z1176⟩,⟨(R Z2215 u11 11),Z6549,(R Z2215 u11 11),(R Z2215 u11 11)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z631 78),Z4394,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u75 Z1373 75),(R (R Z5624 u32 32) u96 96),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u79 Z2437 79),(R Z6945 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,(R u124 Z3099 124)⟩,⟨⟨Z864,Z5084,Z864,Z864⟩,⟨Z1592,Z5822,Z1592,Z1592⟩,⟨Z2649,(R Z7460 u64 64),Z2649,Z2649⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3722,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,Z5305,Z1076,Z1076⟩,⟨Z2001,Z6358,Z2001,Z2001⟩,⟨(R u117 Z2833 117),(R Z7753 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3907,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1215,Z5501,Z1215,Z1215⟩,⟨Z2249,Z6606,Z2249,Z2249⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R Z4454 u32 32) u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1422,(R (R Z5643 u32 32) u96 96),Z1422,Z1422⟩,⟨(R Z2479 u64 64),(R Z7008 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3197⟩,⟨⟨Z911,(R Z5140 u103 103),Z911,Z911⟩,⟨(R u65 Z1700 65),Z5966,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u60 60),Z7489,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3775,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1113,(R (R Z5351 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u57 Z2095 57),Z6418,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2891,Z7801,Z2891,Z2891⟩⟩,⟨⟨(R u10 (R Z464 u2 2) 10),Z4198,(R u10 (R Z464 u2 2) 10),(R u10 (R Z464 u2 2) 10)⟩,⟨(R u121 Z1270 121),(R Z5540 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2313,(R Z6672 u64 64),Z2313,Z2313⟩,Z2999⟩,⟨⟨(R u79 (R u75 Z744 75) 79),Z4566,(R u79 (R u75 Z744 75) 79),(R u79 (R u75 Z744 75) 79)⟩,⟨Z1473,(R Z5731 u103 103),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7342 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3247⟩,⟨⟨Z952,Z5200,Z952,Z952⟩,⟨Z1773,Z6038,Z1773,Z1773⟩,⟨(R u53 Z2729 53),Z7567,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3528⟩⟩,⟨⟨⟨(R u102 Z264 102),Z3805,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1134,Z5399,Z1134,Z1134⟩,⟨(R u46 Z2147 46),Z6493,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2909,(R Z7852 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z566 4),Z4286,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1319,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1319,Z1319⟩,⟨Z2402,Z6820,Z2402,Z2402⟩,(R u121 Z3041 121)⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4650,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1533,Z5772,Z1533,Z1533⟩,⟨Z2602,Z7427,Z2602,Z2602⟩,Z3323⟩,⟨⟨(R u4 Z986 4),(R (R Z5237 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),(R Z6100 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),(R Z7632 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31323 ok31323)
