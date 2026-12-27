import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s33621 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 6494001599448057430048) (lf 90117)) (node (lf 11745468587) (lf 119855828107354) (lf 11745468587) (lf 11745468587)) (node (lf 14966988999) (lf 126451891093558) (lf 14966988999) (lf 14966988999)) (node (lf 109412288176133264657432618) (lf 138003205521468) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1384601) (lf 3359083) (lf 1044925280483246116) (lf 1384601)) (node (lf 11216124826914795094032) (lf 112161863598126) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106587207) (lf 1144034160576233562) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419363505) (lf 7231844329804901122060) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403111059) (lf 15033491552) (lf 7969930289725995352120) (lf 10403111059)) (node (lf 4094124077) (lf 16912449636) (lf 4094124077) (lf 4094124077)) (node (lf 68725987057741) (lf 124806918242324) (lf 68725987057741) (lf 68725987057741)) (node (lf 66527500640313) (lf 8191345238716696985614) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15100813465) (lf 8926298166) (lf 15100813465) (lf 15100813465)) (node (lf 5973286983) (lf 1008901980485500974) (lf 5973286983) (lf 5973286983)) (node (lf 9445746397716005191840) (lf 140752723378208) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211529) (lf 999917870841004052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3375437) (lf 8560118000500578123808) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 126452763508836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978770662473870) (lf 1008908577824047162) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941613) (lf 1022425980218163268) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3408249) (lf 1153022670817132582) (lf 11476885643)) (node (lf 483379) (lf 15435874358) (lf 483379) (lf 483379)) (node (lf 135804250415255) (lf 139646433427556) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818464106941382832) (lf 1153025967607234572) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117657878806662) (lf 17046683653) (lf 140750642249788) (lf 117657878806662)) (node (lf 12819308705) (lf 9297942734051098345516) (lf 12819308705) (lf 12819308705)) (node (lf 16980386013) (lf 1022413882503069718) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 828750296124751892) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274378863047984037892) (lf 102263507845178) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 8265123225404600696878) (lf 15638077641) (lf 15638077641)) (node (lf 57731273252903) (lf 1022418281623388198) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178773) (lf 7969714098252183502870) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3342681) (lf 7305793446681575456800) (lf 1155205)) (node (lf 1433647) (lf 1135033558861054054) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 1080976068271964236) (lf 16174948553) (lf 16174948553)) (node (lf 15906480301) (lf 140751447810128) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961448974183116652550) (lf 3441023) (lf 855780690384879664) (lf 9961448974183116652550)) (node (lf 31339772796967) (lf 119860458373196) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210438467608) (lf 1022418279878557708) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023651) (lf 6051252710184853962766) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 1080958477495304236) (lf 1153030369009254462) (lf 14563942553)) (node (lf 5033746499) (lf 9371864818334892130348) (lf 5033746499) (lf 5033746499)) (node (lf 17114587355) (lf 1022425977399590938) (lf 17114587355) (lf 17114587355)) (node (lf 115457101795695841518534718) (lf 792724797103849492) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1035920284480454790) (lf 112158239719429) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 9372026949020989390894) (lf 1679437) (lf 1679437)) (node (lf 57731273498697) (lf 138000520937520) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244321) (lf 8117396137233185439766) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3375461) (lf 1153043561135718432) (lf 598033)) (node (lf 105015240155279) (lf 1144052852877934716) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 9298194958719975735382) (lf 14698602707) (lf 14698602707)) (node (lf 2089199) (lf 5903597691702104670220) (lf 2089199) (lf 2089199))) (node (node (lf 10805715087) (lf 1105974) (lf 1153035865627951152) (lf 10805715087)) (node (lf 12416516248) (lf 123159932829786) (lf 12416516248) (lf 12416516248)) (node (lf 104576584825608357357961242) (lf 1022413881966198798) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 958565) (lf 8117360104038119899150) (lf 958565) (lf 958565))) (node (node (lf 14832378011) (lf 1035923580733145134) (lf 1153049061244076102) (lf 14832378011)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600452128) (lf 87967574491168) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249067249) (lf 114354578489364) (lf 17249067249) (lf 17249067249))) (node (node (lf 12416524455) (lf 1080981567239487574) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323589) (lf 1035945568885194806) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957033582760) (lf 1022435875017654328) (lf 131957033582760) (lf 131957033582760)) (node (lf 3211569) (lf 738675005310926874) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155655) (lf 3424579) (lf 8560036935707285307424) (lf 155655)) (node (lf 12550791339) (lf 1144034161180262490) (lf 12550791339) (lf 12550791339)) (node (lf 14966988943) (lf 139646433427510) (lf 14966988943) (lf 14966988943)) (node (lf 1941707) (lf 127550328954940) (lf 1941707) (lf 1941707))) (node (node (lf 1138699) (lf 3375473) (lf 8560226089090658467876) (lf 1138699)) (node (lf 132503030849709) (lf 11677761582) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 1135030259721994336) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 6789140486433576091660) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 15436144742) (lf 8191327247407931654200) (lf 14161240211)) (node (lf 1423205656064114732) (lf 138553901154406) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101305051) (lf 124807723646996) (lf 15101305051) (lf 15101305051)) (node (lf 113643491687329514818043960) (lf 828744798566531092) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2617548835) (lf 8926462006) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 1144009971319881774) (lf 7047028805) (lf 7047028805)) (node (lf 827491) (lf 1022418281489170468) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 1044957166320730132) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3211601) (lf 972865486348320800) (lf 1204363)) (node (lf 97318390292621) (lf 131948912345095) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395921) (lf 1144016568390025274) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194605) (lf 1022431477910601798) (lf 7584194605) (lf 7584194605))) (node (node (lf 42334217707533) (lf 3187075) (lf 1153025969352065062) (lf 42334217707533)) (node (lf 12550824083) (lf 17046683702) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 1144040757646000230) (lf 135804116066455) (lf 135804116066455)) (node (lf 958515) (lf 1153040261258608652) (lf 958515) (lf 958515))) (node (node (lf 3825410071) (lf 783720902088310828) (lf 999913472794427452) (lf 3825410071)) (node (lf 17248542881) (lf 94566053494828) (lf 17248542881) (lf 17248542881)) (node (lf 16980353229) (lf 1022425977131155478) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 936836688792256532) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 94569275629700) (lf 963882479503720524) (lf 94569275629700) (lf 94569275629700)) (node (lf 5167996995) (lf 9298167915131978907694) (lf 5167996995) (lf 5167996995)) (node (lf 131407277777063) (lf 1022424878693253158) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293461) (lf 738672806287671318) (lf 3293461) (lf 3293461)))) (node (node (node (lf 122887) (lf 3473755) (lf 1153030366995988512) (lf 122887)) (node (lf 34637904994343) (lf 1144040757645852679) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353741) (lf 1035940072535146572) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523751535) (lf 1022439175700070488) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 95666437472263) (lf 972874282441343024) (lf 1187857)) (node (lf 31339772698647) (lf 131955086458956) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 1022431474018287628) (lf 14564384969) (lf 14564384969)) (node (lf 2056403) (lf 7674566188674247294990) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707979) (lf 1135001672419213317) (lf 8191327250706466537534) (lf 50031738707979)) (node (lf 13624729795) (lf 8855401020266358947884) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051161) (lf 1130522264061280282) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358887615) (lf 828759092217905172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2751782949) (lf 1135019264605519877) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 1008908577555300406) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500755017) (lf 1022435874480783408) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162407) (lf 7674701301061115166742) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3506533) (lf 792723698397610020) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 112161729380396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836819) (lf 9372081014206750490710) (lf 14832836819) (lf 14832836819)) (node (lf 62129856913457) (lf 720652908340871180) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456909) (lf 12483354682) (lf 1153049059767681072) (lf 11879456909)) (node (lf 94905178124558541550665754) (lf 14630715482) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350171) (lf 1022431474152505358) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147495) (lf 7674674275065304383502) (lf 8121147495) (lf 8121147495))) (node (node (lf 120957017735308) (lf 1135002772535476270) (lf 8191345275000580702288) (lf 120957017735308)) (node (lf 12027736550504451858438) (lf 1144008871808630828) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 141302345490649) (lf 1130511269347491872) (lf 141302345490649) (lf 141302345490649)) (node (lf 17249050849) (lf 127550328635412) (lf 17249050849) (lf 17249050849))) (node (node (lf 15637749925) (lf 1135024762768031830) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629957) (lf 1008926169741606966) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957033337000) (lf 1044959920468590648) (lf 131957033337000) (lf 131957033337000)) (node (lf 3424565) (lf 1153018271965249562) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3260741) (lf 7674638256163890004000) (lf 548875)) (node (lf 6862972516324592599178) (lf 1035951068658057312) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845511) (lf 9371864826031473524794) (lf 16040845511) (lf 16040845511)) (node (lf 1958091) (lf 17181925436) (lf 1958091) (lf 1958091))) (node (node (lf 5033287691) (lf 3482023) (lf 792724797909237798) (lf 5033287691)) (node (lf 11879686313) (lf 138550143057966) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151126) (lf 9372026976508780085344) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419314385) (lf 6789194529629104635916) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 47832447000599) (lf 16107233392) (lf 8560289150480558047288) (lf 47832447000599)) (node (lf 69823216705583) (lf 139654083887216) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810651) (lf 124809065988116) (lf 1810651) (lf 1810651)) (node (lf 1007675) (lf 972859988789870612) (lf 1007675) (lf 1007675))) (node (node (lf 12013838499) (lf 139647037456438) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 8043699246124900122670) (lf 13490512069) (lf 13490512069)) (node (lf 1892579) (lf 1022424878559035428) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 8559982887014198624278) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3359063) (lf 7231979448788838760480) (lf 1597587)) (node (lf 130304007577741) (lf 138547525812324) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473473078755400) (lf 9372080998813587701818) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8389501005) (lf 1044959921408114758) (lf 8389501005) (lf 8389501005))) (node (node (lf 11610988683) (lf 3416479) (lf 1153042462026727462) (lf 11610988683)) (node (lf 4094107685) (lf 123157785346106) (lf 4094107685) (lf 4094107685)) (node (lf 9076770979996205891734) (lf 1022395190134030348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 679987) (lf 882783596853755918) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 918828891043889196) (lf 999917870841004092) (lf 5972893717)) (node (lf 17248428193) (lf 837764096744439852) (lf 17248428193) (lf 17248428193)) (node (lf 69825498701911) (lf 1022438071759241238) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609606975708) (lf 140748226035732) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 56628540203047) (lf 1008918475777507404) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 95665565499438) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394310) (lf 1022439172344627238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227927) (lf 7674593214670058078230) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1171591) (lf 3342685) (lf 8560226086891635212320) (lf 1171591)) (node (lf 91277957943850287122169894) (lf 1144046255673950320) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 1135019264605880396) (lf 6107619411) (lf 6107619411)) (node (lf 8523735087) (lf 1130525567025397852) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 126452897726469) (lf 140749300006960) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 119861129461846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 1022439170599796748) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1728691) (lf 6493992582353198022670) (lf 1728691) (lf 1728691))) (node (node (lf 1270064576834265098) (lf 837765197128482862) (lf 1153043563148984382) (lf 1270064576834265098)) (node (lf 55530505183301) (lf 8265123224305089069100) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018337) (lf 1044959918455324698) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445881521099734106334) (lf 140749299908628) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288670245) (lf 1144026464464650316) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947140) (lf 112156897542198) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227497) (lf 140752723509296) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326247) (lf 1153035863883120662) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646727) (lf 3424615) (lf 7231952429390097743908) (lf 1646727)) (node (lf 8781505959233624260750) (lf 11543543852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449541) (lf 1035947767908565082) (lf 16443449541) (lf 16443449541)) (node (lf 13577312605488510992432) (lf 882782497342128140) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027202705) (lf 13691314252) (lf 1044936275599523896) (lf 14027202705)) (node (lf 105015911276715) (lf 126458870415456) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675162) (lf 1044959917650018318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800663) (lf 140747018305550) (lf 8523800663) (lf 8523800663))) (node (node (lf 14765260940) (lf 102263507337270) (lf 8191345279398627213400) (lf 14765260940)) (node (lf 14430036163) (lf 9371981911925203976236) (lf 14430036163) (lf 14430036163)) (node (lf 123709890961617) (lf 1022435873407041568) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195139) (lf 999906875724562452) (lf 3195139) (lf 3195139))) (node (node (lf 8560118009301034123428) (lf 1008926172358901850) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 1144034160575987766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 138001460478012) (lf 892971) (lf 892971)) (node (lf 3424567) (lf 1153035864151556122) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7010591498306157215776) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 1135030260460388448) (lf 26941055082509) (lf 26941055082509)) (node (lf 999913480043151502) (lf 8265123232001670463546) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056395) (lf 1130525565012131902) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 3473779) (lf 828753594928267302) (lf 13624254603)) (node (lf 16174686353) (lf 14362001462) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 1135033558256894052) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445818464107210014928) (lf 7231952416195958210572) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118207768879251) (lf 16912449541) (lf 972881979022753852) (lf 118207768879251)) (node (lf 17114325167) (lf 783720896786710572) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 127558583386132) (lf 15101305037) (lf 15101305037)) (node (lf 2056379) (lf 999883785980035092) (lf 2056379) (lf 2056379))) (node (node (lf 1351717) (lf 1008908577555300357) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 9371864819434403758126) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280644) (lf 1022439172210409508) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 6789122477532624715798) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106501) (lf 3211609) (lf 8117423164328507850784) (lf 106501)) (node (lf 8707655931444491223180) (lf 139647037456484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716473473078722576) (lf 981896877006602316) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177933) (lf 1130524466708447312) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758734477) (lf 3539325) (lf 7969822198936891752496) (lf 13758734477)) (node (lf 11363716799950966112292) (lf 12483231802) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 53332287348809) (lf 1022405085738827788) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007267) (lf 6124994650483552600078) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 94564711235589) (lf 140752253059132) (lf 10805780631)) (node (lf 140750240481440) (lf 918828888695078956) (lf 140750240481440) (lf 140750240481440)) (node (lf 15101321431) (lf 140752723296278) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529118) (lf 990882084149297172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120685952419553286) (lf 1035940073407561804) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1794251) (lf 1035923579860729902) (lf 1794251) (lf 1794251)) (node (lf 9076870067985174806694) (lf 140752723427366) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 1153018271696814102) (lf 3162395) (lf 3162395)))) (node (node (node (lf 139271) (lf 3408225) (lf 1153040262600785952) (lf 139271)) (node (lf 97318524510351) (lf 139646903238776) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761491) (lf 9298167937122211463254) (lf 1761491) (lf 1761491)) (node (lf 16175194287) (lf 1044959923018727518) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288604689) (lf 11678048302) (lf 8560172052492199690288) (lf 3288604689)) (node (lf 66524279136297) (lf 131955757547606) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398212635) (lf 1022399588314824718) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121131109) (lf 1153012773601722382) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111115) (lf 981880385204600878) (lf 1153035867104346182) (lf 14698111115)) (node (lf 13490495683) (lf 9298140892434703007788) (lf 13490495683) (lf 13490495683)) (node (lf 53332555735073) (lf 1022413883174158368) (lf 53332555735073) (lf 53332555735073)) (node (lf 9408965512754617893054) (lf 999900278654697492) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046832169) (lf 1008923973335646294) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 1135019264605519926) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 1022424879901212728) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440943) (lf 8560289131788860375062) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646725) (lf 3211625) (lf 855774093315112996) (lf 1646725)) (node (lf 62125695688749) (lf 138550008840236) (lf 62125695688749) (lf 62125695688749)) (node (lf 134154915823812) (lf 9298194960918998990938) (lf 134154915823812) (lf 134154915823812)) (node (lf 141303419363561) (lf 5903633720499123699724) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1812127763) (lf 14630821978) (lf 1153025970560024632) (lf 1812127763)) (node (lf 1126004372998078618) (lf 139653010145376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 137999446966292) (lf 1810525) (lf 1810525)) (node (lf 7986667575) (lf 8191291195521168441358) (lf 7986667575) (lf 7986667575))) (node (node (lf 158336117121048) (lf 119855693643830) (lf 1153043565162250332) (lf 158336117121048)) (node (lf 8486466154191170060422) (lf 1144008871808794668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709622460577) (lf 1022439171941974048) (lf 123709622460577) (lf 123709622460577)) (node (lf 3514795) (lf 990906273405468692) (lf 3514795) (lf 3514795))) (node (node (lf 3959808043) (lf 1035947770123173978) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898083468) (lf 126450683117622) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909355) (lf 114355853721660) (lf 909355) (lf 909355)) (node (lf 3391803) (lf 7010501426313609642016) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3326269) (lf 6789149504627947126816) (lf 155653)) (node (lf 11611234467) (lf 1135026961791287386) (lf 11611234467) (lf 11611234467)) (node (lf 16040730823) (lf 1144040757645852726) (lf 16040730823) (lf 16040730823)) (node (lf 1958125) (lf 120952923586620) (lf 1958125) (lf 1958125))) (node (node (lf 1646745) (lf 3391851) (lf 140748494700580) (lf 1646745)) (node (lf 11216124826914660876304) (lf 117659421818926) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106587159) (lf 9372081016405773746266) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507191877809) (lf 7674566187574735667212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 1089636) (lf 8191291218610912624696) (lf 12013723795)) (node (lf 8389107771) (lf 17046683748) (lf 8389107771) (lf 8389107771)) (node (lf 1567305453124927564) (lf 6644269076) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 13872496543863466164312) (lf 1153049057485979662) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1319057) (lf 126452763508790) (lf 1319057) (lf 1319057)) (node (lf 7047028807) (lf 95664222945326) (lf 7047028807) (lf 7047028807)) (node (lf 9445746397716005126304) (lf 140754333990944) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227913) (lf 140751984590868) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3440973) (lf 1153022670414479392) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 126452897726564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 9298167921729048674362) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 1022431477776384068) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 3424633) (lf 140748628918310) (lf 13624369291)) (node (lf 417811) (lf 16107044918) (lf 417811) (lf 417811)) (node (lf 118211661586583) (lf 1144052852273938532) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445818463007429755056) (lf 1153030365653811212) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 17046741118) (lf 140750776483900) (lf 1253401)) (node (lf 17248542905) (lf 9371729710346070769708) (lf 17248542905) (lf 17248542905)) (node (lf 16980353229) (lf 1022418280549646358) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 87964957016084) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 774711505958748292) (lf 1135009369605242938) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638143177) (lf 8855419035764380090414) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798918) (lf 91266109374502) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195157) (lf 8560009908611962896406) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3359067) (lf 7674728328156437577760) (lf 1351813)) (node (lf 26941189349415) (lf 1135033558995271782) (lf 26941189349415) (lf 26941189349415)) (node (lf 16175079633) (lf 112158239916108) (lf 16175079633) (lf 16175079633)) (node (lf 1135039063399170220) (lf 140752723771472) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1215997189231337478) (lf 3473791) (lf 882802288551755824) (lf 1215997189231337478)) (node (lf 31339772796951) (lf 123158993305676) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691900403601495359512) (lf 76972458213388) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023635) (lf 6493974567954688507918) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 94566926450732) (lf 8117504245614475083838) (lf 14564139161)) (node (lf 97322144410151951708749891) (lf 8043744281021662281772) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17114587351) (lf 1022431474957811738) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953183) (lf 828753594659684372) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1035923583082487942) (lf 112159112495180) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388921925) (lf 1135002771931463726) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642343) (lf 1022425978875985968) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277089) (lf 1153022669743390742) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335897) (lf 3391845) (lf 1153049058693939232) (lf 335897)) (node (lf 131403519221903) (lf 95669054717996) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 9372026971011221946454) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 7674485122781442850828) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456911) (lf 12482723845) (lf 1153040263674527792) (lf 11879456911)) (node (lf 1531963) (lf 14630551642) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 1022418280012775438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072821) (lf 8560081961807954444302) (lf 2072821) (lf 2072821))) (node (node (lf 14832328845) (lf 1035923580867362862) (lf 8117540284307098763344) (lf 14832328845)) (node (lf 12027664485213765386246) (lf 9371954890327439704108) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738332016672) (lf 124805307662368) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 17249067233) (lf 118753161871380) (lf 17249067233) (lf 17249067233))) (node (node (lf 15637749927) (lf 1080981567373705302) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 1080981565829988406) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110232232) (lf 1022438074040942648) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3260721) (lf 8191093043734633545754) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548871) (lf 3178821) (lf 1153012774809681952) (lf 548871)) (node (lf 11745452171) (lf 123152013983749) (lf 11745452171) (lf 11745452171)) (node (lf 16040730767) (lf 1144052852273938486) (lf 16040730767) (lf 16040730767)) (node (lf 1941675) (lf 127558583386172) (lf 1941675) (lf 1941675))) (node (node (lf 1006739467) (lf 3408241) (lf 1153035864822644772) (lf 1006739467)) (node (lf 11879702697) (lf 126455514972206) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 1144037459110953056) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303419347153) (lf 738667308729532428) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 945853788618670227) (lf 16107044869) (lf 1153040264211398712) (lf 945853788618670227)) (node (lf 1564735) (lf 139653412798566) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 124807857881108) (lf 15101305051) (lf 15101305051)) (node (lf 1024123) (lf 855766396733407252) (lf 1024123) (lf 1024123))) (node (node (lf 2886000675) (lf 138547391594550) (lf 2886000675) (lf 2886000675)) (node (lf 5973352521) (lf 8264979110216524578862) (lf 5973352521) (lf 5973352521)) (node (lf 843875) (lf 90166597746724) (lf 843875) (lf 843875)) (node (lf 3178765) (lf 140752387293204) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3244369) (lf 990879885126238240) (lf 1335435)) (node (lf 95119232770189) (lf 8926462052) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418129) (lf 9372026955618059157562) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389501029) (lf 1022435875957178438) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 1153030367398641702) (lf 9887652990688889487364)) (node (lf 102266595197074) (lf 112162668904506) (lf 102266595197074) (lf 102266595197074)) (node (lf 9076798002144061571270) (lf 9372081023002843512934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974931) (lf 1153049057351761932) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 94566925910060) (lf 1044949469739221052) (lf 5972893719)) (node (lf 12416589985) (lf 1144008871808253996) (lf 12416589985) (lf 12416589985)) (node (lf 1826911) (lf 1022431474689376278) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 972865486348091412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368103) (lf 981896877879017548) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 9371954891426951331886) (lf 6107537483) (lf 6107537483)) (node (lf 135805324288199) (lf 1022425978204897318) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326229) (lf 8560027923010472411158) (lf 3326229) (lf 3326229)))) (node (node (node (lf 188423) (lf 3490139) (lf 7969930276531855818784) (lf 188423)) (node (lf 26941189316623) (lf 1144040758250029158) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178579089) (lf 9298194953222417596492) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584210991) (lf 1130525566756962392) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973581) (lf 117656804573189) (lf 990888681219260464) (lf 1140973581)) (node (lf 34638307680279) (lf 13691191372) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384921) (lf 1130517865075179532) (lf 14564384921) (lf 14564384921)) (node (lf 2056371) (lf 8191075022739054264334) (lf 2056371) (lf 2056371))) (node (node (lf 1270046982567772170) (lf 1135001673023848492) (lf 1153040264614051902) (lf 1270046982567772170)) (node (lf 14161600707) (lf 963864886311043116) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051153) (lf 1022438072027676698) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358756543) (lf 96761050169364) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3288670247) (lf 1135019265209892940) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 1135009369000722486) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500754985) (lf 1022438073504071728) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227943) (lf 8117423158830949711894) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187975) (lf 3539301) (lf 8560081973902582349860) (lf 1187975)) (node (lf 8781442908838841073806) (lf 117659287601196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 1008926170010091610) (lf 14564352197) (lf 14564352197)) (node (lf 62129722499121) (lf 738667307118788620) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14026940557) (lf 13690830853) (lf 855785088431390776) (lf 14026940557)) (node (lf 94905178124558541550600218) (lf 138553095848026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066907) (lf 1022435872199081998) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147479) (lf 1153022669206519822) (lf 8121147479) (lf 8121147479))) (node (node (lf 14765260954) (lf 1135002772669693998) (lf 1153042464845299792) (lf 14765260954)) (node (lf 12027736550504384708614) (lf 8855473077860397006892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025179297) (lf 1022425977802244128) (lf 123710025179297) (lf 123710025179297)) (node (lf 17248952545) (lf 17180360724) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416589993) (lf 1135024762902249558) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 119853479051318) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 140749837197368) (lf 909421) (lf 909421)) (node (lf 3473717) (lf 8191183115727181119514) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 8560081971703559094304) (lf 286739)) (node (lf 1417261) (lf 1080987064797626464) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 8043744288718243676218) (lf 14966907023) (lf 14966907023)) (node (lf 1958059) (lf 1130517868430622782) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3359091) (lf 8117360117232259432486) (lf 9597722763)) (node (lf 11879686289) (lf 139649654702126) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 9372081019704308629600) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303419314353) (lf 792710504258076684) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10256632912558071889926) (lf 1089656) (lf 1153043562746331192) (lf 10256632912558071889926)) (node (lf 69823216672815) (lf 16912449656) (lf 69823216672815) (lf 69823216672815)) (node (lf 139103053766861) (lf 124809334456340) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072827) (lf 140747554865172) (lf 2072827) (lf 2072827))) (node (node (lf 11476983971) (lf 918836587491065914) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 8265060175009817395246) (lf 14027399367) (lf 14027399367)) (node (lf 1859779) (lf 1022425978070679588) (lf 1859779) (lf 1859779)) (node (lf 3326221) (lf 1153006177068728342) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3424599) (lf 7305766425083811184672) (lf 1597603)) (node (lf 130303739076749) (lf 139646433263621) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632368042000) (lf 8486466156383682871372) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389500973) (lf 140752723689542) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758472331) (lf 3441021) (lf 1153043561538371622) (lf 13758472331)) (node (lf 4094107669) (lf 12483067962) (lf 4094107669) (lf 4094107669)) (node (lf 9076798002144061472918) (lf 124803965157388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111830139851395718072385586) (lf 936826793187508238) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 963864887183458348) (lf 140751984590908) (lf 3825475609)) (node (lf 104465954111648) (lf 9371783753541599313964) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364451415) (lf 1022439171270885398) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153060609606910172) (lf 828752495148040212) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88858040197222780681601030) (lf 112156897542149) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 1135002771931299886) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394278) (lf 1130525563401519142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 8117315072439892623382) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3162463) (lf 1153035864554209312) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 138547391594616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151171) (lf 1144026463994839116) (lf 5839151171) (lf 5839151171)) (node (lf 16175194343) (lf 1044959922884509788) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 11543814188) (lf 8117423173124600873008) (lf 2214731789)) (node (lf 93696104730988573316399126) (lf 123159664394326) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 1044959917515800588) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 7674584203072756809742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627475) (lf 918829990421299246) (lf 1153049060707205182) (lf 12550627475)) (node (lf 11953832472922519257092) (lf 981879283478380588) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332689952801) (lf 140752723329050) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099734106302) (lf 101159096746004) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3825541157) (lf 1144026464598868044) (lf 3825541157) (lf 3825541157)) (node (lf 100344237589254090412032012) (lf 1035940071326974006) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500738633) (lf 140754334122032) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440941) (lf 1153040261929697302) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1187973) (lf 3457383) (lf 7674674287159932289060) (lf 1187973)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 1098999269854691524) (lf 1080983764853358682) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13577312605488510795824) (lf 936825693675880460) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 14362386518) (lf 140749836877880) (lf 1204243)) (node (lf 105015911276699) (lf 131956428636256) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029609626) (lf 140752723230734) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800631) (lf 8117423154432903200782) (lf 8523800631) (lf 8523800631))) (node (node (lf 1318945) (lf 112159112134710) (lf 1153042465382170712) (lf 1318945)) (node (lf 15503777987) (lf 9298239971626505338924) (lf 15503777987) (lf 15503777987)) (node (lf 123709890961569) (lf 1130522264463933472) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260675) (lf 1044942872669356052) (lf 3260675) (lf 3260675))) (node (node (lf 1400875) (lf 119855693725786) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 123152013983798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 107758783856700) (lf 909411) (lf 909411)) (node (lf 3473719) (lf 1153049058291286042) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 7674674284960909033504) (lf 1138821)) (node (lf 33538393350157) (lf 1144037459580928096) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071971074081079438) (lf 981886980059775034) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056363) (lf 1044959920871243838) (lf 2056363) (lf 2056363))) (node (node (lf 10403045515) (lf 3506547) (lf 7674674288259443916838) (lf 10403045515)) (node (lf 8855234388183685070992) (lf 14630469686) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881943) (lf 1144040757645852772) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818464107210014896) (lf 7674674273965792755724) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 83573018345606) (lf 16912523388) (lf 990896377800671292) (lf 83573018345606)) (node (lf 140200551866543) (lf 6862972516317008347180) (lf 140200551866543) (lf 140200551866543)) (node (lf 16980386013) (lf 17181728788) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 738678302235164692) (lf 2072701) (lf 2072701))) (node (node (lf 3020202019) (lf 1008908580172857402) (lf 3020202019) (lf 3020202019)) (node (lf 14564270277) (lf 8043744282121173909550) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280612) (lf 1044959919126413348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 7010483406417541988374) (lf 3260687) (lf 3260687)))) (node (node (node (lf 172037) (lf 3227993) (lf 8191210140623480274976) (lf 172037)) (node (lf 1062946280693907596) (lf 1080990361923141639) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461164236816) (lf 1008918473428697164) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177901) (lf 1022439175163199568) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 8191183127821809025072) (lf 7527046280383705464964)) (node (lf 11363716799950966112276) (lf 138550948364346) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 66526963769431) (lf 1022407284762116108) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007251) (lf 7305586271203111387150) (lf 2007251) (lf 2007251))) (node (node (lf 12416393367) (lf 94566926286892) (lf 1044957166320730172) (lf 12416393367)) (node (lf 140749837828256) (lf 8855355984270085161004) (lf 140749837828256) (lf 140749837828256)) (node (lf 140202833862871) (lf 1022413882771505178) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093884496544902529086) (lf 999889283538255892) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005338427555) (lf 1035940073541779532) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663115) (lf 9298194936729743179822) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 1022418282294476848) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 828744798835245078) (lf 3195163) (lf 3195163)))) (node (node (node (lf 335879) (lf 3473761) (lf 8191345248612301635616) (lf 335879)) (node (lf 105015240155303) (lf 139646433427463) (lf 105015240155303) (lf 105015240155303)) (node (lf 1794259) (lf 1035945568885309526) (lf 1794259) (lf 1794259)) (node (lf 17114718439) (lf 140752723886174) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 442373) (lf 1153029268558086192) (lf 5436088337)) (node (lf 66524279136281) (lf 14362280022) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232909905995) (lf 1022405085873045518) (lf 52232909905995) (lf 52232909905995)) (node (lf 991349) (lf 792711603769704462) (lf 991349) (lf 991349))) (node (node (lf 14698373275) (lf 981880385338818606) (lf 1153040265150922822) (lf 14698373275)) (node (lf 13758931139) (lf 9371927868729675431980) (lf 13758931139) (lf 13758931139)) (node (lf 53332287299617) (lf 1130500274231050272) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304359002353) (lf 1044936275599491092) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7046897705) (lf 117656670470230) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 1144026463994478646) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807456308923179341512744) (lf 1022425979412856888) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457327) (lf 1153043560464629782) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253521) (lf 3260777) (lf 882795691481989156) (lf 1253521)) (node (lf 62125695688745) (lf 139649520484396) (lf 62125695688745) (lf 62125695688745)) (node (lf 134155184259268) (lf 9298239996915272777818) (lf 134155184259268) (lf 134155184259268)) (node (lf 132507192074449) (lf 1153003977374351372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570224147) (lf 14630469639) (lf 7674728341350577111096) (lf 5570224147)) (node (lf 1126004372998013082) (lf 15435874404) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555817037) (lf 124805575901204) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783975) (lf 1153035863346249742) (lf 17114783975) (lf 17114783975))) (node (node (lf 158336117121040) (lf 119855827861558) (lf 1153049062720471132) (lf 158336117121040)) (node (lf 1646665) (lf 9372080991117006307372) (lf 1646665) (lf 1646665)) (node (lf 141302345441441) (lf 1130525562998865952) (lf 141302345441441) (lf 141302345441441)) (node (lf 3547567) (lf 999913472794427412) (lf 3547567) (lf 3547567))) (node (node (lf 3154468875) (lf 1080983766262743130) (lf 3154468875) (lf 3154468875)) (node (lf 14027415751) (lf 8053882934) (lf 14027415751) (lf 14027415751)) (node (lf 811083) (lf 124808529051708) (lf 811083) (lf 811083)) (node (lf 3440955) (lf 7231862355198526914592) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 7010510433512864399392) (lf 548869)) (node (lf 12550774955) (lf 1135026961925505114) (lf 12550774955) (lf 12550774955)) (node (lf 14027382927) (lf 1144046255204073526) (lf 14027382927) (lf 14027382927)) (node (lf 1941731) (lf 122052435230780) (lf 1941731) (lf 1941731))) (node (node (lf 1646761) (lf 3457387) (lf 8560145024297365651492) (lf 1646761)) (node (lf 97318524526761) (lf 119858445107246) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775721031) (lf 1035951066443448416) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419347177) (lf 8560009903114404757516) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161207443) (lf 1106020) (lf 8560226100085774745656) (lf 14161207443)) (node (lf 68723570860077) (lf 131956831289446) (lf 68723570860077) (lf 68723570860077)) (node (lf 1567320846287716428) (lf 15234203668) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 13872496543863466164280) (lf 720658405899026452) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15100813457) (lf 126452897726518) (lf 15100813457) (lf 15100813457)) (node (lf 5436416069) (lf 95665565122606) (lf 5436416069) (lf 5436416069)) (node (lf 9445746397715736690848) (lf 1022408385884373028) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3260681) (lf 999920069864292372) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3457357) (lf 855771894291857440) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 131948912345093) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418185) (lf 9371954898024021098554) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389533805) (lf 1044959921273897028) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7674701309857208188966) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 983094) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 9372026979807314968678) (lf 122609976533143) (lf 122609976533143)) (node (lf 974965) (lf 1153035863212032012) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 17046683655) (lf 972891874627551292) (lf 1677910037)) (node (lf 12819243169) (lf 837764092583657516) (lf 12819243169) (lf 12819243169)) (node (lf 1810637) (lf 82470016352278) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675216444) (lf 855771894291628052) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 92370051022980) (lf 1135009369739460666) (lf 92370051022980) (lf 92370051022980)) (node (lf 8560262142083443769540) (lf 981880384332185646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563847118798886) (lf 124805710315558) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227925) (lf 1153009475603660822) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1613957) (lf 3391835) (lf 8560172043696106668064) (lf 1613957)) (node (lf 34637904994347) (lf 1144040757645852677) (lf 34637904994347) (lf 34637904994347)) (node (lf 15101206673) (lf 1135019264605716556) (lf 15101206673) (lf 15101206673)) (node (lf 1957999) (lf 140754334384208) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3506559) (lf 891809487940714544) (lf 11745239183)) (node (lf 34638441930791) (lf 13691027532) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691900407449987383320) (lf 124803965485068) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023603) (lf 6789122473134578204686) (lf 2023603) (lf 2023603))) (node (node (lf 972878685320454294) (lf 94566053412871) (lf 1153035866567475262) (lf 972878685320454294)) (node (lf 13356277955) (lf 8265105209906579554348) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 1130517866014703642) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358953151) (lf 855775192826560532) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1035923583015338118) (lf 112158239719431) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 1144009971320422446) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243913) (lf 1022431476434206768) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326241) (lf 855766396733718550) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598041) (lf 3424613) (lf 747687702123823140) (lf 598041)) (node (lf 105015105904783) (lf 11543167020) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569923) (lf 1135024762164019286) (lf 14698569923) (lf 14698569923)) (node (lf 1958063) (lf 1152999579327774732) (lf 1958063) (lf 1958063))) (node (node (lf 14026940559) (lf 12483338298) (lf 1153042462697816112) (lf 14026940559)) (node (lf 34638710399003) (lf 126458467762266) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584816600607743361050) (lf 78071969841166) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2023543) (lf 1153018271159943182) (lf 2023543) (lf 2023543))) (node (node (lf 14832377997) (lf 1080959577006932014) (lf 8191327260602071187536) (lf 14832377997)) (node (lf 12027736542807803314182) (lf 1080958476085919788) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123710025212121) (lf 137999447195680) (lf 123710025212121) (lf 123710025212121)) (node (lf 141304224686305) (lf 120952453562388) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11879653541) (lf 117656670634070) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 117655797940278) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541313192) (lf 999900278990553144) (lf 128108541313192) (lf 128108541313192)) (node (lf 3309873) (lf 1153012774407028762) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 6789194540624220913696) (lf 155659)) (node (lf 12550758563) (lf 123154228609120) (lf 12550758563) (lf 12550758563)) (node (lf 14966939847) (lf 918836585276473402) (lf 14966939847) (lf 14966939847)) (node (lf 1958115) (lf 17180680252) (lf 1958115) (lf 1958115))) (node (node (lf 1812045835) (lf 3441009) (lf 1153049058962374692) (lf 1812045835)) (node (lf 11879702673) (lf 131953073193006) (lf 11879702673) (lf 11879702673)) (node (lf 52232641372183) (lf 8855473106447699329120) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419347121) (lf 1153011673955860492) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1243006692703223812) (lf 16107217008) (lf 8191345261806441168952) (lf 1243006692703223812)) (node (lf 34638576148527) (lf 16107110512) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 124808529051668) (lf 14832853197) (lf 14832853197)) (node (lf 1040507) (lf 891795194289242132) (lf 1040507) (lf 1040507))) (node (node (lf 11208532131) (lf 138547525812278) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 9297996778346138517550) (lf 7047094345) (lf 7047094345)) (node (lf 811075) (lf 124805576097828) (lf 811075) (lf 811075)) (node (lf 3195149) (lf 140753058463764) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3260753) (lf 999887084515196960) (lf 1597579)) (node (lf 97318390243469) (lf 9060679780) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 1135009369001230394) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315693645) (lf 1022438074980466758) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 1153035864956862502) (lf 9887797105876965343236)) (node (lf 4094107699) (lf 117660227125306) (lf 4094107699) (lf 4094107699)) (node (lf 8191327264458147414166) (lf 1144052852273938552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974899) (lf 675618010907705358) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 837764097616855084) (lf 140751447654460) (lf 2214797333)) (node (lf 17248493745) (lf 8043618180232095678508) (lf 17248493745) (lf 17248493745)) (node (lf 53332690034775) (lf 1130517865746268182) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345131228) (lf 999887084514967572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 30239724216359) (lf 981896878013235276) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107521091) (lf 1035923578652753966) (lf 6107521091) (lf 6107521091)) (node (lf 128108608413863) (lf 1022431475763118118) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162391) (lf 1153011674626949142) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3539291) (lf 8117504229121800667168) (lf 319495)) (node (lf 34637904994319) (lf 1135039056419192944) (lf 34637904994319) (lf 34637904994319)) (node (lf 8855446076609772716176) (lf 9298239989218691383372) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523735143) (lf 1044959922616074328) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731791) (lf 119855693643783) (lf 999895880608219184) (lf 2214731791)) (node (lf 34638307581975) (lf 138552156323916) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 1022435872064864268) (lf 15101272265) (lf 15101272265)) (node (lf 1859795) (lf 8560009904213916385294) (lf 1859795) (lf 1859795))) (node (node (lf 1270064574753816586) (lf 1144008872278605868) (lf 8191345265104976052286) (lf 1270064574753816586)) (node (lf 8338874188302428700867) (lf 9298122878036193493036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051105) (lf 1022439171539320858) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204310257855) (lf 882802288551657492) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3825541159) (lf 1135019264605519879) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 1144016568389681206) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528037642341) (lf 1022439173015715888) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260711) (lf 1153025968278323222) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253511) (lf 3359079) (lf 1153018272636338212) (lf 1253511)) (node (lf 8781505959783715651726) (lf 119858310889516) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832836805) (lf 8855446081551400173658) (lf 14832836805) (lf 14832836805)) (node (lf 62129454063665) (lf 828739301008375820) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 13691297868) (lf 882806686598266936) (lf 11879587985)) (node (lf 94905178115550791936065562) (lf 139652607492186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245001371) (lf 1022438071222370318) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147447) (lf 855761998687207438) (lf 8121147447) (lf 8121147447))) (node (node (lf 120957017735308) (lf 1144009971790233646) (lf 1153043564356943952) (lf 120957017735308)) (node (lf 14430052551) (lf 1035922480349102124) (lf 14430052551) (lf 14430052551)) (node (lf 123710025113761) (lf 1022431475360464928) (lf 123710025113761) (lf 123710025113761)) (node (lf 1157564759124345056) (lf 140750239547412) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 15637815465) (lf 1144031962157006934) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 119854821228598) (lf 130305886822541) (lf 130305886822541)) (node (lf 893027) (lf 140752723574840) (lf 893027) (lf 893027)) (node (lf 3522869) (lf 1153022670011826202) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 1153018272367902752) (lf 548883)) (node (lf 26941055131661) (lf 1080987063388209159) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845455) (lf 8265105217603160948794) (lf 16040845455) (lf 16040845455)) (node (lf 1859787) (lf 1130522266477199422) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 3391859) (lf 8560081975002093977638) (lf 10403029131)) (node (lf 16174686381) (lf 12482723894) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 1080990361923141732) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506789224625) (lf 1153018271025725452) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256777027746147745798) (lf 983047) (lf 1153049060304551992) (lf 10256777027746147745798)) (node (lf 12819325103) (lf 17046683768) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 124809468690452) (lf 14832853197) (lf 14832853197)) (node (lf 2089211) (lf 720660604922314772) (lf 2089211) (lf 2089211))) (node (node (lf 12013854883) (lf 918836587625283642) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 918829989548884014) (lf 14564270279) (lf 14564270279)) (node (lf 1859747) (lf 1022431475628900388) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 6125039690877872898070) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7674701306558673305632) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 139646903238756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226405969936) (lf 9298122895628379537484) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7315497005) (lf 1022435876628267088) (lf 7315497005) (lf 7315497005))) (node (node (lf 11611021453) (lf 3473789) (lf 828759092486406192) (lf 11611021453)) (node (lf 3825508373) (lf 126456320278586) (lf 3825508373) (lf 3825508373)) (node (lf 9076798001593970114710) (lf 1022399588180606988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 1044913185855012878) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 981879285692973100) (lf 999920069864292412) (lf 5972959257)) (node (lf 140750240546992) (lf 8043699245025388494892) (lf 140750240546992) (lf 140750240546992)) (node (lf 1576329145255452762) (lf 1130525562327777302) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 1139548161054703836) (lf 882795691481792532) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88859811084653856798556166) (lf 112159112331340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 1144009971320258606) (lf 13758980235) (lf 13758980235)) (node (lf 8781695141208057757862) (lf 1044959919260631078) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293463) (lf 1153012774138593302) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3318163) (lf 8117540257918819696672) (lf 1368199)) (node (lf 91277957943849737030778894) (lf 138547525812344) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107586627) (lf 8486484176279750525014) (lf 6107586627) (lf 6107586627)) (node (lf 17114734831) (lf 140752723869788) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473613) (lf 11543830572) (lf 1153025970023153712) (lf 3288473613)) (node (lf 1515577) (lf 14362116182) (lf 1515577) (lf 1515577)) (node (lf 52233044189211) (lf 140752723214348) (lf 52233044189211) (lf 52233044189211)) (node (lf 2007157) (lf 1153011674090078222) (lf 2007157) (lf 2007157))) (node (node (lf 14698111123) (lf 963865986695086126) (lf 1153035866970128452) (lf 14698111123)) (node (lf 11953940559313576148996) (lf 8855419034664868462636) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332555800657) (lf 1022407286104293408) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445881521099733975230) (lf 855785088431357972) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7046766629) (lf 981902375437156438) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 1080976068271767606) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500738601) (lf 101161714024504) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457325) (lf 8191345243114743496726) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253509) (lf 3539303) (lf 8560118002699601379364) (lf 1253509)) (node (lf 26941189365801) (lf 131952938975276) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960776290500) (lf 1135026961187111002) (lf 120960776290500) (lf 120960776290500)) (node (lf 13577312605488242360368) (lf 1044912086343385100) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1543675923) (lf 14362001415) (lf 7674701319752812838968) (lf 1543675923)) (node (lf 102816351084699) (lf 15033368672) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224362949183415074970) (lf 124804636262420) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986798679) (lf 8117459183229922230286) (lf 7986798679) (lf 7986798679))) (node (node (lf 158331889188880) (lf 112159246352438) (lf 1153043564893814872) (lf 158331889188880)) (node (lf 127008023044291) (lf 9372026947921477763116) (lf 127008023044291) (lf 127008023044291)) (node (lf 141302345474257) (lf 1022438072430329888) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326211) (lf 140750642249748) (lf 3326211) (lf 3326211))) (node (node (lf 3154485291) (lf 119855827943514) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 1135030259721961526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007727) (lf 124807723647036) (lf 1007727) (lf 1007727)) (node (lf 3277113) (lf 6789140497428692369440) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 7969822190140798730272) (lf 1204357)) (node (lf 33538124849165) (lf 1144037459110920199) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978771065159822) (lf 981886981401952314) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1663147) (lf 140752723623998) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 3252619) (lf 8117396146029278461990) (lf 11476787339)) (node (lf 1466419) (lf 15033172022) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1144046255204073572) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 1153022669072302092) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963853893275631750) (lf 16912449543) (lf 999903577189630012) (lf 963853893275631750)) (node (lf 139650796044462) (lf 7895990184446622285868) (lf 139650796044462) (lf 139650796044462)) (node (lf 1843421) (lf 1022405086409916438) (lf 1843421) (lf 1843421)) (node (lf 68727329366109) (lf 747685501624123412) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6778331173) (lf 102263507681338) (lf 6778331173) (lf 6778331173)) (node (lf 15638012101) (lf 8486466139891008454702) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076771388835266596) (lf 140752723410980) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293455) (lf 7231844335302459260950) (lf 3293455) (lf 3293455)))) (node (node (node (lf 303109) (lf 3277145) (lf 8560145022098342395936) (lf 303109)) (node (lf 1062944631225090188) (lf 126452763656294) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 9298167931624653324364) (lf 15101206733) (lf 15101206733)) (node (lf 16980484301) (lf 1130525566220091472) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 3383707) (lf 8560118009296671146032) (lf 1171471)) (node (lf 11363716797751540088852) (lf 139650460008506) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 66526963769417) (lf 1022408384273760268) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007219) (lf 8559964868217642598414) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 94564711235591) (lf 140752387293244) (lf 14563877015)) (node (lf 4765294659) (lf 918828890037256236) (lf 4765294659) (lf 4765294659)) (node (lf 17114603743) (lf 1022418280818081818) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 1044925280483049492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 783718705347707014) (lf 1080976069681348684) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698504387) (lf 9371981913024715604014) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243941) (lf 96763667513392) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178785) (lf 7674674279463350894614) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204817) (lf 3490145) (lf 1153042461624074272) (lf 204817)) (node (lf 97318524477583) (lf 139647037456504) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728707) (lf 1135024762163855446) (lf 1728707) (lf 1728707)) (node (lf 1958119) (lf 140754334498910) (lf 1958119) (lf 1958119))) (node (node (lf 5436219409) (lf 1089590) (lf 1153030368069730352) (lf 5436219409)) (node (lf 8120639529) (lf 138552827412566) (lf 8120639529) (lf 8120639529)) (node (lf 50033349713947) (lf 1022407284896333838) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389566565) (lf 7231916388498450808846) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983751221386) (lf 1008901982968873006) (lf 1153042464174211142) (lf 981886983751221386)) (node (lf 13758963909) (lf 1008900881242652716) (lf 13758963909) (lf 13758963909)) (node (lf 12986944728738600517712) (lf 1022418281220735008) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249067261) (lf 140749836845076) (lf 17249067261) (lf 17249067261))) (node (node (lf 11342766245) (lf 117656804687958) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 981902372551442486) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751456828358694338600) (lf 1022431476971077688) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522863) (lf 1153049058022850582) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384593) (lf 3309929) (lf 936838887815741476) (lf 1384593)) (node (lf 62125695688721) (lf 11677384750) (lf 62125695688721) (lf 62125695688721)) (node (lf 134155184308420) (lf 9372026973210245202010) (lf 134155184308420) (lf 134155184308420)) (node (lf 132507192074417) (lf 1153006176397639692) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422773267) (lf 14630838362) (lf 1153029269094957112) (lf 3422773267)) (node (lf 1126002723126591642) (lf 16107044964) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725987057755) (lf 124805710135316) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114783959) (lf 8560262105793049591822) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297089471455625232) (lf 123154228576310) (lf 1153049062854688862) (lf 1297089471455625232)) (node (lf 4899528773) (lf 837765192095285294) (lf 4899528773) (lf 4899528773)) (node (lf 9445746397716005191888) (lf 1044959918857977888) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3383707) (lf 1044949469739221012) (lf 3383707) (lf 3383707))) (node (node (lf 3959775267) (lf 1080983766396960858) (lf 3959775267) (lf 3959775267)) (node (lf 14966989003) (lf 138546787418166) (lf 14966989003) (lf 14966989003)) (node (lf 811051) (lf 138002668585020) (lf 811051) (lf 811051)) (node (lf 3473723) (lf 8560027928508030550048) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 7674593220167616217120) (lf 90119)) (node (lf 11745452195) (lf 1144034161046044762) (lf 11745452195) (lf 11745452195)) (node (lf 16040845521) (lf 138546787582006) (lf 16040845521) (lf 16040845521)) (node (lf 2056429) (lf 138003608223804) (lf 2056429) (lf 2056429))) (node (node (lf 7379454317793767374980) (lf 3285391) (lf 1153025969217847332) (lf 7379454317793767374980)) (node (lf 11879702701) (lf 123156980039726) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 1080987063388242016) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057856721) (lf 1153009474932572172) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 15436128358) (lf 1153035866164822072) (lf 12013756563)) (node (lf 8389107757) (lf 15436021862) (lf 8389107757) (lf 8389107757)) (node (lf 1567320846489067596) (lf 124807320944660) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 13872496543863466033208) (lf 747680004065902612) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1843361) (lf 131950321729590) (lf 1843361) (lf 1843361)) (node (lf 5973286981) (lf 1135002771930923054) (lf 5973286981) (lf 5973286981)) (node (lf 9445746396616225063072) (lf 1022413883442593828) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3293449) (lf 140752253059092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3490125) (lf 936836688792485920) (lf 1597575)) (node (lf 97318390292645) (lf 131950321729636) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 102262635266106) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 140752723673156) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 3473785) (lf 8117423167627042734118) (lf 1155085)) (node (lf 12550824099) (lf 16912449590) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 1135033558257041510) (lf 135804653068439) (lf 135804653068439)) (node (lf 958547) (lf 8560262104693537964044) (lf 958547) (lf 958547))) (node (node (lf 2214797335) (lf 17046757502) (lf 990906273405468732) (lf 2214797335)) (node (lf 17248542897) (lf 1008900880973873196) (lf 17248542897) (lf 17248542897)) (node (lf 2072797) (lf 124804636573718) (lf 2072797) (lf 2072797)) (node (lf 14020088513050138345532) (lf 882793492458504212) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 94569074278532) (lf 963882479369502796) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 9298140893534214635566) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 1022421580158320678) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277077) (lf 6789140491931134230550) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3440987) (lf 8560181050895361425440) (lf 1105927)) (node (lf 26941189349391) (lf 1144040758115811430) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174948497) (lf 1144026463994675276) (lf 16174948497) (lf 16174948497)) (node (lf 7584211047) (lf 999917871176597592) (lf 7584211047) (lf 7584211047))) (node (node (lf 783705509597364358) (lf 3539327) (lf 936845484885508144) (lf 783705509597364358)) (node (lf 34638441930775) (lf 126457528238156) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272279) (lf 1022425976460066828) (lf 15101272279) (lf 15101272279)) (node (lf 2056419) (lf 720654009731645454) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 94567060668460) (lf 8117540274411494113342) (lf 1269787)) (node (lf 13624713411) (lf 8486466138791496826924) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1022435873004388378) (lf 1843297) (lf 1843297)) (node (lf 141304358887647) (lf 140748628738068) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1384489) (lf 112159246712908) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 9372080992216517935150) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243881) (lf 1130517867491098672) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309861) (lf 140747555176470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3457381) (lf 6789194542823244169252) (lf 598057)) (node (lf 7010555477762724118670) (lf 102266124582956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 1144031961552978006) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 675616911396077580) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 12482723847) (lf 1153043562209460272) (lf 10805715085)) (node (lf 94905178124558541550665770) (lf 131956025983066) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825607806998102042) (lf 1022425976594284558) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523817079) (lf 828740400788733966) (lf 8523817079) (lf 8523817079))) (node (node (lf 10738679948) (lf 95666438078510) (lf 1153040265822011472) (lf 10738679948)) (node (lf 98531217821732469624815622) (lf 1135001672419672108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 1022424878290599968) (lf 123710025179345) (lf 123710025179345)) (node (lf 17249050865) (lf 122052099407892) (lf 17249050865) (lf 17249050865))) (node (node (lf 12416524453) (lf 117656804851798) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 1135024762163740726) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110232232) (lf 1130525564609478712) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3375413) (lf 792718200839471130) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3227973) (lf 792721499374354464) (lf 286731)) (node (lf 12550758539) (lf 123154362826848) (lf 12550758539) (lf 12550758539)) (node (lf 14966939791) (lf 918836586618650682) (lf 14966939791) (lf 14966939791)) (node (lf 2056431) (lf 17181728828) (lf 2056431) (lf 2056431))) (node (node (lf 1812062219) (lf 3457393) (lf 6789194543922755797030) (lf 1812062219)) (node (lf 16174686383) (lf 11677925422) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151174) (lf 9298194964217533874272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057660081) (lf 1153012773467504652) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 16107044871) (lf 1153042463234687032) (lf 1237015)) (node (lf 69823216705591) (lf 138554572243056) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353243) (lf 138002668584980) (lf 16980353243) (lf 16980353243)) (node (lf 1007707) (lf 936831191234035732) (lf 1007707) (lf 1007707))) (node (node (lf 11476967587) (lf 139646903238710) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 9371783754641110941742) (lf 7047159881) (lf 7047159881)) (node (lf 811043) (lf 1022421580024102948) (lf 811043) (lf 811043)) (node (lf 3244301) (lf 7674539171474529533974) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3342673) (lf 140748226265120) (lf 1335443)) (node (lf 130304007577765) (lf 138547391594596) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192721) (lf 1144016568390189114) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315693613) (lf 1022439174492110918) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797121270329483268) (lf 3391869) (lf 1153040263003439142) (lf 9887797121270329483268)) (node (lf 3825623077) (lf 119859250413626) (lf 3825623077) (lf 3825623077)) (node (lf 9076798002144061571222) (lf 16845135932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811091) (lf 720654007852498958) (lf 811091) (lf 811091))) (node (node (lf 3825410069) (lf 918828890909671468) (lf 990910671452045372) (lf 3825410069)) (node (lf 17248493729) (lf 8264979109117012951084) (lf 17248493729) (lf 17248493729)) (node (lf 69825498701915) (lf 1022435872735952918) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153060609606975724) (lf 1044923081459761172) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 30239724199971) (lf 1008918475643289676) (lf 30239724199971) (lf 30239724199971)) (node (lf 1679563) (lf 1080959575597547566) (lf 1679563) (lf 1679563)) (node (lf 135805189808295) (lf 1022438072832983078) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211543) (lf 7305658333195195957270) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3195229) (lf 8191291205416773091360) (lf 581639)) (node (lf 34637770711055) (lf 1135039056553410672) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 9372026965513663807564) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 140752723837016) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 9060515845) (lf 1044931877553012784) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 139651667968076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272217) (lf 1022438071088152588) (lf 15101272217) (lf 15101272217)) (node (lf 1859763) (lf 1153009475066789902) (lf 1859763) (lf 1859763))) (node (node (lf 1270064576834265106) (lf 95666437537838) (lf 1153042463637340222) (lf 1270064576834265106)) (node (lf 1613893) (lf 9371909854331165917228) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 1130525562596212762) (lf 53332690018385) (lf 53332690018385)) (node (lf 140203773386943) (lf 999895880608120852) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7046766631) (lf 1135019265344110668) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 1008918473160097846) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454227529) (lf 1044959919931719728) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309863) (lf 1153030366324899862) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3408231) (lf 828752495416639524) (lf 1384583)) (node (lf 8781505959783715618958) (lf 123156845821996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482329) (lf 9298167939321234718810) (lf 16443482329) (lf 16443482329)) (node (lf 13577312605488510992464) (lf 76969840640012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027071633) (lf 13690830855) (lf 936849882932019256) (lf 14027071633)) (node (lf 94905178124557991190806554) (lf 15033204832) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675210) (lf 1022439170734014478) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800679) (lf 936826793187835918) (lf 8523800679) (lf 8523800679))) (node (node (lf 14765211788) (lf 1144009971924451374) (lf 1153049061915164752) (lf 14765211788)) (node (lf 15503794375) (lf 9298194935630231552044) (lf 15503794375) (lf 15503794375)) (node (lf 141302345490593) (lf 1130517866417356832) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162371) (lf 936856480001851412) (lf 3162371) (lf 3162371))) (node (node (lf 15637881001) (lf 1008926172224684122) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 1135026961187029046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 124807320944700) (lf 893003) (lf 893003)) (node (lf 3408183) (lf 140747823611930) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 828750296393383968) (lf 548899)) (node (lf 33538393350181) (lf 1135030259721961477) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978771065159878) (lf 9298122885732774887482) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1859755) (lf 1130524465500487742) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 3424627) (lf 1153018272770555942) (lf 11476770955)) (node (lf 16174686377) (lf 13690830902) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 126451891093604) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419117745) (lf 828739301277106188) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 84023517546404981246148614) (lf 1106040) (lf 936853181466918972) (lf 84023517546404981246148614)) (node (lf 17114325179) (lf 139654889193596) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 138003608223764) (lf 16980353243) (lf 16980353243)) (node (lf 2056411) (lf 936833390257324052) (lf 2056411) (lf 2056411))) (node (node (lf 12013887651) (lf 963872583764852794) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 9298077843139431333934) (lf 15638012103) (lf 15638012103)) (node (lf 57731139018789) (lf 1022435873675477028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 6493974572352735019030) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3178841) (lf 7969849211738563002400) (lf 1089541)) (node (lf 1062946280693907620) (lf 139646433263623) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716473473078755344) (lf 981896875664425036) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16980517101) (lf 1130522267685158992) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758505101) (lf 3506557) (lf 7231952435987167510576) (lf 13758505101)) (node (lf 4093943829) (lf 131953878499386) (lf 4093943829) (lf 4093943829)) (node (lf 1777753) (lf 1022401787203895308) (lf 1777753) (lf 1777753)) (node (lf 2056437) (lf 140747017977870) (lf 2056437) (lf 2056437))) (node (node (lf 5973155865) (lf 1008900883457245228) (lf 1044956066809086012) (lf 5973155865)) (node (lf 140750240546976) (lf 8265060173910305767468) (lf 140750240546976) (lf 140750240546976)) (node (lf 15101321435) (lf 1044959918186889238) (lf 15101321435) (lf 15101321435)) (node (lf 2089087) (lf 936838887815544852) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120682653817520134) (lf 112159246549068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 8855473078959908634670) (lf 1663171) (lf 1663171)) (node (lf 9076843046387410583718) (lf 140748629237798) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326231) (lf 792716001816215574) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3375457) (lf 8191327234213792120864) (lf 1630343)) (node (lf 97318524510375) (lf 139646433427461) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107586579) (lf 9298140915524447191126) (lf 6107586579) (lf 6107586579)) (node (lf 1974511) (lf 140754334482524) (lf 1974511) (lf 1974511))) (node (node (lf 5435957261) (lf 11678031918) (lf 7674728336952530599984) (lf 5435957261)) (node (lf 8120639543) (lf 126458199326806) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278171) (lf 124804099375118) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389599349) (lf 8117315068041846112270) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550627467) (lf 963865986829303854) (lf 1153049061109858372) (lf 12550627467)) (node (lf 11953940561512800755716) (lf 981879284820557868) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 53332555800609) (lf 1022408385615937568) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445881521099197104318) (lf 936849882931986452) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3825606697) (lf 981902375571374166) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114897932) (lf 112158239719478) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 124806918275128) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522861) (lf 1153042460952985622) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384581) (lf 3178857) (lf 1153022670682914852) (lf 1384581)) (node (lf 26941189365777) (lf 11543707692) (lf 26941189365777) (lf 26941189365777)) (node (lf 134155184308434) (lf 1035947769116541018) (lf 134155184308434) (lf 134155184308434)) (node (lf 13577312604388730732592) (lf 140746883760140) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812111379) (lf 14362402902) (lf 8117423177522647384120) (lf 1812111379)) (node (lf 1126004372998078634) (lf 138553498501216) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956382669815962) (lf 124805307432980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986798647) (lf 1153030365788028942) (lf 7986798647) (lf 7986798647))) (node (node (lf 1297089471455625232) (lf 117656670355510) (lf 1153049062452035672) (lf 1297089471455625232)) (node (lf 15503909063) (lf 1135001672419835948) (lf 15503909063) (lf 15503909063)) (node (lf 141302345441489) (lf 1130524463487221792) (lf 141302345441489) (lf 141302345441489)) (node (lf 3416479) (lf 1044943972181000212) (lf 3416479) (lf 3416479))) (node (node (lf 3959791659) (lf 1035947769988956250) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 1144037459110920246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909387) (lf 108858295500860) (lf 909387) (lf 909387)) (node (lf 3359035) (lf 738678303845810208) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 8191183119025716002848) (lf 1335429)) (node (lf 59926403915789) (lf 1144037459715145824) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978771065127054) (lf 9298140900131284402234) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9224444023323630321834) (lf 140754334236734) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624270987) (lf 3375481) (lf 8560118003799113007142) (lf 13624270987)) (node (lf 450611) (lf 819254) (lf 450611) (lf 450611)) (node (lf 119311441649815) (lf 138546787582052) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818464107209818288) (lf 140746884087820) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117657945956486) (lf 16912539772) (lf 140750239547452) (lf 117657945956486)) (node (lf 12819308721) (lf 8855220876281263800364) (lf 12819308721) (lf 12819308721)) (node (lf 15101305037) (lf 1130491477466808342) (lf 15101305037) (lf 15101305037)) (node (lf 68726792364093) (lf 792721498568917012) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6778363941) (lf 1080966174076698682) (lf 6778363941) (lf 6778363941)) (node (lf 14564335817) (lf 9298122879135705120814) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 1022413883576811558) (lf 1892455) (lf 1892455)) (node (lf 3326223) (lf 7674566193072293806102) (lf 3326223) (lf 3326223)))) (node (node (node (lf 565253) (lf 3293529) (lf 1153025968949411872) (lf 565253)) (node (lf 1062946280693858444) (lf 126452897874022) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948557) (lf 1035940071327170636) (lf 16174948557) (lf 16174948557)) (node (lf 16980484269) (lf 1044959922079203408) (lf 16980484269) (lf 16980484269))) (node (node (lf 1215980696489771014) (lf 3408255) (lf 1153022671488221232) (lf 1215980696489771014)) (node (lf 11363716799950563344404) (lf 117661435084876) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 66526963769369) (lf 1022413881831981068) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056439) (lf 1153003977508569102) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 1035922481221517356) (lf 140753058463804) (lf 12416458905)) (node (lf 5570601027) (lf 9298077842039919706156) (lf 5570601027) (lf 5570601027)) (node (lf 14967070935) (lf 84669039607834) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544365527102) (lf 140748494503956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486285992611741450374) (lf 1080976069815566412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504331) (lf 9298239972726016966702) (lf 14698504331) (lf 14698504331)) (node (lf 66527500755045) (lf 124806381404208) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211553) (lf 7969822184643240591382) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335889) (lf 3514795) (lf 8560289137286418513952) (lf 335889)) (node (lf 131403519221927) (lf 1144052852743716988) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728659) (lf 8855473100950141190230) (lf 1728659) (lf 1728659)) (node (lf 16040911023) (lf 140753059471464) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 442375) (lf 8560226095687728234544) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 139652339056726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357961290) (lf 1022408384407977998) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1024117) (lf 7674638246268285353998) (lf 1024117) (lf 1024117))) (node (node (lf 10805797005) (lf 95666437914670) (lf 1153043563685855302) (lf 10805797005)) (node (lf 918844288368394372) (lf 8855446056262632734764) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986944728738600517664) (lf 1130504672277626912) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304358904033) (lf 104457765879828) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11879653543) (lf 1035945571099918422) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301381) (lf 1008923970718318646) (lf 121510062301381) (lf 121510062301381)) (node (lf 131957033582792) (lf 1130517868027969592) (lf 131957033582792) (lf 131957033582792)) (node (lf 3178801) (lf 1153009475872096282) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1646737) (lf 3342697) (lf 990882084149493796) (lf 1646737)) (node (lf 11215841098488869093392) (lf 102266258800686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 1135026961187274842) (lf 1761367) (lf 1761367)) (node (lf 141303419363537) (lf 6051252709085342334988) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5570256915) (lf 15033475168) (lf 1153030368606601272) (lf 5570256915)) (node (lf 9224227823600260169882) (lf 983140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 124806381305876) (lf 68725718605901) (lf 68725718605901)) (node (lf 16577781975) (lf 1153040261392826382) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297089471455625232) (lf 123151745204231) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416071) (lf 963865983540707374) (lf 5436416071) (lf 5436416071)) (node (lf 8302034753247350751392) (lf 1130531060557086752) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178761) (lf 140751447654420) (lf 3178761) (lf 3178761))) (node (node (lf 3959775243) (lf 119855693889626) (lf 3959775243) (lf 3959775243)) (node (lf 14027415695) (lf 139646433263670) (lf 14027415695) (lf 14027415695)) (node (lf 614443) (lf 118753900298300) (lf 614443) (lf 614443)) (node (lf 3506491) (lf 1153011675298037792) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p33621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224443352c389fa14bc90e4795809222a43ca80bea58319342d152bda57a10e295fc82d110e1f0a3c1c89d0f0601a295ec82f02ee20143e252bb90ca2294459483b913a20ec26252b98276021a95bc8370f5b22a43d648959162225435947858f0a01a294cc17725321ec295ac8390f4722ac3d152b386062cba958c30316654abe1c384c4a55b4a543c052ab90762274954c7c102fd4a9e27f84fd13614a9607a811498b304f408d4bcb98de14cc62c478d82ea05460a8878c971b0c4c5c64b8797962e1c60547f1914a1fc2951c6e12543229444bc8970d654a7e44e883aa53b1ef494dc8a90f294a6644e87c0a52f0c34605529591561e32949c14101da021a948c30f170f0c445c3528f80a24a3602b841aa51703bc043528982e60cea943c78d11561eba4fac9f513e6021a942ca0d141e021a941c7f90fdd1e163c2810d110e1e9a2d4c0690b5220f2940c83b113a20aa51cca351472021a93fc0e5010d49f60a18086a4f70a6414b8086a4f31964136447d8e26149c8c1447588ea1aec23e52698e2e13cc278861124d149de38a86fb0cb61d4a93ac711061e2172396c7130e59465e38986e3232d0bde17b87529067229441945e188b61782939d1550b2e422a938c0f1010d20064038800a4df0a1c134526d850e09b28fac7f310e7224443948bb8e220c3c8fa473b91761fdc386873b0d5a0b9a935d1bb115949a63618758a4cf114429684dea47b1d7491e526582b60bea931c15b23194986377864d0e71483e1dc861e908b2114907525f8cca187a92ec6370ece1cba92dc43f0835485e1ce8086a2ff0ecc22d850d09e90bf638c917f05fa460415382a9242d1ee645487b8a4b31f0c92bc5a900d145fe38c861d041a083c8bf449188a2124292ac4c70b01494e2d685e4a4a318e434c42f78d8a0bda927c6490e71221632c869e8c032214300524d8c76492e1dc9226915f1bf43a843b58e321b4415382a9076a13da3bbc777115d481638783ab0c6248123bec77d115a1c8a17dc71904120c5417d52498412187a421c70f108a210c9075247887a15fa922c6bd0da211da920c6412481490e1029241817208ea421c8430e721df435288ad0e4148fe45e8842a41f1c3c27184e10bee483a39fc70d0e7d48f638c91a78dc6469a8d8c719236148ee32a8756a473195c8f0485d8de61cf2422c70b117622fc3be8777115a211491c47798ef2217291cc4e309c217bc3538720a46f040409052358c921bcc39c52338dc611da918c27306654876319921d0e7148be22e845f006948b638c82fc89671c6418b8758895b12cc36184aca457194438686f306261cea914c71905f5489e32b861ea44b0eec1db8034a4471c3439087dd24431c34377864d0e75169e2c585a6a43f164432e83770dfe16e2903c3af240d48763ee8726a3e316442ca81be90430f548f888210d5e22063be88810c01486e30088ad117a2202425c779109548664588844a42f0efc1dac3bd00690ec61da83b1006946d68da8844a42b18fc11b52138b7a1692908c8711181483e3558738a41b164c2ca8034904b2244412520b8ce222bc458888aa413461444452078c824782902c8bf0eee211445d877d115a13fc39086a709bd480e32492018e1a1cea8ffc20904d947f605e841a8fbb47b445d477b8ef61f72438c8a510e147ee0fa827904a147e6309860f05ed220e4418600a3ef18044248891110947d615282e6a3e707e415282ee8e731c3439c472d8a361b8c39651f189be0f5442188bd104147be42191ed917a22b23edc8910fb51fd60de865f03810b7e16f80690fea16a6443878484bf01542d4825f037d47ae02181dd031a069212dc05503be096c0de51e98f46054645587be829f0544006814ea3cf034c0ba51e58d8a1b4425551d5a3aa40340ed9012a3ab075c0ec9020a0a316b41cb91d4a08b077c0ee8236a087410c822838520a1478e31c85e2a0834104823837d208941061c183892081410e1c683892085478638c82050c3d477e32e83af0c3d4776020823307ce02ea8eac05523a9476e02a81e1010d4766100864123af0ecc30f51d5838200cc1bc51d380ae0e5c04351d1a0c619b4829505fa0be1d2c83151cf86460c7c80a51cd9e621d2c79651cb8b221c5437d86d2a3930c84195832f21a9471e0ee8055031a07028e2c25b238701540ef81c2902b22a440a51c18cc60c643a951bf8742021a8ded1bd0e5222b43be87f711260b9c2fe86b2a37b17b42f886b305ce225c45287faa343116c28487170a6e46828ddc8bd0fed46e638682a50de60bbc8cd873aa36f46942ae51b58eee22fa233c46709ed463638c918ca36718fc11d42eb8e1a0c4432881f90e7e466c17551938b121b843179192a3630be417d86bd0c161cd28d7c7b1113a1e628d6c14702d546ae3898609230546a638b83b309e9469e2938730a34b461442b51a38e2e118429f91a1877213ba8cfc71708c214fc1dc84f6a33b1b7c31983070e45466e45f87f991621fe28ccc2a105cd465e293872ca32b1c4c2938734a327067c2ce51918e320bda8c7c70d108621143be8777115a22fc39085eb0e71463610282faa3170b5c38351898e1a19440fa873b230f180445f88839162220a8c2c8bd1175460e3718734a30313d436882fca2ff13d4233c46508ce00d22f0c50f09dd177e2ef80850bc1) (ReplayFast.packedGroup 6 0xba6391926b05d14d9632d86fb072a0e8c2d84eff8cb61bec2dc85b103c617a277bcef71dfe122475f536388b211ca9b0c1e303794d7e90c84dea6bb0d4c4098068a6b7027420d53598e064d5e42f889ea6ab416482484891f494d4e42586b2a6a3026c063534f8eee22829a6c101269704ec08d53498db216fc3825347840a48b29a2c865108d47ce0e787828fcb1e043f28280a2fb47cc8be53439f9a12248a55341a3de1ca299fc51f0b0d4cf61049190a6770ee422d851109dd4ce63b88796822f045c99bc7ad0ee90a36146828b010d4cd61d9850d09dd4cce27d83ab111d4cc6286845b09dd4cbe27d930ca65b0c64995c6630ead4ca615082eea64f1404992c6310e414c8e37e91c0a6431b5c98fc63109fe4c5c98ed1ef0e414c6e294863d0e654c6624b84d0a62f114427f930d8756137a973c6610a7a1d4296dc6fd0a8646f2968c1e503510a4e1498291010d4b0e080811aa5830eac27152a58f021f941414463895a12ac231811aa4cf12ec381521d83f20bba8fdc1ed0bcd10663088418a15f42bc2d0915aa3e7444c3809174a39f0d141bc51bd8cc21d428dcc5bf0e05466604f877490431c3c410518180724b4245ec70b243922c638591bc813b014404e48ab8e164b0a233c71708cd0bde38a82f691531c648c048a5861e46e2451c58b2619227638891989137012c95248998b164b02449c63b25b5224631d92e6911f1c3c93348878c9647ea43fc30d23e52176386885c90f7057c791486d8642473a2ccc5890b31168e2c585a2834300f40d04353807e0d4a1aac03f06a902ae01c80aa815b00e405640af807202ba08bc04b022d045602581148227012c08940c18092030205fc049017d030e02480c2836b01340da41b7809a06da0d9c04d03650d5e01f8356837301340dc410d807604321b2c04f06c90d9e027836686c7013c1b1436b809e0daa1b4c04f06d11cf6386873c8b4b162c2d248639162218a3c3c8bd0f0d217e45e886c906322f44184773910e1dca408c88710211f3644387cc8f23221c3c8482d910e21ea3f1c8870fc51e6e443879a9037221c4164819910e206a407c89d101d1f2e44e87ca8f6322743d847a5913a1e92403c89d10311fb640387ec8faf201c3eb483590be20d2413c85f104d1806448860090fb22444474343914a0d0a432c8a511451fa645287e890a322944324805900a2142409c80510252156402887e90832014420482f900a20ba40fc805103d214e42a887c8fcb21543f247cf90aa1f3a3e3c8550f8d1dc64558770909f22ac427480d915620323ddc8ab0f75027e454809e901322a442947c991521f22359c89b0d651e2644c86b28f0f224c359434390120d0a034c78900d11e063c380688eff1e0403447758efe01a200cc77500311dce3b980188ee31dc400c530983321672909c6470b16484a173c71105cd0bbe38882ee85d31c4417442ed8e220bb2390c70b0e411ca638587288e4f1c2c39347418e1a1d02271c70f09c5139e38784e689bf1c3c26f44e18e1e1382272c70f09c9166e2c4859a8b3b16242ce4c5980a63162967c715259d4b262c892c8a5f710fc97d52f58c724bd2921c64124854b8e31c92e2a4771c5491d525d8e264972457c715115d097e0ef825e8feb01543fa51838e26460a8d3c713234d48561029214a46f014c91b505183c641428eec0eb23b9470638a91c0837b01540de41bf80aa06fa0e0c0550381071602a81c486f3015c1bc47558e2a1d523a9c7150ea51d5e38a87568ea31c543a847598e2a1d620e1c055038513ce38b84f289e31c5c27842ff8e320bfa27bc71709ed13be38b84ee89eb1c5c27a45e18e2e1782398c7130e610d362c9834c8b7316442dc411d80a60472090c0530241047e029811e818f014406340bb808202ea08dc053023516de2c885b68b6b16442da45b38b2216ca2d8c5910b61068e02181a28353010c0d441a5808606920d3c043034d0d7e022835e85f31c6417c519d8e16467239ac7130e691cce38987328e5f1c4c39752f78e164c228bfc71722fd4b6602192f6a3e318ec96c4e8d80aa47c23b7c21b042e3a3204fc76f00310276063809d013e187a1a5c3790b260d2c36953158da6042c0525313a05e44b42ad9132814b185c30a80a524194c4684890b505923eda987c17102d6025405d530d8c9a1692985c05100aa09aa984c70f0e22307a983c62f033e0882982caf70a5e2baa981c05709594c062c4858b19314bfe37786f118c12eee328864d17754bf622c8478a5f7195c97cc3af08394bde037802503494bd632b843f0d3d1df6385877ca5e74984978d18510c14bbe2c5864f0dee4bba976c1f906224bb2977c1b10b494bb6328873b8e161cea975c12f05bd4ba636e862b0e471c2c39152e7852a081411c52e5a0de3ea416490648fab22443ea52e38082011422483f88e4b1c2c392519983f24662970c27304a147b632b84430d3d1cee39191ed0e754b7e29987388fef010400e801b02e2059c274815c8efb1df43fb52dd8e2207e418682e6a5b70a5411f486785721fae43388910fd54b6602080430512080411c47d390ca22943e952d78fb61ff244bc8a5089e225a96ac19f1b194b4e0e48db4a55b4ab403452d180d24ab405752cf8caa1d4a966c65708861a62965c6570d354b2632985b2a58f1964147869aa58b)) (q (ReplayFast.packedGroup 6 0x55401a4c198c921b9c9004c158a6614bc60a4c13982614c460c5253872e494aa87c04b2a1e3afa2d4c5a90981543e0268ed9292a47ac7758ed5056a3ada929c1e324a512a61dc841c8947128c25486d2aa1b07840e0550b831a068aa18c451286154260d291eb03d216caa83c2a7041a46429b0c5b926c216c2a82c641047941e683c9065059a3ea2a5cc6d92971540e19b869706651a3e07093508d071a3c341861ea9ff1d84a7f43b58da20ed2a80c61d041a083c23354ff862e48eaa7ec2950d3553ee3799200a96352c444f536d83ce06a29a0c47907d611da351c6f108a21a8a98bd31709fe4d028f7d3690e711a8e27e936c8d431a8c30186a089cb47bc27254f98e424d3c38154f7853e1be43c354f586ee4fd4a7684b50b7231640f1802f037953ce1b08423082d53c609d811ea9df217c45643bf916a21f433743b589ee0efc1da54ed86ee1bfc25552df8de24b7aa75c783255153a62e68702a9cf0ac42cd54e58a46460aa71c50f2305538646088650e05231e40088c72401537ea5b859aa9bb035413f80ab252a1f82a6dd4b70e05536690085f905cd535e38294d590ca2232a69c6ff0b6122be32a88aea9a3067c3c492c50b35533ea0b9200a99b14f49b948698b320f444138868a9970a7c3c354c9873a0d7aa63c6490c4e109c33754c583ee0b9aa61c18d0379530632486e70b9a529c90054b3a966230aa5fc863111550cea1988c0a97b17342cd94b70e0952ee22c84d0a97317342cc54b790c62282a5ac5bd0b3152ce43e8670a963461439c54af8dbe0c0c39154ada4121ce2984c34f261152ae0ad917ea95316848bd54a7a41219baa52c44d01ca1082a51c0cd02e9477e8ef8378a943041408186d2a7cb0ebc33293e4a93f0d8c3cfc81f0f3d0fe606880ad0f1e201c1b143f187f218241f8549d854e0834916549b86fa0cf4086946f06a552662d081b4a92f00cc1af54958276078417047d18b4206d41b4881f0fa1524e3d68112a92300e406b8774a91f16ac24e8378a91b034c01c804b01ea1e12a45c14305c11a1e305861d07e919ee1d0844d0d0e19ec30f548980ce018c02f92aba5561302a43c3a30bc9521640687a300ce018c0868015033b06741aa5483903e1eda20fc33d06a5106620c841ea903196c3ac547f8ab645d23c9c35310261e4aa3ec5e728f70204268547981e211328bbc07b09a142be8579176a8ef0f9422643db87b61132009c113002606caa3ad46f02194e2e28a938aa6630ecc99852f98cc24be2a39c6b50d8611daa38c6030c220fd29f2c64127c951be40987aaa8db0504268546b811e1e52905c625241551a61c18782a8cf182430e823687b70f6c1f3861ea8cb11ac23886d2a8bf049407a810d28be02faa31c3af07e9518606f9436a8bf1e943cc545d820e1b4aa2dc08b017d516607a810ca8af03d4a275455832206923c5c0ab0f2a1e2aa29d4050219514607b810ca89f226ca26c7af28971e8c0865449859206240db54438116510aa23d2950f2d511604580c0a88702fc3cb9295015951063dc878aa87f4804a1ed19b05cd50ee0f281a4a417482c390540ba44a502aa1cc59f0bc9485e0229216a86f024c05d5435875e147c9b7543390ca1c129bfc53326fd50c637584bb0a5a123aa17d131224a154c814542d8bd64802a15c70f0e1a3202a14c787113d22c627e88b0a84f4aec2cc54259c0e153c6fe5423819e03348085421811e02fa761c0db01a23b0aa0fc7b10225507601d803f007a3cd221bc03b007e3ac2218c43100c210daa0dc38b1c7d50663779221242222628e7c391239d505e43288c0a82b08b40d154139a320adc6cd54118a4a11daa07c73f234a1582a06c139023d502e32e861ea813075492b5407862e0be491486c50c261d4aa02c7910f4d500692b9400a8071b9c39e5401907a130a9ffc10102394ff635585f709bd4fee14f82d0a7f3231445b873f0e7a17ac3528720a7ef18fc39753f58cba1bfc1bb85b0a7e70e8c2f453f1833e1b842cd53ef853e4a829f6c30311394fae31f9196a7d31ba495053e7840209b29f2c2010c3d4f8e06980aea7c3067c15c53df8cc60c6c3ac53dd8846106a9edd1b509c54f663308756a7af489430f53d58dbe4c9a9e9c7210fba1cf28fcc7550eae1b148fc53758cba4dd29e8c5fb09bd4f3e36f93caa79b024c01a538d8cc64e329e5c6330e414f263288bb6a78f0c549e2c28706714d063189340a7871b7c9e0d18f10894efe90892eea77b1bfc2d951f5a3ea0b3a9ddc58b0dee4a829dcc20f24514ede2dd85b2a76b1b7c39253b381721904100828704754ec6090923702060be29d7c78711594eb63578600a4b349640ba53ab8f061e629d4c6610ea54e9e0c18086a74b1b5c99353a38c3a08ea9d0c13d023d4e7e03f835ea73b116423b539ba3de138a9ccc35b08e54e5e3308758a72b01ec2265393877213ba9c8c66108394e3e09c811aa71b0c643ac538b87664dba9c4c2a105d94e1e31f8734a70b11ec0a0839b09a14e0e1029190a703212c462873ca6ff1b9c36b936ca6fb22fc3bb8720a6f718ac36e8720a6f314a439a53778dfe0ddc22c84c709554dd61bb8416a6e71bec32d8750a6e30c5499e536f8c8202e41fa536da31e137c2f785f70e421f7439c536ba30a137c2fb8738a6d31f7439153678322068a17ec15b05f9) (ReplayFast.packedGroup 6 0x8fe0798063021a566411f95c1218d580e1d19436847f0e04b014235846a182c11f5621a936035cb0fc3c91d2658760b290caac371284afa5617805e585ab0cc04f0f09585e027804d218a57ec848561581b604b4079855b2ae1111622284d0ac27050407795acac23050480781432c1f03cc087952f022611fc8289310ac1b03243c2560b80f6563c0778e930796431ab04d00f01b6577606695dcac0f035c863560586aa5804405560389121e84b00c81506c557fea418366abdf1ecc40c8362a35f46bc08954378282563a031c02f00c642d40e9943720d150e60b1810a80c7018c86781d520d200bca1bc1c703490676a1b90c880c700bc0e38063218a57ec84881c9034a41a2031c02f2bde3edc0e3948b2192122403190c3034a0b84834808328720672031c1c700ce018c02f95fe8987130ca258838abff0e74a4590c905c201ec09f900f2556156c2ab854721a2431c865869107be11320cec33d00ce12241b38817101a0672afec1c10fea16c2afdc5ad038157e62ad8551218e100486655f7867a0d8a0cec067033957d60a183a32b9157ce0be900ea927524c0ba55ef838e57bc85a813b05c157c623f811eabdf07340e9909123d641a2af6c02f034957ae0e09090abd3035c1e580acab6f1c04adb55e7811a02b2adfc12d2b7d579637e8543272d56deadb90b4abc70dfc1b155e183de021aaefc45b09e957661e683cb219611b486155b7865e4342a1bd5b71fce57647db80f9286e434419790b52bbe0ca416390c0abbf3d2caa2c125289a5512aeed0c72bb7101476d54438196510aaecd4372baf050408f55d18792526aadbd4370282057c0b08e932b6e4ffc7db55b79e96432c0a0804b01ea049408687a710361e44ae890c701ae0f34056808b1db6014407095b7082643141bf949b0f0a430c0e380450736021aadbd0c72b6e43342a5843306f651b2ae8cf4b024a03d408687a10f5a226c94d95d1219a102476d95d58116032c05f55d1891a43142028edb0116571e065945eab77104c8625437a01e571ca1b8f4b2b765744ae58fb72ba703d4ae755d1a01e571ca1b8f4b2b7603ccae7c10d28ef1e8c3df8174a86f1494adb8dbf1b82032406980db019a3a4c8638edb073e51dc04994370cae18ec1ff861f0402031aae6c14323b5571e80790cb2b8e43342a695b72b9a036c06690c71db605acac88fb715a61234ae055cda01e432cae390cd0a9a56ec8078f4b2ae256fc0798fb72b9704f408e55c7a196403cadd95c70ab2431cae6813d1e963edc07a810d0f461efcae58174ab9b403c86595bb2b8e1564863839f2b9356dc26855c7a01e572486395c72b9703342048edaab93403c06d95c7a01e3d2c0b595bf2b3a3edaae2c7bf02fd56fe07a9570ab7b0f241a955b7ab6e403cade80db218e15dc86855bdab6e403cade85472b7e05daae1c1e923a5570620290c4ab7f1efc3d184c72b7a133c7a5810d01e603d408e8fb6ab7b56dc80795bb825a3d2aadcc45b09e1248e4938923010d56de2bd90d0ab6b0e7c2bc84d0ab670334ad8c799284156be0279468ab5b00740118086ab57064415540218036008404355a9809649621a3c34706bd569e0f785e4ab4b473cad1c65d0b65009e0f4804501d60f8c1af8027005a0d1c04380bb099e08ac33d55a1825a5142acfc0970132187aacec49b2b21566e01d817f0f7e1f043d180098f0600240864ec581b60344762550b83ba542a3c2c03b0f09566601d813107161e12acbc33d0b420d92acac51b2b271b8c3985591827a4ffaac7c04101ce021a205c3ff0816187aac6c39f0aee1132ac5c353101a205aa38c419075e105ca3895898cca5552ac3c6d70e45098e2a193de84b30964131861eab0b03dca4d55838f420432ac0c489022955fe1ce85e8aafb155c9555299824e03e494c8112aaf703dc95ac131021a4ad4260557982023162abbc02b018d55d60929456aae7206492b800506c555c60bb91e9021946fe07891beaadf00fc1c39256aadb023c060556b891234da431c59b10c621baab4ce4d0aa23962ab3c09b241955966a3855b1a85552eaa58d891bae0adc6804ce9819a33a2ab1c66d1ad9558667b81311ae1465631f86b92329551607a81129c4b16f46244e239c4638941c28e3ea5a755149698d9aaabf1a4c2ef555d826a04b4688555b8c2e16442ca9045038155663d3810caaaf037caaac093018d554e021804104795546069954f811a02aaaa6c5952875552eaa58d05056233eaaa5c2b3056a3632aa4cda5056633f2aa3c5752a3155160ea81cf1b09388e1c683891c45550e06980db199155063c18799017d54fe3068615082d54f671f855b1c9954eea6a8670aa73548c6e781cb1b69548e0ec81cf1b3d39261ca95229c77392471a85511c7539262ad85531c9154de688855b1a19530631194c0a56f045495b84c0aa6b032c92b5533a53603020a8c15102ed524ea4987bcaa631654a894c8daa6232142e68c8caa6316fc2e18c869acf165c6b3552f824e0452a96c04f009634a2a95c0d9254954a62c885950381549e2ca952583d20692270c52d08a21382a91c5910b26125c1bc55219c9e390c2ad8d80aa3f0f7ca8ec39906bd546e1cc80eb07c61132a8cc0eb28ed545e8f58268aa2b0e4c210551383ce0692a88c12d039e52320acce2f1c921224699415582b2))) (q (q (ReplayFast.packedGroup 6 0x576c862421f843e43140649253002e433c20f90c9071e0d0c7a580f3004600741ab8087027604e485a900f0e02036c06684c3218e3b6c242840921990d5e00b90cf083e43241c783431e9603cc1ab90c701b6035c8078e9302ca432c2aa810d0f562104adb84c486af020c10f90c5002e433c20f90c9071e0d0c7a580f3005e0e64861833d2b0620541ab84a306cd0d5eaf89252843f0d0c7a580f3021a03249298017219e107c864838f0686008c00e87ab1082087c8618391010e04ec09c90b5201e1c04afc84c4843f107c8648f4b043e403cb0a95dc843f1eac42087a71022206c9298445219a032400b90cf083e43241c78343027256b41c990c701ae153c74992af043e0d5c2e68430a4a7005c867841f21920e3c1a18f4b00c603cc7db804b0f0a513c2438489219a11148624823a16a1c042614793903e01a22d5d0c1058e42d2251c59f0b4257aa222c4010826431c0688eda883f005c8678445218e0e3420f900f01b6128c862839506863d2c01d80630f263edc080813d1fce56b42d58edb00924eaca10479381b6018c079804b0f0916ae06f900f01b63d2c01d8063082643342a985ab1f6e19ee08081668b57012ca754445894643142028f4b083e403c25190c5072a0d0c00b90cf0046007476d84450b56021a2d7c38924b116ae8078edb019a01247a585ab1fce403c06680491e9600ec031816b08da56cc86183890f0516ae0a1813d1f6e0e5403180f3006236fc6e0810709961e14aa2837907124c4486185af28c911162228fb701d63a4c04580cd28bd111603d8395093e1112251c0291e96107c80785ab218e0e7c011801d005e36fc6e084a30192034c06680871d263b6c0a190b5056a41a48ee81a30456102a2d5c343002e433c7a58063083e403c06d8383009e19ea251c04f00c6005c867838306863d2c01d841f24b2403a20fc343002e433c7a58023003a050425190c7083e3edc02585ab218a4e9c079839b218658841c680630cf703cc3c245ab883e3edc0258017219e128c863838d02820d0c0318023003a0e54ac780871d26032407094911db64a6ca2d441f8282008c00e841f218a0e5424f8087030a134220fc017219e128c863838d02820d0c7a5806301e6008c00e804f083e430c1cd960d010d107e02781011fce0e3401d8063083e3a4c04680d7255a57a220fc1011fce087cac243439e96048c032812d024a04c48078fb7219204047f383431d26023420f90c308a6431419e83f9218e128e1cf961288a70e541d4441f820636fc6e0839b28ca1284ae443f987961e4caf443439e9604c4864812d201e01940918017219e008c017958f072a0e6c1cf90c52186431c19e821f2b160cf4acb83652122167c0e0421f8792587200bcf4b0046087c00b812d0262403cb0190c8802f087cb0b95ed20d23d2c01d806301e6008c00e801721920e8cb1380872b92032406f80eb08fe3b6c863944d11363edc080849f1fce4314047837f2a81005e10f96171e96018c079801d021a1e843d387c910220fe422983c10686430c1c3956f083e0d4c8628017072e474c92985e52122167c0db9609027204fc98844539e96585c10f80f3096e018c22990c72b32036c80781652196128c1cb839d218a574486144a3843e0594225847488a757b410f8f4b2c2e0fe401480bb28ce03cc08687a7096e018c1d0844b218655bc01480bb1b7e370423a81650a3a403c33d80cd0402031c76d444b80620d7a1fcc06301e603240759599218d0d0e079810d0f562104b0b806300460fac1f190cb218e56641c580d10aaa032406d8edb0982485c80781391f6e121c24495bb219908feb129068843f3d2cb0b8e93043e0d0c8648131089603cc08687a700c600c41fc823f2b3255bc8639623218508fead690c90262034c06b80cb201e431c11f8eda8897018c079837b0742581c3c243f981e604c408687a72c2e018c01880c92b3255bc86390c30bd2112c1af4343ac2e018c0798023003a0e8c23890c306863edc092810d0f421eb41fc80872b92032423f8785070a431cb09952f201d0fe609280630282584480790c506fa52321a1c3a32c2e018c0798023003a04f404380c906861e141be90c50753127cae4434382023f9c046801d0746008c09e808700ca04b4097900f216a584cb0580e12bea431c76d847f093e431419e83f8843f3d2c6df8dc1043e0494098812f1f6e432485a961b2941087e7498f4b01e6008c00e810d043e032406980d70196403c8638edb0742584c04390c9047f04e4ae08fb70f421eb40799580843f3a4c0798f4b021a1e9c3c887a10f5a585caf690690076018c0148023003a00bc0188dbd1b7e37043c2837b047e523c25b9599070e0e0486390c5245e11dc27c84a329421b4c7db81071fce57ec04690910156062410f877307520f44411834308a60452251cdbf1b821b142d58379094610147db8edb0116517aa47cf4b2bda41a4749823f2c2e03cc031878506f604343d087ad2192523c86195d908da431cb098170a91f0dec07980311b7e37041be8385218a431ca4796132942403c7db960f2a5e11fcafa423fac2e03cc031878506f604343d38791004600740188dbf1b8202b4008808d01163f9c76d81010212041c7db86d3047e4324a4790c506fe431c07280872c4f050cb12c2b52169588e2f4843f06bd) (ReplayFast.packedGroup 6 0x48b2b0bc64b0ce158560b880e9261d128e1c584a300d10dd602b83750069217e42f8888a6b7184c30b861d26b5584e2e18c9aac23479462c84b4aa031ba432385c30b4a4d5c38243b5aa020ed417f535fa5be1144299935f117d583e14a863b0d3d58360fc82a503621fce16782510fb61fcab05d2c510fa166c10b867088cb18ac36e859a877b11941de84eeac130ecc05c864107ed4e6e1d584ff27364deab03c205046d580e2e695fba8663062a59c6490c4630642e694b2abf316fc97742898cb20804144863b04d247ac11b55f5840218ec30f5435887a50d2af9c6e10b9a570291cc63b077248e2af6c6412a0a50ec11d54d7a9ae19c2af5c62f0dc21734ae094b727e157762e695dc90c7188c2de88632b91577618995c12bb7505c60c55d9860e07d413c919d260e1f5c45c5369a6d248028fac6f7036247d4ae455d1a95e49ac9f655c98b7a4bbaa62c2a106025312ae0c2d70dda1c12acdc12d2b350f6e07583daa8171644a054821875620828c3c70d230d028e30c80a2a6fb18949be558f8c4a563a013c39f004d55f609a957caae7013cab9555b8c0a556aab8c12d2ae10d2e02b834a918f1bcc463544d871e51321d4c6e7075130562a695be98273054609548d824e5232a51c1332945521e0f79486a8fb0e8ca3e55b7854a56daad9c65b2b6553ee32494faa4f3014c93c55bb81a25082adac0d1017d565e1c49596ab1304b40865499839e52629a4c6e92691523e09e948eaaff0e849455533828256d2a61c1e92afd52e60f195fa84c71bf413154458c4652e2a11c0cb288950560f294149d870344a1148a381ba3b0a44dc6ef11452266092889a90ff1bbc44c47df8e2221fa140c0cf050254cc3ef476581be5622396c7650e5907760ee94c2aa1f0124a8754818df65202a72c63d29c9231e18788c7117556de0fb830f05cd56ce37d9360a30f162c8c3922081470424051815ca6fb4df4a7d558fa6d253eaac5c80111721c92ac2c205062e0bdaac1c4e3236a1d02ac0c5eb0be250fa93ec1eb24f955be1af802d017555160f281a2aa830e8434a94b583da17a2a47c4a1023951ae1c580dd0ee916de37f85b6a8bf00bc08e545d8cca106aa2dc0f702620432a26c1db026e1e0a005c03f101e1e0c0058352a897038c9a854478496022c9d3944701814eae2a681772ae21e563de800d0f294c4677f85de9d2703ac74951bf83da46fa97dc0a30142187a957c0ef08994a2e34a91faa507195c1d786390c3d49e609c928aa35f0a94169928305cd45de37e92cea193055c0a9920ca18f18e41d792fb218b0964861c0e301391cb631b872ca123508407c91aea01f4a6c3d680bf001a044a137c07f22ed099e137861304cd22062c5864711013d2e29e8bf49db7182c39a4dc1a72e0ca48de48a5876630f2411c6232969130e1479278888b1894a5743a98dae47ba11fc1f91149067607a9544820b0494a2c4065894a0472031c761259d005e00b806308fe06747db8081023d018e7a580171db6041486183a921923704862823f00ca3d2c01d8017010a018c0798031021a130c3d387ab0e02210485a84c103c242440269257088a43342a78549218e432c1ef835e820b04141d490c91e963704862823f00ca005c07981e7104504167a5801720d24c442dd801703e241a42cb8dc1218a06747db8105094a43341d490c9069e434423a832f201e154428e8aee820b0ea40ce8fb7069e16ec6e090c5020a005c0428031255e430435a8478a55f3d2c957801687533704862819d1f6e005c0408085075108fe0ce8fb7002e0204042823f219e0e3c1d490c8847f3d2c11f80169d270f8c05d4dc1833a3edc00b8081010a36fc6e08e9307020df486490c308e2572425094a0a6230784b124e939e96005c7499091255f0784a2690b4a4a7084c0d34fe781e60432749cf4b002e3a4c1b485a11db7433c11fc1e903de08fa749c0651e9603cc229d44b102d01960ce8fb71e9604047f38017010201f404280630052019402e8131025e432485a81e108a6079c0f79091218a41a486785a10312572423f87d11db6023c05f879f06d11f4606382410fa10676957925308fe3a4c0ce50c1ab460de2084c10928b93a4e929804b002e018c07984b70912121c86290cd088a104c2008edb218e0e2c9d58fe71e9600ec92b87830f861ecc3cc8113017e4c4404581e11d26424416690c10646057c98995f2a89f0f349d3c08b274d4c4685a9253090e433424490c5002e1004863838b00c6012c2228f4b0076495c3d9810f01e6044c988944d83ba0ad483453aba4a6121c8668489218a005c20090c70716104c76d84450096043c03180f328421e643d88783022600f483481e703ba4c429d3c0cb0159494e92992af824a3d2a929cf4b01e6513a3c8c03f070a495a20fc17706af51ac3de4343872a021a10fc1272b51005e03180f3004600747a58017219e0d0c20f90c9071e494c10f835702721e4486380ef010e0e4cb0c90c48f23494c1ab8139043e005c867841f21920e3c1a18f4b00c603cc011801d0f0a04340278049000e002c3d390c51db61e4440880e1010e0e4486195e92c3e0d4a1abc21f002e433c20f90c9071e0d0c7a58063201e0d5c863855b2b354ab602794ea894720bc21943579e96087c00b90cf083e43241c7834300c603cc3c2804f0092)) (q (ReplayFast.packedGroup 6 0x56dc5ae489790ca225aadbd595163e56dc57744bf8bb2175c06c84beab6f1b641878c19117e1fe446186490c5256da58fc30f234e539423e87670c7e2c7c6208b5316752c7e2f096cd0a5e49d445f87f92432230443287f1118611f431f8621234e1d9c18782a507564cbc357965d298a2c7ab66d1a70ece5654579565d8e2219440fc860096a71b6415282d7033e531418096db0ff517862f0830f0dda0a94388965d1832230c46092c510ca1b8c293847d0c7e2d4c44bc5890db2225cb75565d8bc2469c3b38ae696a75b345a944bf897e4962b21c6db2b8106be37682cf05a21c1c0d7812b2c852d9635784dd16bf1c440fb86290c010b6e1878c1911864b1446086ed054a1c442c486d92966580ca6094452542037416d82d9085a0cfc9ae45e1ad96145caca86ed0dc611f422d86090c7e178427a852b03ee49d446188c1258a1fc44328b5f2dd629c25afc6ed08b613d40fb81f9061e1cdc1528b5f163f2c7c5b286d90dda0b5cae08707059e16ecb2e84bb03565bd45a4560b865205aaadbd60b2b6d462e25d918aadd75114a74834f096e11caa74c6d929d156563b49594ab070e6c23d51eda35a0bba3fbc187088614742c187f70b0e1334b7581430cae0ce48f686a1063a182430581ef2616021cb4680c5005e5174a5c826a8bff0bbc2fc85ff2b052c860fb8b20a4ab147492a56e388865b8ab8bc5d306a55c561a7847aae271b64316859aae234864271570f898e14e42be570d8dc64972b85c201046d4f9e143866527cd06860c481a0ae1312ec2ae57078a5614cc584937715b95c162fb84e6ae07187413557018dda1b5c9b456e38a165b8ab7fc52f265d1f1e22d83b909e906863e787c7036a4d240d056fd884e5302b7dc37709695be631b8767258d5b8e29b8582a6d30a9418795810e465b8c9b456f7881e187ab7ac6ff0cbe16cab79c07d00f60b82b78c227045e187ab77c33b04b60cdab76c6530b695bae19d8337051e0c7211fc651047d5ba6b3f8a8aadcf4fd455a56518e0619bc25b965089e7056c27956e58b8621fa9fdc2d727f54da6ac09368adc722b42fc91bb11755b860fc8728a9a7197ca69567d8cba527437f967cac4315041dc96212ccd5b7e08181208e530b9c9358728a3371d8496d4b5f9922466c5af558f8c92563ab1ac65b0df658d2b05c5cd2c155b761019524adb71fa415c56d98a2e0bf2936c66324d95b5e0bd96d58c4a1c828fbc58b0c9e47da9bcc63d26f15b4e03d829aa75f16249d7937aada3011402083f6a5931bfc96456cf862659bab66d6ab1831466e0fb84f5861e0a9427784f50a56051c8cd873cad97145cb5856c983621fec3f882cea7a3170c376887110ca592c162870482f722cc45692a1247e4f420bcc17900ba05eab63d4a102415b0e28a9660a6fb0c1c9b4519f8c924df2230c4610a7e5b0c8cf470985921c22b62d2752cea23042f992a0a9b71734a6d9444a337466c17756c38dfe0ddca76957909695b060d8964aad7f170c2d156bd8dce493a8dad1b525bd5aee32492deaceb1c3c39c88c12cea22fab5cc5910bbe397a3e9c7d3260d1fae0cf93f10fd60afa289c63d0a2522161478884ad6f0a84373943f862219440fc943e855f166c1578704ad6b113c9c956b3a542211c26f54d18dce1c342c485cd29a15ac631b87670e655abe17696ada3762182b55c8bf0ff25312b54c7bd02f95a9e14a833884cf0a3c13356a58a2a468ab51c61304755a8632883a8a85b50b4390569f8b7e226ab4ec63b04755a6e2df93f0ad3319342d356978a662b4a984c3f72612224ab4ac777295d32162e68c84ac131454b04489d86062272b49c2a1275e52bab48c6230c015a3e31995d0ad1b05ac0b8809502b95a2e100920ead1306443695687a26644fc38090f2ad0b1bf436956838a2e468ab40c541272d59fe1bb86ff0cba4d82b3ec37726c159ee3289368acf322dc99256778362169a289c5130e6959d6950921927a159ce21f869cace34a6c061566f8ca24802b36d1851831562e2df934926ae226a44ed58b1139492632c9248abeb1964afa50c7a18e4bd2b35c639008a0104b3156698e2a198c92456678a8246f2a31c639087e518ab32c54315a5598e21f83af07e5598621f83af26dd4cde99b8114acbf0dd49b0565d96ca16fc5b5565b82e605a2b2cc31b2679532e37694caacaf196c2d85643ac860452b2ac17302cd0f4641283d0a59306ac96453e98b164fa23f6c7ed1171594e30a86d289e7142c2795651884615fa111c167014e088ab27c05500ae16e23e6c1b30f9a1ecab12c6472c4931de5ab8c770362221ab26d1cf082d592e32385c30dd21692b24c5f707a9591e94e8176ac8b170c37487048deb162c37a44f3877214dc27956438ee61eca907c665241d59063328416ac7f020c04085e890cf18a40cf85cd297a166c3568866a97f52fc33746f58dea4a82b1ec10f096954ee31185cd2a7657ca9dbc7db10fa094433881ab276d58ee32d86fb0b6558e629e9396ac6f010c0208234ac6b06ac2d956338c4e188c622563180620572b17c10902b9475e31c91d6a7df1bb49f7562d8dfe4b22b15c0e9017558a605c8170ac4f06c4a8056258b8619c2b11c2092451329e2e68ca6ac431b0c27b561f96122a9c0d88a90ac3b0f741f6861ea97b188ca5e561b8c0618441f74edb9db6) (q (ReplayFast.packedGroup 6 0x170ca7c54ef8c4a592ca778720ae0f2a4413c8a78a8671b9ca1996bc993f170c2de8c9eae03198420b56fd882e5bee1ca8378add70d6cb0456e38fca075c0ec8704a63b18c427d86ab0d4a4c7499753f9a40a4fe439e884b0d565bfab6dc85910ae48648c296ff0d561cf2b17d2fb2c5d5b3e04d815cabc30e84af051978c924d7a3adc6370eb6465ab66c5310de2493ab64c75d26355b16299931ead4f13f49bd569b8c6e465ab4cc141010e0e541cf8418ad170db420c5679826a076492c47b18a4e05b2009c7b10f96004ab32c39b008a0144071927cacc70ebc21f83eea6a71c3c999845126a54f3e9e78307033e5b6c4595251887e195c928525f8412497ab24d6490cdd5976425967888cb119495d937aa3cb18e48f24b65828e2d92b2bc0f50f0958ce1d58600ab8318bcb4d52498e324922adbc53d2cc9475e38b91d68d4714bc35153778a724ddaa6ec6ef2d3150b631c9662a7e31894b194b678c5e4fc2454c1912a25145e28b815b245a1af45b388a88fa3073c3e85429850e0cea9f7c2872e154f5e03e85e8a7270eac27d83d4a613149c96ec63f23054b260968784a56f16fc64e5275854a5b243e352478c7e1cca907c6fb2cad4796224869ea3b30c3454951ad828e059a5bdc30116f5453e21e858298f715049c94c7586e64d82626c3192d012efe3b0923a96df0c3454648af8ec222ba5b3c6090e692d3642c855c967349ac3e34b1f8c8e19ba4e6c3192bc9272638a86fd0da612d48f28949827a528408d44f58ebe13d2452c76325b51fde58485c3161d1f1e15292dc8f6b061c29c92468a771624a1494e889eb14ec45744dd83f20b9a25fc6ff2df5115695d872083fb0d141af41498f4a041200cc4bf0fee151c4528149003207f21d9c6570835006600c830f2d550b6e357932e8033006445284bf14f107fe21386270ce5052645287f7097e0c3c0a488bf0ff20a94376830f11821fc459c84550e22162436c92a103fe219400c88a50fee12fc26e81f70db21bb416b95c1059e1c1c9a485bb035612ec5b7962d169907fe2278019114a1fdc25f86ed03fe0f0428a83b309ea07dc4a482db16e507fe00c88a5097e0c3c0ff94c516e517fe324866e88ab12fc452801908aa13722f6c08d0436537226ec6ed0f8d11560fb8b6685a34fd456a41ff914a1fdc25f830f2dfa272416d41af8e2e164432f91d880331b6c00c41a1880e187a00cc019114a1fdc25f830f0292230443287f705ae1bb438384bb03fd052693a92210a622c242308adc80331b6c45284bf00322bac10987f7061e1bb415287110a5e49d4b6288c1117e115422b84510fd21fc443287f90bfe05243768b3905ae570416882cf0e0e04ac08a81cf0f6a1ebc3d1810d057a00f40d781a083ff230443287f1114a12fc18782a516022b7437682d72be657049a482cf161e16ec9648b0883fb4c1493a40198032229425f8aea803312fc26e87f7114a0c3c37682a50e2214bc27d9275188a27344e488c3118222fc2c48b1f258a21943fc92a1189a135c22a8457052a18ec17781f30be207fc0fe82370032066440995c12e2e167226ec52509ba12fc3fb93b30a8e0c3c39b82e3063a453cb30876c89bb13e437684bf0fee22949d98bbf117e1fe4460830f054a1c4426e85f10bda0bbc95084d718ea2c7cb308c7a89bb13e437684bf0fee22949d98bbf11864b1432080b9061e137463a8ba70b122c7cb2e8c7b074e4c225dfd2752d9e14bc5d344dd89f24eccb3088a50fee12fc18786ed1602162458f84dd177d323e27e850116693226450889f0eee4614a164c79a3461342637c65727ad31760a3816e987b1444adc4bb38e2e483a58fcc1911822194a60855529d11fde25f830f0fee306446088bf10ca1ddc58f95f3088a32225aec12b256d2ce6026804b05a52c7e3fb8b1f0c4a0c3c60c9695117d2c7e3fb851d030e46b425f82a5061e306445f87f905de17f411f88c110ca1fc4376871105ae1b6caf995c127de591416882cf0e0e2ecc2dd8c99090606acb7a8c5c927b0e0ca75493988ee11ec266835e89bb0a9438896cf047e230c26e88c08fef1fdc452c3032e01225e0c695248fef12fc58784bf15ee225c3b584d30e6e0b8c452828f0fed229645281870ed612fc39b82e314f20c74b5348a58a3a061c25f830f054a07dc59c830f24ea4884b8344dda5421374b2e4897897e2d7458f8c6f0a221bb41878b610c7624e446192c5052a116c38b8c89112e2ea410093b3046e30f40cc97130b7e24f464748978b1207e444b84f50c5a229249cc71724425b3c647893917512c7e3b584bf061e1bb41528711030e2c7c46087f110ca468463a8b590b121b6414a92a106760b5416782d126921c1c38281ab18f2120c2dd962d18ad1f1e28887c6a3db051c0c38b658a3a05aa5aec4bf061e2d745a98c8896bb07dc18782a5030e147458f8b39917e1fe48f64b1f8a3a061c3b592750a56110c2c1493d8b22483a49cc5912d15225e0fc965d074e13d22f0c1872dc512fe18786ed054a1c442f08b1f0c92306446188c1118a4b1443e877929ca1b8c293847d0c4218fc44b8b5d0a5e2d9449c8b39127a109c27d866f0ce6157425f856096cb14bc60c88bf0ff24864461864903ee0bbc5b2932f15892d7638882a50dda2c7c1878c191182230c96286e30a4e225c23e863f2b2a) (ReplayFast.packedGroup 6 0x355c177825501b20d5ca514a45854a164464d8cab060649ac26e4a378b22326cbe18b70946718142c886b9146606c439797e51c1d28ce2c88595048207146dc45c18b22165412081c50b8236e42dd85c1256e1814306869b052a2da4120859103625f7c5a98c9a8b8316442ca8241038a2ed495b96130ece2ef46d08da703b60c9c1948d9f1aae369406c8133148a28cc52b8ca114b632b42e08bc4946716fc2e48a33146e2f146514a45ac2616445228a49193632a465585d3178b0c149524bbd8b2206c464d8cab0c5657425dace212fb60c8cbf197c9176a0c346f78da6976b386c30697db065a185c710832304d216445de8bb50b7e2f12be4ce1b0d9e5f6c30b8323232216446148ab50b7e30ba6f7d7e30d9e5f6c30b8323232218341968e2104d21644bee97e11bde386c95b97db06461644306832d0c2e388413486cf23225f74bf181b12f921ae492e97e5860632aabf1ce1b0b222ffc60185bf18115f8618697c8afbb386c30697db065a185c710832304d216445de8bb50b7e5f7abe4cab503622e3a70dc6cf2fb6185c19191910c1a0cb471082692f9236d47058dcf1c3609245c78b8905ca0b346a8934d1a6d5f6ebe497db1cbd583637b864f061a5832bedd7dd03d6522cbed57dd8c0a5f24306869b256d5f6ebe497dd2fb55f7e6548c0903622f12beec6b90d9a11e4be486050c1a1a642c9839924a20d7abedd2b71cbd5f666bc8d1519a2523469957d7afaa38a2be9d7d31ad54adeb098591161a4adc652541ba8360e3c1c68e34a837506c726551f8b26547abeace3f0b4236b2be9cd570b4235f2be8d7d11cbd38862c885952a19364e71085971b255f466dc85a11c65389e72f8e270b2e3672be7cd671af95e56bca8c9caf47185c36797a2af9b302cbe5c30317994a3e3068615251d5f262c881ef0bca5f1e04182e0af8b14742c357c396ce5ab4a6257c187465e92bdfc1ef2f195e960f6975696d31644bd28b68af7b1654aa257bb9ab2085c6b152b1860e4ac2864c59103de4322bdcccc51bea0f2c6fd50c9873a17924b7c96d12de4322bdbd1f112995ed611d81a2ae775cec38241bf83c606fabd9c1d303ae361abd8c5910b2a0a5c14781beaf5f37a46cd82b11c155eb61f1835e9b5316442c9849f06f136166c285971b515eae2c88b0aaf531b3435c8478af4f0c1c96a57a596f216fc5b857a3a19248b26b3cd671aa9115622a8598af4304d4a75579f85420c0c15c579d9b3a374410c8cd4af3736746f682b51a355e660f18e8caf2f01fc03e85e2ac271644b0985cd0b7a32a2b09c5912c263282ab1cd7d2ac63562bcac19f16e95e4e1cd8476af230034ac4578f8b7e5ae2ab3cd931c62165c71053598202559a2d2c6e90db216fc9ac85a4af1b0e84bab578b81a653760968174a4ff0e7c93f5211a4c24844a6e55878c66561abc4d05d22e6156c8b557878ab2155c8b3537f88a24dfa1dfc6310dae170c1df9324af0b1b5cb85576387725d8abc1c661075e10825a6c4fd169a4cbe90c8777265e1a9cbb2525b8cae015c02883af24b546e637491b8af03196c37d964e87fb195c30483fd0d315dfe1ca839f082d4cae18c853d2655570e02195c2aefb07840de577b80a6015c25a56118d8a5842bbcc43d07e14ce699c80beac7b1bbc0d8922b0626230c46088730fe258f4a6e577784b20272bbac48509123f6a1a1c05706855dce37686f915b55b4630e860b2da15dc6b798332aedf2a941898a8eaedb2ba42978b14a5d704ec9ff48bb917e1fe446087e911861f54962862f03ee0a8418086e1033e2d9c45d822105725cb415f859d07120764975576b8a4a05c2bb4c3172ec314f4bb052d78c9e4b5a39dc30503ee0c44328873aa30f19340fb8635230d5d9e319937caecb13fc99253b9818e4d449dc57638cc21082bb0c76327b15d7e1c98378aca7144422d8c7a89ef1c5cb2984f6aebb1b0c2758750a4eb1bdc93a575b824e4962b48c5892d21486e2c4862b24364ba2bacc8ad0e4d1df63be82ec87af13e40b843d387ae17bc1e957578b221792b98d731115950f69628b668e771cecbab86a928795d5e90086a50e755d5618794faaea71d748d357518c4a1c8aa6cc6f329b14b5e18687c703624b5c128574fa98a200445c919cae9b1894ae8526f840249baba5c1ef05c15d260f481a2ae8f0a9c10682feae0b461491f84510a665c1496f57458a5647ba17bc655062e1d8417b526f8cc649baba1c09500694e069c084e2a9074fd454c42c3891e12441b282c32906044ab9bc6eb0e0e1c0c1619736ae830c5caf253578dd2592c9ab94e8a4d749ac97452678dd6499ab9fc65326c153f631d94fcae7b18741f74c63a7ea318ab9dd34f2b0d5ce635d86b50a8653d2b9bc4930b760d8490755db8dce576ab9ac3610b7e21fab99c8b5116621cc432969f058a4d225f7cc1f00322fbaaedd5db29d15cc68c2922aae5f195c20b572d844a0354110536ba47e4daa95ec13501b64af2b89c76b051e5c4aa0bc6e72d7a505ca74572b951e48ac5525369860a4da2b94c31700c54cfe224933eae4f1dac350563d85a60d84b1e57258b7a2c1ab91c589060a2d7c45a92e8ae43192439f45158a2a31eab8fc6f326d15c7632c91d6ae371d8c8e057198632018aa7ac65d29e95c5e3b5960e8d131a2430f571388861a82b85c6e90c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x164451188d10baa01a23f5c6e10fd547f61c584332502130272ac0d901a632fa6d5c04f009a36aa6b8c13502663782674c0db19d134a6726956b1c6102965de8d29014a35c472a50c987224ac272ac6170b2a471c198832f2482069caa54e4f8126026c0b74d71814a34a45de846d0b2a4ac4042832f034a552a514c2c7033902960528bbd19b628a48648bbd014a336c67b8d5d14520ad4a938d54945328a46aa8cf714770adc6b14a299afa0144022860d0c2a18142c885950b26393c6b6838d2a6235740ed8d7119ee55348e3812f1ab2558c34e83f501ba024c01a80f30f0a28ec3978a289ae335f4a988d5d1c9e11b46b887012a9a183430295630d3a2c32727d5310b2a494c6ae81db080a35ac1c1804f0b260e641af83c11c4632e467b954d025e356406a91809bdb1b3435c84769a5302946c08bbd1a5237b4711846d008a1b04366953319e610142048051096a4d640b74ded873611b48e380450c1a1854302859107ea37b42b584c72c9937b630686150d9a1b3c2ca859328da33cc0288093006a057c0858da90936105a694cbbd1a520e749584d29a3fa33cc6948187082639540b081651c66390c7278e5f19aa354c68d804f01ae03dcacc81db03b237b41958dd09cab181430686991c9e390c72f8e550aaa37ba958c6cd0b261ae4a08835e9a53061c302860d0d32397c6948deea3fb2ef436686b92a3e11da0a4c2c9033902965de8593014a47f46b5839106be0f040a48e23288632e20a4c59307220d7c2c891cf017a183430a86cd0d72107472484a51a3a4d041e08cb9274e1e3c0a48cf6a3fb2ef42c991fd0732388c1af83c12562510c66352b18b260e641af8e232a3e100421e843f0d821b3430286b90e6a11dc6d48dc10eda4ac40458cd4a56334e468d95c719a947f65de80bd0c1a185420d860d0c2a1b342c986b9072210741af8e49282102965de92b1256e4b54052861506c218348fe40a58b260e641af83c12886388c0248cd30706524c65f80cf03b202949ee94a382724b0a9eece23196a32cc3cec1252cad029606783991c46011465b80a5196a50843cc87a527b9029665b808f03b2033c1c180ef009202f40299279027202940798cb30f0a04bc66091db03ce32f465d824b03120304a4c87cf0f39524e711833119a94f760828cb2a5ab0d8405e86170c0a165496a93cd1c4608ecbdf97492a954f36306861508354b561ce860d0c2a106c945c59125154ade2c98d6d0732388c1af8cb90782510a958c361017a183430a93dca4d7164c1ce91d98a4a0d7a8e3c6cd0b261ae4bc9835e9d1b547c022860d0c2a1b34367859100ae473c052841d094a042a711c59307325eb222ac6dd0c561152694ce431cb6153c727415982b2388c24284871a51388e715848d1a5d386e09c93fe995b014c0808cac8f17022c3c54df58c2a183420e4d09872a36a25decbbd1a112cfe59f8c8f166d37be6d08af49bb301449e64db5824e03e4a49496f8f5a25ba6d3c69728f10a0612682809b4b0e7c2684da18b2232326c8c6910bbd355e2c885932ebd32b62ca859300825d0a655c1df04ba3a32654c08d01aa02aa5decbbd1bb20acc6fa4ca3aa9a552a64dc8a10e0521a63168868981709849a84bff81e656225e2c16508f52ef6a988df5056e36425dac0db02ed2dee1cb841696d301340e7877e94970decbd28e229467033406c8ce09323183430297b113225e6434d49918c0a4b1c44281e32f191cbe2df85bd16190d5e1ab872f14662c0c1858bb5157a47644c88b6914f6067c5258d8896d30d5c185872f14662af48ec89910c2e1814143823694670d5c18586170d9e46424c8c60d0c2e16448e3954d04d11cbe3978a33232a2cacbde8b690b8226441808bcc946728cc5b4cb7b0e5d28ce605872f0b822f345198c05052a2cacbde8305132128ce39785c10b22300c5198b890c9e2ffc605862b04e616f4338888b0eee5f349744a338e5e0a1c1478b2b2f7a2da42e097cd13234b545ff472f8b22300c5ff872f181630242df8a331322373c1ab830b0c1a185c1348db504922e22519d1c717891cbe4c8872f06ae0c2c5da860d0c2e16448ca87671656301495b8dcf04f22e2413491c72f5d264639785911936302c3b385de86af0d5c5198c0b177a164460489912abe326ea938bc597fe185c3028bc4932316441ab8c0317fe16fc5198c0b131e264470597a32f952ef65de83570e5f2ffc30686170c0a1ae43978c0b16d21a6c34f978d03d22f1611b97a716552ef61ab8b7a971f068caa54b7b8d7218143978c0b1c1e2da414a830716552da62c88c0317fe5e3c6044a578b2216540ef81c08e5307dc394435786ae295a52dc0cd148a030252bcbb51bae292e16b8b1494930334ab68a45a53625be3de817486af5eac1ab86170d9e18145198a4512de4dc414382372a4e2ed458b8303185230bc2df82d71bd1291e0b1847a92df185c3678bc7060625bc5c74a458c2e1b3c51b937112df25bc9164a37a5622dec6184a33976a18142c885950d7246543978767034e177c95b97ae90df0c0c55a43578b22165412081c506ae06c45da95491b410d5e1ab85911496291cbd18ab48b83185c367832723210d5e2e08357148a465451b4357946617040fc82a50b22165412081c5176a193c0d892ef1b42369c4378875064e0ca43fc877b1b3e) (ReplayFast.packedGroup 6 0x10fc21e8dee99db33b45de80050736181423691c70c2a302c1fa928b078202940228cd31a824e9c6a88cf100a210249ac8cef9cb2305469b4ced977a00141cd860508da471c30a8c0b07ea4a2c1e080a51a26333c7298d29025a034c716804f070633bc9d380ad27c633b4006821319561e14bde92d299df2ef4002846d1816029466780d31a260546096815116d3302c5de800508da471c1e080a51a2233bc66780d31a5238b45b48d3d1a9534a65de800508da302c6678605238e18541fa83c1080a510c6764b69814a2ef4002846d181633bc66780d3073618148e3861507ea4a2c7298d11025a00ec1e083831a5233b49d3878f252a56bc5b481db1b5e38846f14d29977a0014236839b0c0a471c30a8c0b07ea4a2c6778e53199e3444052804500a232ac9ac8daf2a2234c2677cbbd000a0e6c302846d238e185460583f5251602940b980450a9a33bc0288405195655349698d2908124d6472c8e2f07065f62694cbbd000a0e6c302846d238e185460583f5251633bc655954d25a61014052854d1a2204b42048e591a9a334471780d307064ac2677ccef1a5234ba6a0c0d31a7b5684699d4052bcd34be5de800508da302cb2d80a499df02942a68d11177a001423691c70c2a302c1e0839b0c1a33bc66893a70f1e10843d28da9020a34ca694cd11177a00141cd860508da471c30a8c0b07ea4a2c07880a5008a3924ace8d29196233c46738cd9070652340ed81cf19c6573466f4d299a222ef4002839b0c0a11b48e3861518160fd494583c1014a0334a21952d19a6331c65a83830f3a073c52b8cbc9a2318145de800508da471c30a8c0b07ea0f040528d131966153468a840919d3510c66b4ccd81ee55c2605c0e9177a388c002839b008a183430a8c0b2cca4a3493e4c0b8b2a5054aa549b386fe495a4ccc7a30f7e05e2002cded177a49ac00248cf8b2a54e4a0a92d287d7185c30285952f6a361a002c0051a7a54c41f5477f81c6302a1f5ce2125a500160028d471c560fac0528bbd1bda547c71a80db1c9a5574688803b2b5e26ca1f5c005177a37b4a8f941b014a164471d83eb199a1dfc8e784a51a5e5234a9b477f9a7a0fac4678005199a02945de8ded2a3e38d406d941b100e38ac4cc83c1177a37b4a8f80a52aba54dc3bf9295015a00343c24999814a2ef46f6951f1c6a036c2c9835f01065574a9b8069291a476440f87851a5e559400a93ff08fe578a1f5c0a5177a37b4a8f80051c6a036c69e941b0b260facaae953706be0e4440391d902c65592002cd3d177a37b4a8f80a502e60014a90855b133203641968dc493330294002855b1a7a2ef46f6951f2836351c4038135133200ec3bf80690f46207c6ee91d92aca33a40b18cc899d338a4ac4948d002a34ac1b394952fad285ebc880ac933302940028bbd1bda547ca9b40059bda2ef4a8f941b1a8e00141e08ce90b260d7c0388d3d014a011428e85272f46566c6828d29142e0c0c4cc4d29900e5e82674cbbd2a3e029406d80d919d2550c6e28a0baaae0a1ca3040059bda2ef4a8f941b1a7a34a46a3800493671f040bf80a4919f00ec01c8cb2900f38846d54005814a04d45de951f008a35c46ed8ddd086620ac41787a5253e131446780051a1600ecad080691a820124a96935919cd001640395af000a0d942df8a0b0a3226ca6eec47f014a04d45de951f1c52013c2448d2b02764ffc6a191d91a19376e5de951f1b2f02942ca80db01b2550c6e294151b2b34346ca82b71bf535c609a84c1106e20546b880db01b233a47148dc506d232acbea4d71898220f48fe95731c51351e8648bbc9a53029409a8bbd1bda547c2c885931c7e54f406d8d290722473c1af847f078247f2694c0a5026a2ef46f6951f2a7a34a46698e3f01b6506c718804f007253aa694ce31009e02945de8ded2a3e38fc06d953d026a506c68c803b1a5134f65de8ded2a3e506c05285931ae23a346cb8d3d1c9a38fc669953d01b60fac68c835f00760e44718804f1a5316a43bf8d290f4632b4ad08d509a7b2ef46f68e8d1b2e02946b8951f2836164c6a38de11bba3304680855b01b60fac01d835f0722376c02785a90efe12243d18d232b4232b469e4d479bda2ef47468d97014a35c4a8f941b0a3a494c9568e351a22333406d81630f0a03dc6a352ad8e022bd42ad9537056637ea929cbbd0b261b3435c8ded28220d7c1c8951f014a013c7158e290ab6494a8ecc0f70f093a3674681d903b607546dd954d1b113a366f481d703a6373caa68d9a9b2f3a3405280d3177a37b4a8f941b1b2e566c68c4d97977a37b4a8f8d971d1a029406980391ae2506c8ec92ad1bb5365e7468ded1b2e494c6884d979d1a02946b88bbd1bda547ca0d91d91b2e494e380851d15e9365e6cb8e2aa3b3164c1c891d89d1b02946b88bbd1bda547ca0d85911c7654f4a9b8e8d1bc2076c6cb8e2b239e1294a468d2e9b2f076c05280d30072165402795af0efe1e3c3d19589056a00346cb925301553a360528bbd1bda547ca9e95371c76034c01c8d71283601142ad8ddd03b63a3495b8e29009e1dfc3d1860d0c2a0414695805326b2106a95bc0a5177a16448e784a5291a34aa746c0a5177a37b4a8f8e3b01a6029cab292b11c52104c74652b181ee5862940c1ef242d234624484c0919f011c46885bf0b96233c03448d1808e)) (q (ReplayFast.packedGroup 6 0x338a0a8c05d00c205420dcc005014a05e4066811919e21654a0a8cdd0b2e032436086cd1aae0e4c20081b9050a12bc2b895190d2e33ca142c00507260d3c36686b91b5211e20dcc057000a0d3c36686b9037236a423941b980821b043668cd9095e49f46718a5719be0b2454f411982321ae40b18005069e1b3423d4119814a05e408c8d190b2a50546cd82b71c1504662ca80a5282a05e4049805100824834204840508761b3c35c86c10d9a13dc655805f019200141a7860d0c2e16443d287c50eb20bfc1ab80c7048204646c285971b26565c6c785a1103a2ad43e7830f03710466202840900a20104049920d0d821b3457185330a5e2b5457784ab023210f493f828528c11f1613080c68f4b1b34367810a8877029465580050b2236c46cc8e2f1cb210c62cb85a115f505e61d0928a82a357bc08a410f8f9a044a052c0d901b6032436686cf146639546e280510126010490680a5021e0544a1c8dca82a3036472a8a3301b6371406480a500a20104049920d01e605442048dcc82a315340bc87bd0f5a54bc23f848d1aae370a052ccff1a4232b469d80a5015f2664ad040a59a4210246e68cad1a7601440208093241a33fc00286170c0a15442a68dc91b9637441cf813d1b520f9400495ad1b8651846e790451b3e5684acb88190f4d00165de80a502a2001472a8e231b2d001605280af025a00140ba43eb838e07640ea83ea801316446c840058f7e2ef400280af014a1e8cad0800908da471c1e080bd020a10c4711843b195a34ac2ac8d30887700245de800508da02946a185591a9510c60048bbd000a11b40528ccf196e32d42a6959d19a100262188009177a00142368d11238d10c60528bbd0012388c0a88e55015e04b421d84312b8a02945de800508da054472a80af238e0f0405e8cc1056a549c65d4431814a2ef4002846d0012388c0a88e55015e04b48e383c1086110ee0528bbd000a11b40048e2302a23954057812d238e0f04bdf843199a605f6ae280bda52a1e8c50b400982a22ef4002846d238e185430283f51b2e02f4004817d1c7e373c21d81d71bd105f6004815102fa1e940ed81d91b7505f61c68383086238a43e0805702f91e966cb80af2b360292004c605017a365c5de800508da471c30a83f50f8a1f2c004843b8876013c1bf87a48f9705442c88595038e0704a9c47a5814a02bc09691d90f3a35446568d3680131f143d2837f009e00140a1860502a202f46cb8bbd08da471c30a83f5014a02bc09683c10736011405b91db119e47643ce80091a7632b469047a58f8a00140a1860d0c0a054405e869d1b2e2ef423691c70c2a0fd405280af025a0f041cd80450b2210ec05b91db1bde548c00484c7239e370a21dc0af177a0014236839b014a394c7188e491b5233ba004c03b071a19b421d882b0f4a00223e2c005028618343028151017a1a745de846d238e18541fa839b008a16446e28e3f03b202dc8ed8dad009a1f141c18e29239e131c6f747c5814a2ef4002846d1b2e18148e3861507ea02bc09691d90f3a350c6568d2a817b16442ef8bbd000a0e6c2c886670bca01bc05e44319b2e0294057812d02fd02f605280af025a05445de800508da471c1e080bd0f8220ac2188dc504d703640bf40bd8c0a2ef4002846d238e18541fa80a5015e04b4022860d0f4a05f405e841a82fb1e943028bbd000a11b48e3861507ea0294057812d008a1834724841d017b024c7f3920c815f05445de800508da471c1e0839b014a16446898cff01b202bc7248da91a2a33d42a68127017a177c333843f1a1a05f495f8430817b2ef40028591015e473c26380a508da344c7248d150a9a2bd40a891c70c1a181468c96731b4102be5de800508da471c1e080a502a233fc06c8d0b015e34341bf8d130ab202f421d882f0f8a05e205ec15119fe1644333866d0bbe3462057c0a502a22ef40028cff01b211b48e383c10b2a388c65980bd1a325efc680813304d605fc3df9295015e084c10c974919f509ae5de8005014a11b47118cb32f7e3404099826b19ae344c2a684091a2909ae0528151177a001467f80d908da471c1e0878d274d02f65de80051c4632cc052846d02a233fc06c91c7078209ac6808e21017a33f4072944719ad09ae1c18151177a001467f81d91c4632cc01c80a508da013c06c8d13238e0f0409995af29d61e3c2a693a71a2a102466b40bd870605445de800519fe07647118cb3014a11b402780d9238e0f040b98045028602f466b805124fe079c67d8219230205a4093935919e902f65de80050736050c02291db19fa1684659846d02a233fc8e383c10c1a185c2c880bd274e092c135878f12c61f2c043949903ce062467d4151977a001423691c70736011430a860518160fd4078928b02a234645b48d0b127a076c0e78d012b9a33f25b4cc0b177a00140a88cb30c0a11b48e3861507ea0f042028ce8927b02940a88bbd000a33b46808133181632cc06980390736181423691c70c2a0fd49458d1916d2013c49e4ced814a302c5de800502a232cc06980390736181423691c70c2a0fd49458d1901e20f04022966524fa335c029804700ae4e9c67a8d0b0f1e049ca344151977a001460580a502a2034c0668cb12cca553466082b5197505466768151014933b65b48605177a001423691c70c2a302c1fa8ced1a23) (q (ReplayFast.packedGroup 6 0x290603b80790bca5be45204cc1920e240c51e852f198e32cc66091f1141a252a660ccc11281331e31686490b9a109ca5396bc9983164c5264cb39206241c297939b028e28f417d88e591ca006446e4a3d9206148c483873715ea270c5068a530a021b749bd88b5115a4b148c28cb323e2250c60589ff0a5e4c7c93089e5147a4fd42dd8b669967270c0398043008a01dc03c8b0d0bd211343b6842724e645ba619c6ab249d28868398f57056e43ba506c6e31865148e4838737008201142918a0d285a1db2506c9070a4632cc2dd8cb5141a28bc2e68a21149928364838cb3196a16ec6608a0d0b9a28845094cc1920e14346594a218c724b1a286ccb50b760104022942d0a1a27cc27e937f197a276c51393f50b86288265ec5bb0b9a16fc4f08cb7a7ea2c124f9c9fb0b9a27ca286c50d177932d62dd852300ea0104022807915ea28ac52986dd285a1cbc51e93f513ca134435184750a1a27fa659c041008a50b403b80790bd2148c03a804519662bd4529852508ea45ec26884fd234627fa659c04300ee01e42f4908d1f1a148c48386e7196a2934513862b196532d6021908d1f1a148c65b893d196932de48386e70c4a32ca65ac07500ee0b8488a4cb38dae0adc15a973a996301040228a078a325de24e8c075008a01e465b452380ea010402280790dc6148c98d847508f60fc422c857709a1241e4838a5900ee01e44e885e914a2281c52c8075008601dc4c782e1195b0b5c83a8a1b9eb60adc8784a0780ea01cc03b80790b9a28e24e8c9070cb232d43718a5f1966286c4e88cad09fe281a50dc4f906ae32c49718a0709fa286a65ac907196a27442928075008a01e423a847b25c652ea65bc475297611ea65ac907196a297c3968c3380ea011403c8cb708b230ca65bc04518b532d64838cad140e13fc659c90714b228d436c97b7131e0a7c16b93ce99631434b6891d6995b46846054c7988b601143718cac981714445dec075008a01e463c8474948f162495149079226291c5e28cb108b223cc37588ff0976116c47c852d0e1e113c0228bbd08ea13e460597191236243436b970b2daa241c459817b10662194b9b88dc996301145de847509f2291c5e288ff08f21b543718903123618ac39088b310ca32cc47984bb0dd653a46584cb380ea00742a1811b095d2ef6523807500f22ef25e2c075008a01e435a8bc499635c644864cad8a1e11ea62dc52708f530ce268852708e9291e02287632e364cb435a86c3148e159423c4c0b80ea011403c86e30eba47045e2c6c30dfa134423c4bbd939a13425b4cff5056e405a52bc6d108f5291e0228a3b8d6a1b0c23d4a338da211e250bc1d5071252324c2c6fb2719258e4bc82d713fd24f64c582d714a5233e0c381708e5318cc394482f93b614cc4f947e5934e14cc4d545a58c9a1692290c5210ed21cc23e9c9af0a5e26aa3e7cb6706021f4a3e6c2872c6d1f2e295933a8f8b14743d2c045098e11d22c9c2010c7e554a27bc05500a21874308827083fb0e440fe43f780720124a9a43a98cda0e343f2434b81a21e420dcc2b51ed105462e686490c561b9c92788c3075250cc96294e682330464002834f0d9a1ae45238119014a1b343678595021605440dc8cf719b6033c6ac941514763552142c005069e1b3435c847a83731b3408c8005069e1ae45e24151808216542c98dd8823300141a786cd0d7211e408c80d702a2390c06b80a51ada03541988dc482a300140a8811901aa032c67084051b860cf46908061081237342468363102e1e8c0828cfe82a306e40a8811901960a14202833119e50a16142817914ae0d2c6788ce70b42337a142c179073e295c195828506970e7c36086cd28da102425a4285800a164466c8cf119be338c164898517f2260c2cb929303ca33720dcc11901aa032c0528cdb1ab2102420280a502f232acbe98d7d1ad63474002834f0d821b342c88d79096a123462d954d1acd054608c80d50196035c0528005069e18543028591087606e40a885791aae15c42b38d1d19b635646b58d751af205e4655848d079e5f4c1fb8c3282a3035c05281508373054436086cd0af2159c66d8405096905466b6857b1c85046608c8cc7196a01740a8847f28ae32ca0a8c005069e1b0436686cf0d8e164435c834b072a11e208cccb5196603d408c848d000a0cf40a841198232332406e8cbf014a32e40c4c32b194504666688119081232c208cccb3000a0cf465a806101a2033c6648cbf02f2334c08c85972a9a32ea08cc00506aa204c3d58104814b018406980cd014a0464aa18cb102f232ac6698cbd080a331c2d08189196a00142028cc7067a10246598cd1091a06deaff88988313034c08c80a52a8605e466980cd196232ac65e8405198e16840db805126b206220dbc0050b22010c510859719750626b2a811981b6165405294150232365202fc18900c2017c3e78853036e0b5c2ee4119800a033408c81b919ce0cf4052817919e21654a0a8cdd0b2e010403080c9050a014c21d839f027a021c1aa81df1016337c40a9596887700141a797a8850b03346738005014a05e467885970d821b3466c8285073e33ac258848915a90a160668cd9000a0cf4052817919e2165c030828519d61224b024285819a33640028597014a017c064859114ae337cacb85a1103a288c3e7927d2892) (ReplayFast.packedGroup 6 0xae616f86df05720d445099327115a46142e947c58de225e22e9c0a912ca48ac4c3435185be0d443e289e086a302a416f89650ca20ae429191a113f50b7e36f8891057202a416f83511252257c183919d116a4b145b385bb119225642e9895527ea259cae0896091930104288815b02dd0d4644886df05720d4449d88c9117e1ddcbb287cd126a142c49b48c9a45624aa1a8c351233a22b48c2922b13010d4618381f50ca20ae438692e9243622d49628351078e464a1a8d2e9116a1f5415c81f50c62067c11242df857218c416f88c9125a0d444ce48c986064bb21a8c5890ca218c438681f5233a22d496287d50c020c1c0cf9193078e089216fc2b90c6202a401b88c91252257c4a8892f060e46740cf81f7127e0a8445a88b3258a1f543f4886523262d9c110972d2f3e0afc1a881db025e5b8c16f492f81521b9c4b348918082010c44942b98152010402182b9130659ac4a9892f13260c444484993936a18ac05489530082010cae888919122264a4c1c2b9137a25043208a270c56260c05489650626261a4c1c0a912ca57444cf88ed840a554a15cc633015223b437982b912ca0c4c32886df26f90ae605486df1306467414f82d7060e22cc45687e9230a0ae4915819f12bd260e0208045285a270a476c9872cd623b24bcc5310e71142e02081870a1605c24bbc29f148d1f7692787dd2da9258e7968f7b0ab63e024a5c8c310fa17fa49fc6f326d124f632486708f3b012c3ce49078082233a481c29f11291f3636e93268f0f1b749e745d58de21ce496f853112f246844be45938c9218948f742cb8082010c02290711d32086485b40a9920e164c2ea80a91206252a054c0a90a3a1f343c386d5120e164c8ce88b310ca1b9c054804508ea1e9425b82cb0e0e46844b149038f0e1af49b842cb8f0e1b54483859305965d9445a92c509fe4dfc3e680a913b624fc5b347878b261b6c2ea87870b2602a42848a03126627a422889070a66240c373870d00ea01dc4c5893d05c2590c14f94331142293444a876b1bd5252e4d1801913151e1e48180a90f9a164c16586d70f0e467448180a90a12241c2c986e7116621944b187048f0f241c36b86e7008a5d9445988650f0e1c0a481c0a91266142416585930b76240c49f971313e524fe2dd890709fe4dfc4ed85cd2e262782481c5bb015217542c99713120524ce0228459098e11e2481ca2f0b9a29323e6c0a90f9a47c449f89070b2617543e691f112960a3c054876b059601dc03c84ff26fe110c49986a126ee1792284c04508b6142423d47cd8152240c3e6893fa34224d2481c07700f217a448689030f9a24ea481c0a9008a241c16585930baa1cb43c3c4b70a3a11d2396c5cd0c9218b436c86e70082505ca7494db0a66229c450887d0eee19bcbb283cb13d2131c75345d5ab2a02a22e9c533262d164e054851d145602a43d289e50596241c02080450b26294c371872d18f211ec58689ff089e19241d5853325be22fc90c8c5d09cd164e16580a90f4a279448386dd23425b144ff4523875613fc9af42cb8152010402282cb140e270a165c0a90596146e65889b4859702a40208045140e1b642c489070dce0bfc25b84c70596227c45694e9137a47c4396892f233a272a165c9a7120e1c348c28831234226ac3f2845109221cf43c382cb12e50bfe36c804508ea13e4284851b1356272c9bf862b0e42269c45a845910e611e49bb85390d6a26e4b9a84aa8153148c05489af147a240c48389730032264c50689cb05fe13f493289aa85ff18ac14f82d70db24f3c390892f116647c443295f3137902a650680a88547006455a40a985fe164c2dd8903147a16fc1518a410ba647c405445d38b9a2432151c075008a01e423a8bbd09a24fd44fb40a9947a25dc481859305fe241c37393a511661fa42df85bb0db202a49fa893f1306067c18382d7053e0ae2054c07700ea0b849d288b310ca17542e986d9003a047415180a90a22258a151c92b231624ca054c19f274a22cc43285010db2010401b8043279e3a2479987071f4e0a7c15180a9024a12ec08bc04b022d290617f8c0b1405164e2918a41120e1cdc039807700f247c42f4844d1966164c3b64cb3808201147559157079645ba520c2ff147a240c605893512f227be5b394b72c85265e0cf846492ef0bfc60589ee85ff23fc17f830b062a32da17fccc11966240c51e86d9120e1b9c02282ff132e16ec5208cbd0e061c1425b897708f21b8c49e4977920e11644bb4cbd9992240a520d333268a499a4cbccb71982241c4818a3d0a5e331c65986d90dce16243868cbd2dfe211c4258833254223149308a41132e12ec24882cb054225c265ec907147a240c2288997197a33449308a4194822c12668d43d118532f651e89030b7e290465e4cb79982241c4818a3d0a5e331c65983ab0dce1cf446188bf258a48649998cb716ce16ec2df8a41132f241c9fa8977932e00644bb4cb780ee01e42f4899f13c2461c65b42ff920e240c51e852f198e32cc17f8a0d14990bfe6688209196613ec483852f0756240c51e86d90dce01d40228079118222fc43292192dfe138c227814705fe1af423c84b709a21c0c2dd85bf27ea2902668ccc11966241c2978903147a1b643738075008a01e49308a41267a1af43688479096e13449fa85bb199f1c0c664d43d114d)))) (q (q (ReplayFast.packedGroup 6 0x23360288057112211f2464c459096122463018609083520be07a812529351fb635a86bb09611f9600c88e88fa704d409987068f9b23f427e891e8f4b1554827479ba4a24bd40f6843f0cae0ebc20b90c7072e5d5a20ac4152ded1e0624d93a08eaf2ac455585011575129e09d811b023e129ca50472d8036578208ac38302290d8e3cd8819017e00441b1463f867a0df41aa45d58072035c3c045d3867a56f22bac39f1b4d146e37584bb29d1143643287f10dda0b5cb2182cf0b7658d2126c24d0496429a285cee11dae092477942bf884e4ccc296923f10ae5c22110c30103ee0a840cf86e10c5e22d445988ad258a1f543f491bb23260884b96979f057e0bb41c481d7025e4762165d19d0fda091614f82d7079d066e57c8a9d061e2ac208ac03d2811030e095811481530824134407986464e0a03bc01b00a64ae203ac0d1018501ce01f83cb070a4d72021c7632999007e766824b2011007636f83032dc1006e122801b003a294400f8245015225b413982792c6e253200fc2450036007452880a912da192c03a807300ee01e452c898f2a7628e200ec0a911ae007c00e827304f258dc46940418c4a00de18695d0803f006c486401d8036243400e8625006e02a402088d70c4a0c2c36f95d10c9602a400f8077062e06f44b882d70dda589ca6b8ab50b7658ea020c30b0152259cae88317134100de33080370a7a1d8c3ab4037978a4e5c29596812c72579400e86df0e16006c48688ff11ba23cc47c9773053e13f422896d6803b0b2c48d401b8082010c44982cb015201d400e801f00ee006c4a18a53060e06f417089891456067c08d92e4803701040218893059602a403a801d003e01dc36d819b037a0b8400d8bc52e5200dc08d899d134624b44b88307033e4b9200dc07700ea066c17087610082007400d850b030e0cdc0b3831702b9066e0208043112609144a682cb048a297c183807500e6010c03b8079131e0b8416b906f033e28e2022c2d721e500de054801f0082010c4498761259e0c2c03a801d023601dc0de82cb006e262c4a7968f125500de00d80a900e6031c16b86ed11a60a84388830b008200dc0218045060253149728e9721da3d4c6ea90991dce3eec3fd819b04324a84026808b01ea42d419f809f064a1e84ac4901685975d4c165450983f24b5a1e7c6e127c10bfe37593528597091451a91a714b21b643b38a510b9a188c054896d0c9601dc03c85e905962534b1b8273065a19c416fc88d10a2166c0dcc1b914350b2e0548073008601dc1098279033e0a6c83542b9a0da0f3c74a424592260bfc15c80a900ea01cc020804300ee1424170824505360b2c513893b04f20b5c85a9067043a3a42165c2ff05721b6416595dd00ee01d41708041008625040cf82d720de086c74442cb80e60bfc054807705360ae491588c110ca01d417083130dce52cc4a082d705950916284801905720c4c122863f2c6e554c139820505be52cc4ce4509848a2394284863f11d91426284807705fe01e42f486e7057219440548073053614344c080430db2188c2e6906b29ae0ac4867450d85fe261a284c2ff130e09ccb1b82b904f224aa16fc6e7048a0bfc15c899f05be0c049848940879f0874868435185663cfa17fd70d048b091448d42df854250fa165c6d900860b2c83385970e090ae605482b912ca0914b868968857302a4122896912be0ae40cf82de857324bc3338245015225a403980410086011403c82b929ca254c17f8e6b1e6a3cfc1e583cf1e6e3ce42ba844c85ff02a44af86e1056652f44b342b98152091415c896885bf4c2449442b981520104021804529ca3a2c83d8953079e149c83f41b9856206e2122c0a9048a0ae4456918505be254c915897285bf149416f42b985be13e415c827b8dbe5b52122c2ff048a22d49ea424580e601e413d82b90cce0f04226804105fe109c38d87370eda3a940229155078e010c8458e410c920d44312870d015221f4300866f0ce6165c515895f048a30621a8c4270c4a02a446188bf10fa1ddc33987cd04e658dc4af827912750bfe13d8af504f602a44ae82df09f20ae436b96d5115a4614915897c85bf09ec15c86670e361cdc03a807300ee01e416f83c1089a1db42f48cb306a20bfc57a43518a02109c8b542df84f60b7c15c89d113861b544da8151177a1f4a16fc27b05721924333871b0e6e01d40398041008a01dc03c83f108461db44e885e90daa0b7c65a850d05ff173494242df8c4a010c3378f8d211a222c15b87772ea109ee02080450a3a5de4022851d08ea12dc13d82df0a1224cc1a882b91386505c4da42df84f60b7c28c846f13860bfc4da42dfa34209ec15c80410086011423a87a5096e0b7c1a8851b13865b448ce95051285146ea0b851a86a3010402297790fc90b7e15c88b3115a21948c282df0dce53a441796bc85bf0ae432489e525be27fa13dc2b904f60b7c36a96d509f2241a16fc27b05721924020850905be148c1a896d509f2233a1a8c6d713fd0b7e284893313aa1b7cbb2427b8dbe151c1a891a11166219445a887d057218943248667015200dc4ac89ff119a0b7c4f986e708fe19c433787030e0a09ec13e8425026e16a21a8c51d0572192429180770cce01e42f4871b008a11d43d284b713ca1cb44ed42df915a461415c8649015225644ea922b0ba9) (ReplayFast.packedGroup 6 0x68a66fc60f0c32106a66ec09b014209b266cc04b201e02fc000877499a704d4955425f831a097c02a839d2a165bc41d8834699a31c2cb494cc995460b5c5864c7981025b4a52cc02b18f1294e5298a58998f06540e04cc19d92401c1259010997b3f6c16690b2996f3fac78c82b51fc5319e39b8b4318ce2d425a1ccb70a5e14c45a14cb796b614b45a74be18de61bbc3788be097b70c341888bda94b329645994cb58ab63dfa659c0e3010d32c6163909098c72e2c6318af8994b0ebc32e841a9903065c1088c7980520aaa637c05503c6021a0c8c191034d319e2998b4498c75a5c5704c5da8fe45b262bc21d189f165c5384c47988e0c3c5e84c0b80fe021414d4c0995460c4c5464bc59fd23fc43368ff297172e2c576852d15bd2e2e298852f15a12c962a9855122cd2c6e57c8b11084e2b3a52ccb1b06262c92529ca5314b12e0e5c18c2517ee0c345d54b8397062e2c1898bc897070c441878b8096332c645de8bc5177a2a5258cca7f17e22c640cf8b8296fb2c641808b7c97e30c3c5494bc586262af25dec311061a2aa2124c30b20d2419483c824914f92caea8581a9051609a2591c6f3059d2c7e30689c894bf40f42cb903084cb09941ff861e94b32cac1868b2294a70c441878b1894a30eac27d84e28e3b17bc353871d09bd293632b84a89483051c51fc511147b0ee4aef4a3986061b7cb8f4a358a5e4fe2517c147187928ae29692670cda5c22513c1d729d527be0a395de8f6b131c3da49db8c1611f22d1c5bd16cd1206375887110ca4fa42d184810e05211e32796768e5730145ed842717ed1b8616b86ed0e0d18f698485270c7a48f453d463d8c7a48f4581463d944e1b848c1923d1456564c3b48af52d622c3438785170c7a1cac6298c09075613ec213829f13de464c1a789db2eda211c91f88570aba12dc239844f08b2291c37c8c6693df13ec1d58861247e276a370d593145628bcb58923d0dc227bc60246e1ad6248f43b486e10b1216ec3978ca5180a0a7c3769183192218f4627935318c528be2e68b67258a229c91e95f3155128aeb588517247a31f464085cd16ce4b1445395f317e1289e91e8b152d6248f458882fb0c5e48f42e68b6710a24b1444688a72c8626d45c44a1b9e8a0ca478e4517a9c6182c28b4a1381064e52506c8910d3d281e36e931e9407189c2138b1e93ff0e1c1aa49fb861a00724fbd64f147d27ce298852f18ad27a6093817493cb00645fa49e1ab0611da4edc1472eda138a4eac64d0c924f224e8c1eb03ce08d2468c12b070223424e5c6e70a5e1ce24c5d22d293a1b3c154898a8be30c0c2f849c38bee17ccb5943b582b60ed21d4c52f0e661cf439f884b27f9043e01d812d01b21dd2009c1d90751003e0e580130f320304006800f021d2176104831504d91cce29788c50e7a14bc46297210e661bcc55147338e6614bc462940310ba270c603485d8a5e2314a0188b709fa2172399c7670c6e1ccc293852f118a500c27c88b710bb1cf439f885d0d4a17ac3908c06938714bc462885c89cb0eacbb284ff09c926f6acf80ba93730e8422649b584f2585a4d9c70f2c6526be1648db4935739ec75484891d45269e154896493475c0ca2e49a1862e0cda4cfc51f0b05267628882fc932703e40a5401b80365e8a1a1c01b06850ed600d83b4931f006cb4c498b803631ba4c4c01b2cbd261e00d96d886eb006c1ba4983803658524c0c01b24f125f600d927c85fb006c17e4155803605524bcc01b237d25ce00d940a851b006c146497180364c3a4b6c01b26290a4e00d829292d3006c9494967803649ea4b2c01b24490ec600d83b092c3006c917495f80364832233c01b08cd257600d91da92b3006c8e94035803600d2043c01b010d255674f82192105254eb21895191da227a4a7c62b0db24decb999222929b1c54b4246cb80361b2c15482a7040a31ba4a1c26f2b19240e2c486e112051aee36686c30d921aecb63494180360e7c93841138252044a49dc38b25792436317890c9047013c41140bd81a602f200ec2a1003924de3689610926b14bcb6d49078dba241a3f5c62f0fd523fe30d88fe822b013c08a42bf89f60afa499c71924bd0d2e024834a8f9f07dc3e7492f8dae53ba496c30d24e9235e36c88d692570df4afb49298ec64caa48dc5412ec5244e18c926e91a70c64469490d8db653423e8c3830fa1241e38593ae82f71c3c0bd48ff8c164d6a433c6db10cd23e637f94f491e71b64a6d489d8dbe2272476c6db2995239636c94bc91bb1b9cafd48d78dce580a051c6150145009e711802691a7080493640ad80360e8c0f6929280e756d42a9964680230f2c005878f015a001c00880729047036c4d945f18eee1fe415094af0be20b9a289d73126490fbe02880570832249c469854500ae01441dc841b0cba195c3228891120223dc48889092d9a230c962887d11ae23c41f7834f11ba247c41186d50a25208e1dc805100ae224420d86450cae244432e89092d9a230c43e88d711e20fbc1a792c51046241246ec625120a16f436e859891af109c313866f0b86245a469c92700a2015c44884190a56468c469891711fa23c437388d72306247a46bd20524c21ce448486450dfe593a469c3af00ae014420d865d11220fbc1a7925b124e106429589051222242448b92f32889233eb5e92f12889)) (q (ReplayFast.packedGroup 6 0x59a430f8197055536be027804d1f5d36b602680491d71017602e8d0f9b5240840ea8ff480bb108c8218d0f00ba36b46d74d0f8846410c3078d571ae6343c3ce80111f3936be73f8ffb01ae00426d6c0d7085e10ac7428e810b2e30ea6d4c1d303b63ff26d3d54d03ca5a240d24a5f94be3fe26d0cec105623b1a6cfc05503be021a6cdc385071a0dfc7b995a51eed36466c88fa7056e3eea5b4cb691b330acc15a8ff69b2f365c7ad81d51e65365e0e981db1e7936560dc8f3c90f721ec79082b11e35364e83a82b32101364615982b51f51363e57a84271595361630c955698bb4ffc7f44b25964a31726bfc0d701963bea6bec6612c5d2c7e58f87589a8b0e8c6a2876c9af757942684d7981ae036c7434185830a2bd26bbc4f728b935d604595b49a97036c6a54d73825e04b40928f989963291478a8f211e0a32c47924d71870a0d522e8d0d1217e0acc7a845c78bb217442e38c96996701446594d6fa8423b926b5d0df0712435a6b4cd4d1cda39c47338e7503b600fc1c495a89aaf3ca48218f211e0a39a47978f270252355a6b3c40d241d3596166819c97132fc45c44d5f80a2393c4b04d5b9ab645bc1c191589ab70e341bf91609aaf076c0084d519aa2355c06b80d11cc1355e74180cb1d91354606980db019a398a281c4d50a05353e80890131f2e0e343ce4d4d8266049c7844d4b819a3bea642cec311463b7a0c2c5c3190906060c08185010d19de1d184d08ceb19dc2f586749a93156487046dda5d21b74a134d29825a34a26a3c0cf1d9135162f39781010d350e1f194c89a83190c4de4d359e1e3dbc0258d348b5f39cc7878f6f0072012c09385ae9a7b012475d4c4f8432313a69bd6710f7934d6093803f0b5d34be2a184d09a5b0e3c3ce4d29826204947d04a45948a02fa68fc127026a3c4268bc4872ae9343e73c8e8107121e7267cc0e519d9332e16382c91435001e94a800701552c6e075844c96335464a8d839f08f1186e25281208c330ccc19d83190ed9183e797879d1f450fd631c9662849309241fa860f0aa6343a307cd1707eb0924694854707ea183c71e855b1c960e540a185ed0c0e34d2307c5470aa2154c71b8395028617b43038d2c87eb09241fa8de70aa6377a1fac24907ea154c1598dfc87eb0acc70342499a52092469b85471ade35ec697854b1aee0fd406e8d5b065a33e46b282b31abd0fd66bd87170e2a0fd468f849f18c50fd61fa8d6f0c1e0e142368d688c1f1e7467c43f5872a1c543898cf90bda347c30381431abe075c0ed8d5b07ea35fa303c4d108fe55d22f6c395093e136e09e84d087eb1a4c3b6424989b60cbc12483f51c0d092612487170e2a2e2a26dc2490e2e1c542a38c631cb90fd66f382b31a2d0926124830b0c32183c20b836126ea0fd43038329064a1a7c2f684db0e2e39746e9852f15ca2b9c33694188bdb152c72e44db8e2a186c30387190e26395c70881651631092630c860f083a038420b836d26ea1b2435f977b07ea332c69e854b0a9e35042f684af0282021c1248d451a82152c38b87150e26151c6a182a5177a2fc458b8aed16162c6c58886f72766191c53d8b032e46136c4834d458e2a186c30387190e26387c70b833102ca37c458cc23b146d092607087150c36183c30387190e260a5c34e95c318de09a411b8a371be2181c30d82370e2a1c6458c82489a871c545544d418e2a1c6455e4d3d99961864307841d01c2105c1b687150c0e1c6438985471c3234f472e832f1bce0cc43b6869d179a0b1c1628d351b6604e46374d3d9c321c5c38a8713162e2bb427e8e511c0e0b940b08d4e99971864307841706c24dd46658e191a7a0c441878e5d1a8206ac9088aa09a83186c3078a7d066209a269ece190e322ad472e9211065e379c1628a9499971c5c38c87130a8e14bc9828ae5155e332c91085f1117d332e38b8719155e0c3c54d45ed893e3854a518d4905ca38021face3d0e2e1c5436486bf0c32183c5c585ed096a12bc6968395083a1c5c36486190c0e1c6435b8ccb1a8a05840af809b07ea0574225847a9997391438c8329065e384c6ef8dfd05ca0b1c54a45ed8d921afc71e87170e2a2e2cbbd86190c1e04e408d80290202351469d80e1018e090420b849f06da38dcad6828d0a92071c6e38e3902ca50942f68cca9a771864307841c9a6f39146c185531cb934c638a87170a890fe61c2833d07f10fce302861507e534be6bd854f1ae534ae94d95d49a53183c30c84169a4308b4b1541cf9a42073c0ec81cb213d073e690908f039e42f2690c1cd03b6075c84a425b831a096a68cd46f0c7d345609e83429a270974688c1df0379343685d91030cda444249bc2a9126d261e4c38c3898ef2a5c1898a80974b2fb45868c771749342e37f84b0939714bc9ed89ca99fb0b5c0d88b2292e7197438c919112e61b14b2749a7862a4dc44999507134d33c62c585c312a5003e125800e92ab04bc3c2476f870a004215cc2b90ede2552677c35b006933b61cc844c99d703347774ce9869a00d250ec5810afa285609f80ef0e5925fe8dd9185054a0c3ca6c493fa33a1b7c1108a15143a24fc4bf4221916a4b141108b66942b467445a92c516ce1d8457a85cd142a088239dc6330e75338e9df922a91171164264847885b71c3c21383ab0ce6222c90c82db110508ae1158ce1831e) (q (ReplayFast.packedGroup 6 0x10962e785d70b8a325a16fc3490c46296416f867486931094577428d82c6199c19980e90536260c1e0834904e2542ca0e85e9051a117c0ba87bf0f4612d46cb8d350f9e0e341c28f728f9f05d43e0925900160124758445faa1635aa146d50b10f50706007874b00e60ccc139819702c6295c3b187e3038201442099557051a0a1c99e825d06f60e8c9b282ab25a2507443d827f0517353422f427f81b6286c5508a9514ca2a7c2de87ce8383199c3b1800f0e961f8c039833301d2065c0b18a57050a1d1cba98715038209fc116822904620a449c1941d0c3e0d0c6a284ed241e470c235828b06f621ec6a68d6b08bf49640ba8d971b661efa145d5ad2d1909fe333827e8383199c3b1800f0e961f8c039833301d2065c0b18a570e8e5d4c143933d0516260c1a18d450692483c13881c1005e058c22f8c7b2d1901ce007874b00e60cca5f5c0d9019a3b4477185971db901ce3b1866700e60e7ca8c816a9437286c87a8fc9059242921eecbeb17fa2fe41ee8bfa9437286c7de82c51f61286e16382cd2135282e16382cd2139183e27e8aa68b830b1c1669002884b2c0457f8ae315f60f7627e978484ff150c6d740c99586286c570407382d614945058667032e5d4c007874b0e8e05ac29280c90e861d8c03940c981d21c542e0918d1a8101ce0b5846908de149433383dd0a8636bc116822904620a449f980c91b32353403981750f7e1e8c6428eb31e2e023c65840c9a83a372421280c91a9a036c0ba87bf0f4612d46cb92590096012475640c981921c54be7861f081a483c13f860f14b31734b9243dd8e2a0a1c145962b012e09c4a948a58801f065c007816314760f74191939687bb065c007816314760f749cb4a578d7a295a1eec197001e058c51d938d012a1d8c38a86670e920c5c22f847b0d720f741cf80eb2b1a0f6c05c9331190308444a6c02f02b90f7633387632ea60c9c6c292f9001e058c0cb831708be11ec33387632ea60c9c6c28a3b271a025439b894d2ca610640ae839501e60f746408d4d02ea1ef43df88090f4604347bc8f7b0a9a14d45618a1b89fe2bda1eecde307b925360078163032e0c5c22f847b0cce1d8cba983271b0a0c2c51d938d114610641ca843707bb199c1ee8d910bd25ce4a3d445f88be116cb46400f8ec6003c19187908fc70e7c6bd479182860b840428d7a8c3313ec2808aea886f10dc5618ab1150e2bdc31395d0886f109c2ac8a811556227456643498c165cf213fc6670bbe36a42e39020819303446d08ec480e703346758ee905623b4a007c7632ea6065c38a866702d614942378469163203241098349066618646c2830b0e921d1418b841d0c2a519c36981dd2b5603cc0078c811a9a01cc0ba87bf0f4632147598f170293023c52240739a9a11ac0ba84250f7e1f0c3d1810d129a01cc0eb81cb1e8501ce0ba87c324b21e44000843700e63dc2007c46b1bc636440a483dd11f219dc091800f007604343d387e31436495c13f84251981286e0eb81cb2005003e7828f211d5e286c665800e884b10b42128ac29b671e8c25a410b8216257a1a4c0c90cce05ac237876308d22c6419382872902555c330841d083257941a496fa9ad7036c0668ceb1da60adc75940c98cce05ac237876308d22c6429281970e2a51846e283330e921d1420e86090c2a26f4369807d019209bc9b384bf1b225e5c663846b039e3534a0e817524b21efc6b587a3096a37741c28db29b8b5184b1580992721366680d8d991e5136be6058c7909a136b651d93969b23199c6f185df07b9353ea6e87bf0f460414ad08f90990b56840828f8e929b3d347a48f41039a1e421a5c34b1d6912d60828d90829340347cb900102923c7a1eec3dd1b8911ae0258dac832b065401a43dda08647546a78db086f3198417ac41d08320edc1bc42ab809636ba0cbc4b5017202cc1a780050e2a25343a3961d08e211ac3a186d3032e11b417a821107da0f7438a86d31be20aaa640c0d91909253625a80b908e20e6c235894d02863204af28dfd8ec613424a6c763129933ae06d8cea929b12d41f683dd01720d3c0028471073611ac38a8667129a13440408c811bfa02dc05c833304b20a6a6fed4811bf7473cbc14c81869e001438a87490e8a0c5c18c961d19021b4a4a6c34f000a1c544a64df1820e05aa17ac2f502d537166e28f28929b2534af287492c3a0bc418c8c809bd30b147ca4de39a8e3212277caf515a61bac277487b96d221ea277caf511e62bba25ac76308e20e6c235846d09de35ec236846b073611c425a84ef069e001438a81431bc60cca277c16b069e00143a4834709dd379e4b7952e94b329643694d4d825a353225ac46b1bce03a413797710dfa1d2c0fe84b49bcf11b44b844ef8e2a1d2c18b87451bce13bcb174de78e2a180c304875909de0c5c0b581092d19351e06e8d469bc708a411883470cc2187a6f0c1d903a2075c6e890749bbf479c94e95d49bbb3dbc3368f729b9b04a47904d6b9b9a35aa6e5cdd11b95183e307837f208d376e97d8034832306440d38dd98b2a1b4a6e8d1eb039d37361c2838d21b1372e0e981db20d53726562842715dd34d669a8f7c9b8f00fc92c4dc59e3e19b47974d4f8846183c3368d4e942f3ef47ab910521f641cc50b8e9a9b8729640ae4db387123df26d8d0430f3a3e7a155c7150da6) (ReplayFast.packedGroup 6 0x1e420dcd46507e1063e0c781a68147188c36c94df29d1003e007832f0146003c19495e4804356b4010815c830b259420d40a3830a003c0a0857b04de5d4c194833128da4d941cd80852a66028c33b887b096e594c1a5816103720bec13641b9810a09bc25b93b9018e00ac0d181b886970cc419496532ea6295c72780c7267a09b60d481b988be09b41a581b91f5641d4163908486970d2c33685ab06060c1c4a18b3084db24fc1ee87e30bd9061600781410af60ca419880a30cee21ec137975328da4d941cd839506f60214038953302e61c5425b86612ca6263c20d8891279a14ac30e83bb075e26f413681a90386117c0e7842509f2173c0c2827b0696158a0c2c8b3116e21943bc855f15ea0614b2145cf8a562bec5b4442594ae05bc8c8815d002f005c21289430ac7252406e894c8147003c0a0857b0cee12dc05180e106620ca4a369533010a0e6c9b2856302ca08d48f581a5122655da2b1c0e12ca64c247278a571476031c9c18dc112264ecc0d591eb08be4fc42b185cf069617b60dc8d931e79173e6c786df05ae1bb4383950111425a5455a45638a562da46c78a2117a24d5c5e940a3801e15ec051846f08d2059438a826f28da0cc40388085046a04243a1898e8147594c3309309001e05042bd867710f605cc25b826f28da54cc198832911a601c4042839507364d9447f898f0836295c0e19241232214aca3381990d4e286c05183dd0ac621643bb85ed069617342e7937a8d4f14ac4a986a70d5623945b48af7084e2e5c62588631889239657d8d8f05ae272438388e50606228460d8c21265e30324a9d2f70a562c7c1a5930116d2254c57a842718a12da65ec84271e952c7e97b8afb1b1e33c416b8ab50606272257dca971443109c57a8be926422f7a2d5c5ab1f6d27267dd90eb059a426249fcbf317922c9c49f8bf4929b41ac86782b1217925260dc8f3d0f3a3eaa4a1c34b0b8621ba212caf5084e31441818c0e802f005c336842490f7003c19495e5281917b67be9105056644aa146ca67060629e20e0cb7706062cc2007c00f027a0a343b185ed093607022f6c763051a003c2f6813d023e55e4191816b08b212842378b1e8f9f04b492c4749806a25841a6428d851a1e0400745cf89fa140461c428d801e0a343b18749094213242f687150cce173cabc816718b211bcaa3953f29411d2609e84d1010a517c0d2428d801e1d8c2f6828d0e92199c2e7852508de11a49d089c9099218543a2d4a52e01173eabc816a851b199ca4085df0cce0a3428e85250b9e0a340079481272e5794a47959101e6117c28e85af0e8a036c0c295711b291d162178553196e11ac7b38f3b05623d622d7cb691e363c841588f2288d753748f495a088bf11ac5108f61056a41f2146cdad001e0a34af2845e88d7288415982b11e6d117e007839b027a37f2212c1b921010d2e64f8ca719310a361a7800508e21c543a28948802304b48ec400f8022003c0a1845e801f1c54008800f0e961d0c43d846f08d2369c199428b80562532051c18517922fd4181912a801f028c008800f0f9e0ccc0f281a502e200ac01795070a220572051c7450e92004400787150cce21ec288852508de11a418b831902ce028c1458715021201f49a8841c8517563403e8109834a51546ec409b8dc6316a02ec39f1a5d00462358569051a004202dc1e1198d0046235800f0cce0044bb58942802311ac3a1874b0ad2003c333876f02ce05c4292846f08d211b438a8511013601742938afb0212104c02d8d4d04b235a40ba834b0f8616bc1c6801107ee3ac212cd4770969042619987150cce483c084944b081e0a1c321954b04b1042657d810900b7016c033828a8213353457d817506961efc3e087a32b5e109425a804b1e190176333876f00ba355c80d8da91b61026e08c8d510da60424028809b08265b3c153840f19d128a60278d3c928715a42a189428f2335cc6e68f048edf0e8c2f4931101020aaa235c46b0ede1d8c3c84a178b9a2db23b7c32308d71d8c23545c79bc2372a212c5c7084a1e0a235c00f0cce11aca4085df10f6149423683330aea28a46a68bf9142e036c0ba87bf0f4612d46cb8f730ede39d250bca171efa0ad4844434b9a9a35440ba87bf0f861e8c25a8d971efa0d2c7b94bf9a9020b7a514c05d206a406c7cf8a291e512bee01d803d007239aa52cc02d2c6121ee00781708fc716f42e68c008f9f003c0b345cfabca250a235d75308d50de620c839506f111ae3a28749001e1c543338327062e08d423545c5800a08d465f8dbf1b9e315c6c3446b82e2059c288852508de190caa5962e88bf079c17042df94b22bfc2e18afa85570e5498c4073875e106a007c073001e1d8c146c54304ff050c0e0c4d1032f02141704073801e1d1c3a1874b032e1c54039816314ae0a14199827301d2070404180810246132c14684090826555c2079777050e4cf412e8983055616e496891e3283a21ec13f82de851b070426581230102020c007874b0e86065c039816306660a143a387630e2a12dc333828d017208b41148231050e15d430f840d08be3bfc0e1445fa83a199c23585b923f621ec6b582df82ea0a2c3df84250f4612d46cd8f7c851b0ccc074827302c60a1452b97530e2a199c4c1829b267a0a3421183e708020f6cb2982571afa16e4aa086d505bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272640a83668fef575477247b38fee2c4a1b1c89906c61eca05fc79f017d1b2e36786ca936b03340bb49a18dae482a49dc55b12750de637183788dbb18ac36e498f861a2fc24c4c629136917b62f68df492a703646a34577825a347a2bac5770ae90b0e35882c2929b192c9db49438c4e592229dc6d90a75004e06e801282a31b6c0a843bf8c8e0efa49cc6ff1311239602780491de9171e6e885c691470b1c1628fb28f2315645da476f81ae34ca3a8c9f319051d3e51e85448d4f52fc2cd456798ce2d0c5b1434b80ae00d44b0834508f5073e1a581ce8ac7480c904893c8a172cd413c8b9089df036c0668ef8877b3d3c7c4866d1ef50eee866913b0cda44a21bcd4e5270e51821a4c15b0a89065602b95a306e606521a1c0ef2b190846a568672839f3894621416994d22a5c5408ac715562b341828508802f0844292821102d2003c00b93730cce073a108c16906f203a4007801726e646f42778017001e46f436186c10d6a19840b4837901d21c5433382110686025411882290c3e0edc49c4343868605aa108d1bd0d824dcc108932d06910de60b4800f002e4dcc33383bb0a4a073e0e78379265a555a1ddc34302d2003c00b9373077646f41de84ef89de0f8c51d44ef8f2251c21dec017001e46f436186b527b205a41a1866709de084418b816b077a24e2277c017001e46f43618c7b26e6199c2c1837928fa51844729247019111a606880dd1dc90eee13780eb0b0505a61dd8525001e005c1dd8343229e003c1a18469002e4cb4137816888d3003c00b83bb26e619843a88dfb14750d0e0078017265a4dcc1a14169a6a205a21ddc017001e4dcc99683430776199c0e781708777005c0079373265a0d0c8de86c10cce0d2428e8582869309bc35343438cc254cc1bc80e1018e00b41dd96fc84cb099404e4211873e25320e7c39f0ae225320d4c12d024e3c4a083c12d02663d7200bc211001e005c083853d10c606a40b1931b2aae14f406f87150cce0a140af93e5039e522c6c241a9802e0844083853d10c6003caab80df012a057ca459428820f199c0838211002e058c0d441cf9392228a0d4c53d002e003c333826f10c606a40e7839f2a66546c26886611476050c05c83430ea5073e0e7874f03520ebc007886304de005c333841b072a0aac4a9814301720d0e4e4833a839f06a400784b724ee2f641a7839b12a60b7c277917b20c615648b741a98a82199c2b381cf0422005c185815f001e469c18b83190351073e00b826f04220254007854127521ad436286c314764e0c4f081c394b20d7a083c53d0edd005e00b8525020e54cc0b84107802e08440b8895302c20e6c1f840178a7a5d4c13783430cce159c108871512861d3418c93510a8217b4083801708d211bc369401792860c6433385670686150400b830b001e06a60648348802f250c3a788630686199c2b382112b3a003c0a08953064a19dc155837b26ca0c64190898f0d1e070c0e7854108360eec2b1815d035235fc00b850a9287218c00788a3001e08444a9816107362c7a1a1c94310c6522c10886670ace0d0c00789a0868705040b083170685250e2b2856b02e11d2606680d31cc9183e28084fb174d16e65d48ba109fe2e4a21bd0d51f72425c6b28f5086930d248b54107820e370a1a4c43720b9084629e82108457408c7d282c92015084657d852b001e1c5425b8667263645fc33083af0a4a2f7c05980b9016e218ca0393a12916183ca9984010812546c1f382851476187c9d491c1042208ac4e481930b721dbc4a1834905be2fac6a78f8c8c1f199c57d917f0a4a1dbc431800f29164e8498d87490df61d3416f9153222a3f748bd82c71536183c54e4749801e2bec333876f10c62f7c05b80b9075e19849d491c11392555c20d839512a61d225f4c6470c962a2a5efcafb0a4a05ba5ecd61b14761d4a5e2c64104752dde09381331f852db616682c921f12da67e68fb5058a3f0a57dc00f0e2a199c57d856504de218c4a4866127422db40b3948b06760cdc4e48229016208c4085861f0ede359c5b44b6d801e2bec2b288630282254c33b82e126ca2da616f913f1f1a0acc88a48a3a9160cda3a4cb6911461d225b4d0531fe23dfc6a5846a95f705ac007895307362bec1928b1f94764ea257dc541001e15ac0a086770cce159c47291a70191295e51089cf09f62812514c4fb16b128864d88a1909fe27c24e4c3190535263e74a8eab0cda3a924a4c07100da13423a4cbc50e9211ac4a48f5092a715aca364567873e159c4a6ca1309a125267c6866d1efd250e8e69023056a3ffa49fc1d724b123968b590e50cda45ea469d4431dc918661cf844c8193032430c8acd09fa2b02285cfd11efe356c3ce424d849a142c46990d28e93474480a434390c609bc26883430736295c8c8937111fd06e60dc846f08d211b41f986d283730a140dc46a78cc21c541bc809d018e1824016977f2df61a9a04ac09501750ec61d88cef0e91234e127909282171b3c366810a912b012c51443bd877a296243dc1bd2181171e2e38de120ce075485e4863810a51ea3f1d0411aba255467b4791a39e28ea3a2c1ed19651a9e3308744849b093428545ed9c924f322e7c1df198d08f63028617047915ee30286170475158e30493a2884b180cb5143dd8db6225464d434b8b9a170c61f426d9a9a) (ReplayFast.packedGroup 6 0xccc346833683430f840d046918d220c1c959469196c20c04611434995620c0c57b419380f22bd41a48bfc80f305c40c987a5163601e233fd6f125a1141611692d088bb04ac22e4003a01e33643ba87990006507a276c00124b1117609b8f98868f04cc0938fbe854745cc7eb848922b901e603c816a847f036c6da407982e2064c03c87a507c611d203cc079032608fc3d241938326151211fcb2102e1080e6478a29167d01e60c982030d22064c03c82038a8a1e9203cc19309da18ec101834913e61b2c03c4203884658a40a3854513e631fc1918b890512080c0538475068e0d3c1cc94971abe11dc36a823f178e19fc5cc423f8ea208fa101c2950c76224c11d89d10406069211fc28905aa11d41cc81fd084605c423a9473014e0d3ca8e94972e7e117423b86d5047e19fc1519261117e1ddc282871f25d2311c6064505990a18ac282467f97de314211fcbe1047e2eec5e188c1117e21943fc87070976305c5cf87df17cd13b6b1481930a8a0a5419d867f0c7613b48f083ff068d1d4660983030ea113b614a833b0cfe13b21a3cbf108ea0e641a34bf188ea07f45f844ed8c762964276847497a746acaef4b89971232625d3cba71621252e4a5972080ff01fc9eb4bc397c21ce20c9c19309e12e9e551830f156d1aa62138c7689d72ed458841938d521e942758c69032648cc3b6415584065bac0aa4a45819a29125c4cb890aa2152481c4b89a28e153481b4b7d971229fa590c0eb012923960948fa090c3302ca3c471fa04a44642ab911a8d53064c348c1712a3611d20c9c2fd0325130e1048315098516661cc8393069911563198ba685d71a4434a833a83270bac22d96b10e2e23948d49331028e14ac94183f528c610fc1a7835b016e31a40aa847728e6327c0c986d511fe555cad285bb0d2611541918599192e2f4c1268a37131e2df22cccc83146e1aa438f8c110b311aa65e186a888ab0ccc1858861192e28dc3548455180d21866418a370d521c7c2ccc30714e21664430918528060702354c6a9164130461838a52980f0c1c5384bd3a28e450c2ad903897874a4455d48e585d62392590c73d28061bc463246a9918222fc43287f917861aa459086db18592f0e5e18c1724ce30b25e1c2a116412396472865707722f0a151cbd305463122590d21d16420bba5e1c17108ea51840fe841a91cb111c4b848038dce52c4382423f985a2f0c11f8c06861330c458942eb852a4cecb3083091822084c3338717077213c4afa82eb219640ac897855b026a036489386910802102489b88e503b20e3c952803b1ec90bae29582eb0a023112175c1472d620baa184d33b18220c2422d96b10e2e0ee46338c3510062c5a61acc670772116c38b8c35100711dcafa86570d6a1b5423a834f03fa05c405380b511fe108c34885b110063214628cc51264d200e22a937b1006314645a882507a530d66338717077257d422d84770cae14acb5886b508ea0d3c0fe8171014e02d447f84230d2216c497f8bbb0e72230c46288250ef20f4c2ae8c3509763142608c29518210c2614a830918230ce438b83b92bea0c72401c303156a16fc60744eda992547434e4309ad6213c41848b170a020c0c608430998ce1c5c27695f50cae051c29584d3194e1ad436a8475069e07f418481710a021c7c05a8c8511fe1a442d8850524c221ba282c8c311824b14432859d06060ac455a9349181d0c2636a86b503e6195c14a82132d620d3c0fe8171016a23fc34885b125fe2eec39c88c3118222fc96288650ff22c04184830b18b60ccc16a8707269212ec63043098612200c40285050c5a16649948ab50b7e30b2653c45b08ed32161818c0c86134ca418444e78c9246d427347a58f4a321258dd1830c6e5394304860306f2545458d4c9b88ba11d49cf897098ff31fc64d4c99a07645242ab914c98d331a4bc449f393e6326264fc2072e39326e897902b0aa244d264bd12f2056156c8934c85990a326c2a8855322c5321682a905b0a9e41323d2cc970f4931fe6428c7e9907320c2ab85592249326e8b4855b22e1326682e91730aa245e2278c45b0e9e13c2634d78720b2155482947a598d21e9482b4c678e2e49324f9cc6713e5325e2a4854d0a96412a634c5570ab245920a4c0cd029127ce830855722e91d464f9875118d132162a4854d2051320e8148555204d31fe816855722611d46296875098cf15242a69058984b304c61249e593ca308a175cabb162e0bac548468b8cfe1a2a62dcbc3062230b2625c63b244d31165678aab15025adc5654c3f8c12184434f4c31957600645534c219bde5ae25e3cbc7252e30c25efc657087e2f7c97a4c1b95462a3455b8b0f061a22724f2c9e519252ff657c8ab117b7006454e4b9997322f6c608468b8d16187a5cbcfcf1fba16847da4b91851629640808dda8c1f183c5c884fd172d1df6319877c97f70e8c1cf869c8efb07dc3be4bf99d7e092c7da4bf18cae10825f7c4fb0a0231fc5f78c8297d700141c4837d1c612f7e862841a97b3014402b841889bb4574a5490b085cf137417381f714c52ed655b831115191c76393871d0e492ea69029260974f18ac5384b938a5e2b9a511d7d114452d0e1b88034963f198c10485cf04e11d5637e8754931f263c1898a7e95f700645c04a3d81ca186251dc33d06fa0d9a4f0c55302ed)) (q (ReplayFast.packedGroup 6 0x16442ef81b904720cbcaa5405d8876147402e84b1011206e42bd80b118ad06e62ca81a6811310ec28e805d09622e3400d8e492a5a04645f58089198e33a405acd6319ee0acc6ae40898c2e181411b8e492a5a04645f58e212a72064c6b18ceb1955017605a851d11ca54c428e843b016a1db4472814300ba2e3430b8605046e02240b385c514ae086c53884e9028e1db429586c10d9e1b1c0dc800f16e62cec9cd8b54811310ec28e8cf50c2e181411b843b1c92147405a88e5100e1db43a58b8d17d6001401f834f0b2233442f6849b292a1494007826f2a72518405d808905021f3c6ac8c9f0c5d0a0667f8d070502335a2f6ccd50bd902d619d8b8d0c0a183434d843b1c922fac28e8617100e33bc66c857b248202d40b186192ab63344a9c8ce699eb0e7ca8c4b8d887616441d197572b4e342a472c8e50ed902965c680a4999751846fa40a5800a00fc6c08ccb014a53aa52bc3f3000a0d3c2c897b919ea382c0e78c409443288452b92a70a0226b2394c3050e51342e0f4954a9a0334146c682b51bad33d60028d8d0b2e382a66ac0b318af058c0854a23800a0d3c2c88e27144508f611e80051c1e397c66a8c571b3933c61cf857128f133be7078d1b056e367265bc005007e029465b92c9254a33fa674c005007e33a210dc217043632ea2f6d4610bd933ae096812719e933a692c8cb7825a04cc68042398c2e181411c8005069e32da673cd811a3600446a94cab9b8e00125fecbfd195636aa662cd552f9e5eec5384c4f800a33146c68c4f1c1532e60528d5901aa32e266dc4a5023d33662ca875099a302946b680dd1ab1332e6ce81c91b71331e66397b303a236225fec04f0092339a5c6d55d2ac12e1e5c38bfd1719331ebd98dba934719944d14cc180e201ac2264cbf95ea283c2df8a10996f389cbce8a708963183430284b0993718343028c9b0d3532c6038806f2ead329e6538d5d02523472653c1270266348a64fc28119b5326ebdf869e84333a84843821921a91a268a2855b229519f633e868896d32da4163888a993304a40998fa4992f0c2458b4bfb9a622fea64acb0d09762b625b7caa316de2ada647c133191d12c624d84b092c3258423b41a5834a08d2649caa509762a625c2cb8516fe12ec5c04c8f825204dc7d04bfba4961512505ca0b0dda1bcc58a4a0b954a1b9c55444b197f6136a08bc4b11416045a646d019059240125b6d0a916da3f32642d1392266155489641978106065a472c74b066511762658144868f11741a388e52039320e0e78427171124b65468b05125a2ada640ca6714f6299400c8a7698ff08d4b6e823a98cf0ddc6854c65959e2b2c5558019152d1cae5868aa31622006455b46a983361aa43954c618dce533c3834b9983de5f1c2f44b218dda2c8258dc03b007e3dd2505d0f911170b3485047498e922c6c74345ad88b20e4c1cc84ab0d6a222a1d2c4c906da0e92258c129173111ce25881fd08e506fe2d681be9147282c4518fc098a31b9c3798c5098b73c247a182cd1ea930d636884b0980700ec3c14b218dd2300a35bc43b08f21adcacf4a5fa85e297c61a45778aee2c82628c6ef18012e661638116964334a4590812b1e09117609a845c8e572e645c1872b084e30ac1868bc0988f37a47cc4bad8b8617345d64c45871616a252fc5510a9e409a317d03d14be40cc80285a1192908960cf862f04491b8625d86e0986b44a42ad902c9863212c4629234984b1144296817a984712ecbc24c178976304e36d86e098231b9c36b87dc85ff1b6417f4c0d853e0bfa353c6230d4d139e22884e69313170c4c44a478de2291a4bbc6f912ed291e3798a46980f06f42d940a38b9a028a5fed291178d2f9636b8702948f1b9c5f243dd85420f72157c8650db6188c2e682af148d217e42f96248a1b0a7c2864989ad82217c4c442c1ac8a0b042404bf190be19ba5f7c5cd16cd2f9e8998fc7090e44f25f0d2e90e4618cc538487f8c4a1b5c324975123de22d4459887310ca170c43f84850e052f4e36f8cd08dbb0d3c36e4bcb854a241a308c6090c221a625e1cb8322392e7e2878bd287fb0ff41d94b89991a2bd2592d77d2ddd2c862bb8d291e552c6e3a480cb1d9d28a65758303155d26e60eb80cf12a90fce002834f07e524ee01d80391cdd22a61a294c88d2b021404086948ea3079c0d145af8b5e156c22f46d58d2e33b2050c0a119010d261a486d48e3f0804a8b4349964a0d2236acb2520b11a564ae90c08d1b0e746374567851e512a1f6c0f10d2a26e21a4d0610a9e414a146cd21045a00acaa24193851a0c041838aba80f337b403c92dd29ca326c9194079869201e417e8c62816f25849cc803480f305ac1a4819300f202dc82d81711f0a45c409a9135248a4dc4aab8f01019a05fc15987bf221a1e8c97581051fa9083618a828726e20ccc4548234816f0d242b3817102ae054c38c819308ea3a4c34680b706ba0fb41ad8035041a477ca38468d85fa03222b3c17106920bf405c80c8869305ac1a4868d028e01e434886d5184a159c15081f705da200445c871f233a324a38fd19d17951b5603c83490d22064c81691310daa1c7c0c9876d22791c7e333843f127644a236ac07906921a340c98c630d221b521a4c68d18c6064c03c962906921b5606491348d1b01e457a82fd17f9064e0c9816a87c3) (q (ReplayFast.packedGroup 6 0x21c448b95f912091b5618c827311c22364bc0850912111b4e37392cd088616ec2c384b717c91b3e367830706062cb2367cc1f06022d621e7c307079d124e19b833b06164b8220bc92711b2235439d88e8867f014c981411189460482051c42119f2105a005cabf0de21c34367800b138a27044e395950dc64c2457a925d167a310c2988b0d249e230445d8977181e11444c3400b80165c34564400b801612ec0519595261257ac59b40a3ab2a30ea005c6f10016565461d8531249e23044328c128017192437888f30c461734051941729d214c4453889f10fa20c42ff8671070a03740e884331056203c005835302220cfc19e84928d9f2f5caca86e3179e49745e885310976505c5ea4219814a518410c457f8a3a15fa366c3130de659ea248d58112fe5d6211fc84b0ef220d4270855f0aba08fc24845198a321ed2365d19d25762fba363c6c70e5e2edc2e68bb88d8f2ec45d68bae82ab05548bf46c18256515a35cc6d729f11ab61d186112efd1aa619b877f06751a965be8bbd15791a7e102934702c65a722c2c75f0886161234dc14727011a66318862b186d1a56319863116691a2e18a82fb26e2541c0a98157168624da1b8c371126d1a0e37693fa85a316ec16882de8cff189c31a8b748b0b14f42c2467dacda2222317c315015319940544005800a19f230fc00517f5068600281a08c2f00145ef4615800a1a2a307c00518951836002867e8c0b00145c84265800a09922fac005134d097e002825e8bdb00144de44a7800a129a20ac0050829171e00289328b8b0014b7845b9800a481a2d6c0052491165600292fa8b230014861457b800a4f922bac005176515ce00295f48a53001491c44e7800a4a0a205c005081512c6002868289470014a5043db800a0f6a21dc00528c90276002809c8857001430f43fd800a1b4a1f9c6330c622d021f5c0dd09450e5e19e836686af0ee4b2042eb83f207d453340898c76081404442db95ba14cc57542c395360c4c54242818dae5b544598865116a21f43129785125e0efcb129645009a072c215828085830eac312870b2daa13949d688b4850b1b5cb6a88b310ca1c2c32385c3058224ba141c6e904dd0a0609b8c4484df191cb5f423d962a0b5c554423995720c3c55242378dce1c1210dc53309cd080e1fe8418837307bc34a41958a8e080a05ac29f0169063e1cf85ac831303c436a417981961e2a0acc63b0d9504663738b20821713fc902924f0d4a0eac355965d09bd042635682c28177189c16d405d80ba59d205ac31319f902c6a838972814b063c59540898e32262a02ec5f51385008630785b880371b140ca400793921dd2002c285000a001c03786170c0a165400d816506620cbc11d8b8e80370014003843b0ae601c4658805700aa1834302852500ba4abc34d954d1445001e29380050a3a32c402b8beb00a60464036806b00de01c430b86cf0c0a165421d84d10a4a144400d805d198215d4333800702c6008411d919103460c8c653826e800f1474002807100da10ec26880070a4a01742a183570c2e183400d85752616144427c86cf245a23a447e890111b2247c4788311146901769478004803711fc658805717d6014c08c80511a7233cc71983631a3500262928cc0800f32c402b805500a61b0436685912ef625240ac89e713b227744ef85bf2ad25f4a002c009000a001c00d83310111006e25880098a4e185c3028007047600240dc85c50036313a004c6170c0a001c11d80050b2a5d24004832f1a02006e00d81928013185c302800704761654ba485910bbe326cbcd400782ca00160028ca300ba0014003832d00120226aa6823c8013183430a817916f65e92003c0050b2a5054aa58595282a0cb46774005800a00fc30b86050012029411d8cb9037202242e28c4f043629c4a09838907d60a042cb8667197633ec141812d0fc2001ca9540a58012029428e86c10d9a1b1c35c80bb0b8e06240dc810923d6084c8ca808502c602c44af810b087603cc6848beb1b5608dc3338cb7016908de5f5843b000a0d3c3b69519001e334465b87e28313552c05dd53100360024052851d0c1a185c302823703121a7407583e5017600a43b3843b073e050c62c81931a0a181c69341898c2e181411b80a500ba183430a81892a8e0f941c994610841062605286170c0a08dc02e86c10a3a183419187590eda14a46654009814a017400482390b2a185c302823b2e920624aa542398b2208e40f485e5074610ea11cc6170c0a08dc02e80a50012149466541898b22569c1cb953e814b017428e860d0d9a181435c80a503121a6c67781b9163215ea0c4c5910472177a052c60d0c0a1a7c6108e5b1c86154c6c0405d814a328c02e40a580ba0294175843a814b01740c4805d1946017428e80a5063e0cb470e8e430d8218343a983570c0a1a6400d859519de5054bde83f3278a1aa45da40a5800a0d3c525860d0b225f04aaf85df2f4a54841cb8bfd2c1e2644bde80a489635f0421d42eb81e20e7c4be42818b2229c43978a1716d509be30b86050476001401f834f0b8a331c627821b14e24a94027956684735efc17540898c2e181411b8005069e331202ec52708761474360860d0d9a185c36786c70c0a16442ca86b900ba05840b2823b011212c44b68409034e1a74a43954a8113185c30281650476) (ReplayFast.packedGroup 6 0x3dc40380612569201e6668f508fff3d4407b80d32ae105a63db87ad108205a23fbd5a11fd11f8e4b788988fc322647a844699dca1004a10846921c11ed62358f508ef7013c01f837d29d51b563568fb901ea3d42356c6ad1ea205cc43686d48d5b0cd48688139023600bc7a89513056e41b22b6c77b1f7215b487191ed1fd204f426393fe8adb3d4425b851d21ca1dec7dc85470daa04ec2b690150b02161c35d86ad2ae255f407b87b48adb1b5428e84b70ef63ee402985470ada2874874838f0fc211fcabd934d1fd11f863bd94f11f7115b63bd8fb90daa04ec2a3856d21c20e2c3f08fe92be255ea36ac6d5217d1f863bd8fb90a72386a3ecc7c105ba20ea3dac47f18b91e6e0b983388ef7061c3bd479582c63fa23c5d453289d1dee80a85471ea21d6e093899928b11d662028ee48ea711fc66946a9826a3a5406981770f824a7c46890dd0f7a4a6c20987f68953438c87384a91f72121c3608f5089533d4425486a91dc912a687190e521ce155c09a80cd09521e54ab8474d9a2e3ee23a5d4dd0f7e1ca63d181048d5305cc080934b0d511b5615990d08d77036c06690e108123b92356c3810802437233bc12d1ea116460b190e48b0b0334a1044cfaaae0ffc2b99460895315344da444b8dce4f021c9ccb51f050d262ad910885eb154c2a8910085370a6ca839243064a02e4bb542ab8552054c9a3429b840a02e4af6428b83ea09e44a642238c96170c5f896c084072a940d88a8e82d31ef4260811180c205da022c2e51325010676c82c91d7d00161458045063e0c641938317064a09cc96d8203010601ec091800518f2044402086b52cce46f497394b50a56051418c8317024248dc0178029164a031cb1d816905be3c0c7f9814920bd05a60b48af282234b6c00b84cf151a2bcc088854102d31dec5734111a6e61e2a020c327064a010429e849280830c9c1018319000a0c7c33092db064a1c540208591028a020c33087150d765b7c088847923961d348e782f52f06284a020c3270632080c0028c7927d64b6c04183170c82284c1c980c91836010409086bb089611e2002c3250daa0d2414a830b064e0c64022828b25b60c5c13981690a825d4c2c282ab052a0a9417387ff109609cc254800504462b74575933302d614945664223854a0b9c40088b9053607e43fe87d5044629dc5368a6b0dda1b5c22888b0844718cc1114585852a064a254c2a505ce200445c829b0a122c1c584958714e50a6e5478a912b0e298a0b4c2a50e2a4dcc8de879b0d6a49740b4819305ce200445c829b0952142454793a5152112a658393a516110a6e543850915e1080e36a83250536080c1a4c4cd0b09080e14d804505165d4c10182ab89522bd2101c29b06160c9c18c86d5008a0a2c19282a5052a259c220839306924b6c18b86ad0cee0aac101877f2aae059a356c295064e0c940c9931289530a541858a6f16a62bba1a4c4410cc21c548de879b0d5a1ad41a4925d15ea2bdc53780c90dae1ca21c9c6610ea61504254429b864e4b6c08f828b008a0c64192875b0bb201043a985410eb1010619392db002e0c942ec831700822b445708ae909765d4c514913280830c9c96d8017064a17641858319063e0114145831704e601048de852b07265d4c3a584f9019205c407480b90536064c0f696868e971ed43a58af7113a2a1a3daca83113a2b723a5c4bb05ae442a1c9ca8f15ea192c0fc80bb15964c6c3a58b1280830c9c96d83250bb20c6418f804505161bec3a691c500822a3c56d8af5160e14b40d890b28083005c8d3822b07262bdc0208a86872727cc1a485252afe51e48be83930f6a154485747b595ae14b4578475b854a09cc5868a8d0dda1d6c37d878b960a3324b06475ba5b6599c973875a8ef71dec9f58b0e8ef71c6c27e8c1a8eb72b64573845115e65d4c58784fd120e2bf23acc6612cce246c25486c307264cd4a3c4753864e1dfcb1044cd899e13344b3451b8cc25884bae8c7a8517011418c830b0a36594c1458a7d15361d2e27e889c85170c9c192874b05162a723a5c51b008a0c641858aa30c4a1d2cae88b808e972a8c19383250bb1128e2518c588e5f1894ae88a7c8a37146c3ad8aa68ce717b40b3451b95460c9c192851b0bb34b6c29e85d88a370c9c28d91a717e9146e55183270632146c3118a9e8a372a7c5528aa314fa1734139864b0ce22234432851b25b62a62022c317008a2a522ecc01709250a2e28e80e3888614f42c14045862e2ae419380e3052a0a2c38d831f03260112071c28b063e0c641938317064a0c2c07144938a3a1602071c273157229fc55b862505d62ad4071850d1119038e1398a7f0c4a0bac55a86fb0cb64dcc071864b11ce238c33886730b7617642eb920f2c765bbc017861b05ae3f0c8118ec52eb50bae42f96c085170c5c55c8317064e0c641758ab514fe09cc1458abb15662adc32592db155a533498d8ab11556146ca6a81fe85170c5c3ad8aba800b0a549b9871505160284ad98b252c76103400240e381c6031c209802b26c10bae18c831714fe0c5c55c864f03620c7c1938317064a0c2c55995f910ea1dec24982eb052a2adc16b829f23e91b5618b88e9063e0c6419383250daa2384bc0830300d601bc3a9872f0e9625aa3a9c06b00de290c3a5c6e324ba4fdc14d472f83f206c432784930fb2)))) (q (q (ReplayFast.packedGroup 6 0x274c990876914c1182e5ec86770ba2182c295805700aa19742da85bb2d7a230443287692c86263233bcbd90d0e1b9c33b46878a56015c0288b0d0a6e3294500810b138d19de5ec852b00ae01540288537194a19742da85bb0d0e230443286768d0f5af448846778dae1c14b218cc912f6042c4ba463780da01ac03780710fca248a305c769149d17463b48a548b2301b4035806f00e2245c491801911c1131e90f8544867f131c19f456d82b630f2272d47308ea07f425544d78dee211a25fc6e729c23062223d707161d078e5738ae90b9a2b8a062d3f50746487c0f186ff0cba593c22c84bf027a021c2238419018a23e2223c459097e04f49fa86ff0cba593c1d1921f03c6021c22393f2899f58fc9fa44a3897614b42288c131bca254224bd3330e1e0eac0fa91f68147473c0514473847e22da234cb390e4910de028805717b25e0c66044358df20f6e27e8c2487af52bc9a78c12834314444f7415587724cec38b9609271605540d043cf910a16b41ff84c2879b14bc42488c31866137a1e4c51124d10e16293936286f3075c0ed867086871a2481f416d8a4e1b8c39a873129ca18dc1c2849709920dc40b6834307910dc637187350c6e182c301871306f20dc203fd21f27ea01fc63743c98dc64e1ca7287350c06182420d946102dd0e16371939c86e30f6c44842f788b211ca132d60b2361069e25184a1274105a61e481a715f205a45588bdb15e9069e54e965315ee069c0b48ab104ca18ac577426595ee0c0c36f82650ec22b84147932d264614ac569931725ea2b0a0d3c1691562069c54e4265806e2a1a0d3caf715e6189457a94af11662194af98aee82d3069c0ab890102a6099498482f715e605a4a8380352706056c570829b15860eac57b86df0192051c272976508a222b4569923f09c614ac1b842f784ca4c2457b86df034e056c480829b040a18ec17b85f5070a2a72165c525016d09965378a9d15ea0994b868aef15ee0c1c1654265953a2bcc1328aee84370eac10d438595f20e1454341a7834e2bdc1e4c47d26122bbc31b8a6f15e62a74132d5eb15e9069e132871b0dbe069c102829b231a2b0c064816915e62a7417d82f7150e144c57c41a784ca2bd45378a9d293a2b8457782d7053e0c1c3878589033e1e1c1e781a70fce3f8426b88ec84cb24044ce416995ee1b7c1858901062a0c5c4ce8a8715f22a741c28265053605a21c2caf7158603242894265ab1e2a72001c04b01a2000a095c12b1de105f668c810c825704ac96c8ed482570adc75b40bd809a47ca022c0bd202a1ab47dc817d21c604ac36a8f51079a439c1e4848921ba011487283851fd2057c2098e9504ca3b943c590e0870b02f480a86ad1f7205f4871812b0daa3d4408687a125360f2424490dd079a0f5c8734045817a40543568fb902fa438c1e4848921ba0f34873816102ca3fa48688e95011a0f5c3cb87bb008a0e121ebc41308d10e1605e901521a23d441598384879b3d440be90e3017a4054356874c870b472485f4265817a405435687e082fb17440be90e5017a40540a086ad1f7215b47a8816102ca3fa48688e95011a11b430390db073e43848e495e9288201120becf5102fa0e7c1c2417da1a217440be80bd202a05043568fb90daa099474a80e702be3fa47a891c906420b94092810d086e1e844ae87b907360e540a790db21ba13ec41743c9817a40543568fb92aea3d42132d0e1079a02f480a817d0a96439c3568fb911a6104c86e8f51070a20bc1cd90da82fb05f413290e0870b02f480a81410d5a3ee42b6860684cb02f480a81410ada0e7c35682651f7105f6211856d017a40540a086ad1f7205f456183c921b60e6c132c6071ea105f686884f90ada05f498d8af702de02e40b4417da1a215b427c80bd202a057c343931b178a2bdc0b4c30714dd02f60b9826507ae43940b490e3099e3fa47a886a921c2099474a80d30cee15b423690db070a0f2c0be80bd0aa620a487384e90b22151400b84348d533d441328e9501a619dc3548ee50812101487390dd0d763ee407a848d1bcd1aee2678fe902d255e487146a984ca3a5433b8dde84cb133c7f4816921c61aa40b18f5121ca09948d195911f721aec20490e70a9a1d6a35dc16921c6133c7f4816304ca468cac88fb921ca3d448708d4907cf036cadf4265899e3fa40b190e51ea205a4871826521c2352406d957101ea55e47dc4265899e3fa46e986a902c6439406f87650ada1e6cac9826507ce0322354c6a91ea2439477280cd0cee1aec9d590e68d77133c7f48f5102d2438cace8fb91dca03343a546a98f2a133e0a3816921c605cc2b68dd30f6a036c06980cd21c23a54772839f02d60f9426795188b2305a4871847f09361ffa0b4cf510b223fa407b81690d7655c42ad90e10b223fa47a881690d761d622c8c6a90b224a247a881690d76155cadf934d1f711aa694486a90fee4382354c1690ab64d343548fb88fef05a47a887f7269a1ffeaba8fb88fef11fc97587e19f72100424490dc8eb305a4ad087a1253610246b744a9a93e50820b4c16908fe439c2438fb90aa205cc2548e950ffe3fa4975833a8953439c2a8867702d2121486e875902ee1efc3d18f51096e1fdc0b184a88eb3036c066875921c105a687385510cee05a43f08fb91ea2201c7f490d1269a0acc85f48079ea2) (ReplayFast.packedGroup 6 0x487c03780250bce149405887cd02d102c602b805509ba2422048c001087e011a03ac00306160c4413388d8808f14e40008cc100ea011c48f40758ece0092039c6e324ba4de422640478a56000c02a88f10a7e487c47e8ba912110096000931b0dc64974660402382da1d3a00fd1b70e710026510815b134a2654280899a800719dc001805700a25e043ae87630ec210dc48d854302d2242448888f7123e245c3e68c228007000c33b91a72f02000421184431252247c484891711c2236448886250445000e33b97810006000421f805700a2246c96d800909f2108c036806f00e25a6c26885e511ee007c5088cbf05e1007e038978100de179447b806d09a2015c02a801f13f2280425d90ae803f23dc296801f00da01ac0378071004600942ae885924321ddc023933302322812023c9cf26f626da012ca1913e226c45038a0e804727ac4ec89d7169a2afa00fc025143227ac25d8a548007000c004d781000201ac037807100124b6c011844d2d92290c52789eb002e007c518402380125ac448f4009801205a200fc5e30b7a0bc2004d2db11ee000400f847f00da3694004401f88fe00040368da509fa015c02980231f9e3f4cbba84bb003d008e27e871b0046123424491752f02015c02a806f00e2150451089f924b6178c857402380ae456c2a484bb22be007e2a08a008013015c02982a280070024000c1a31222007c02880530256008c0008003008e3e947e88d4b00ea4a6c3de81a902e9011e01180010006007c028812b008e015c02a805100a623644d1831f04562382023cd4b1a6e27a2001c05700aa014419289a311b10006011801f00e62f642958051025601b4035805700aa01bc03880b1000242ac856892301a20dfc6db864b06161c34b9088c3117e1f6c4398003008a091c336866b1136220c1a08091017e0d92001c30b04e60c94128900b03f60b82000c0b1003e0144095805700aa014c1258045064a0c7c000904920a608ac811837f039a04a40014001803e01440958057008e352c0938175148a1ef4000900f035a0b2492c90ff06fe441a058c01f00a204ac02b8055008e014c7e88fb51f9e2fe4068837f008a0c9418f8fa51f862ddc0e684ed1489008e01180730ced008e0e4805100ae224400f807300d60bcc47f88e100aa008c18990a90362242405882ad122d0bce0e488d885c3049c52240738346007c02b8051083224441708543002e05a402b80530cc201cc47b88f1084e45647e8848922cd0bc602b805500a645848578489172d0b8629e8bd88393015c0288d768347007c0d182e103921a241e082f122ee48ec2958541004a23da178c06d00d6015c028806f00e20ecc27b892311b20c4c47041c98346007c8a2805722820dfc028812b01a2015485480531f9a4b6484381c90f3a3db2170c01f2d36247a0d1c05700a2068c29584188347068c00f805700a2195c50680050ced068e00f969b123e0c2c92d805100ae0ecc1dc969b0cae283444881a328061b5c45f877705e20b8451093cb052a24c2170c05100ae224418594031182219428e82e085e322fc3bb88c110ca1b5c9d29205264a27c427c82e1830e1b4a0d1ca01138e4814930873d0dca27da08cd37b13e901ce02b805100e5009648b88f1264223f200fc9170a0e007c5ec80250e361db43a386d70a56015c02885410a86106c1d78a2102325b5445b8779034626c44f8932113b1068ebc081a31376308c55f41a3884e0efcb8489de823326fc4fe932113c50096283801f17b2009492d82670ec204640d1806b00ae10cc1f7806d00de0584170833282331d841f784f904ce1b5c295806d00d6015c02a805100de01c414a86932dda105c178814709d2046499283b3115a0e9c91f84e313ea28244fc894f12f50bc603580570865099e02a805104cd068e3b082ac82331b5c4e9844b13590096283801f17b20c8c19383290ec20094028805700aa268c18e402580ae009402884c303461b94b9f81188347068c1f784f906161b5c295867727a63224310863105e60bc430f8481096e149438382d712e90bce035805711fe48b20d1c3ef09f20c2c36b852b00ae0154012805100de051c27482f3098e195c448925b0d3e046434e81a30b7614dc50f83f30b5e1ae229bd18f108a1a549e94507919a247a240c05700a61b1461a443391fe48a2156c63711c1007e00f82ad0ed21dac52742ad803e17445ec85390a6e01bc305859f0d0e01c433385e7003e14ac93088c310fa21cc32685690a8e5b94b2585c3055a589433a85ef0c4e188c4ee837f090203442198829109e141c9af88fc855b015c02a805104e6268c156848104961da44b5448180a2014c75e84891df90ab63b489ea803f2f6430586870a5649844608865118621f443986ef0b3e15bc2b4854700ae0154023805100a601bc03886a90cce18942f385370a72168c36b96e52c8a170cb128c8f0e0609cc4a989a3055a0e044ab88cb144e007a156c6d710ca1bbc2e196450c9a1c3443f82ad0901168e93088c3258a280408589c7286a251c2d18a2c8d532f6430586870a564984354852b0a6e14e44f189d724b648144d446a997b2182c343864d0d52148c29b876b13f91aa64888689a4b623c2343c7630cef01b4035806f00e2248a305c76b17b214ac02b805112125e043058a5d0a6e14e46528a0913da)) (q (ReplayFast.packedGroup 6 0x171a005c09b234e149c005826481370b2c31e8c5129ca565491e81910c92026c57a976d0e72230c439887d15fe0b7c3118af518a2531c49e8bd7189209cc6719213172a06ac317409b8c7a56540c8864905963144a72970d0136087c39c88c3118221f443282ad039e2fcc5c49642839f18f4aca8c510c921ce44628779117e48644608865118621f441294e52e1a073ca63964317a1073ea7281cf1906189c1d584fb0ac24e4c2718173014e051c3d842ad986e31ac63885c3298d087e1708ae281370644aca863d013614ac170818b043d026e0c8863d01361b8c467834f0709087e31e82c305590646165863d2e1a0644aca81f1160a2c3436c85bf0c9a33244014191ae1a2bf204dc2cb0c7a3144b8685df29ca1b8caca8713096e069c04d86c509324dc44ea8191161a2c145518c0903e21d0446188c1117e231443987f110ca48643bc82f305ea2ebc6208a25190e4bbc0d896ff09f6172c2e486b1003e157c1698429043d0bd62df86d92d3e1c247ec42f398e657e45d141f185c22e4c6364191ae1a18f4165809b0d8a4dc44ea84b718a256540c882e126120b0c90088c30fb62e94aed8ae28323026c24c86c5093a13240c8970d059656542ef94e5234e11f419383230c061824a5283bb077a0acc686419193b6464204dc7130dc6132c26484b708b2026c984819105965c342ef94e52b2a469c293837102e20cc40c192af065e01540f881ab0bbe18f40b4845f05e6109c16f8a97195a2b2a179cb0d160a169457e409b88b253940fe809a85e3083c0ab922885c314bc0b442cb859653948d393090a4e0cc44c142cb8e261b8c16584590dfe0ff415482a729ca5c3423e85270c060bc417080830992046c17b42f185965c34042808100fd0b8637f85e9277a16c40de8375062a337417d42cba34e1b8cb869595247a149c8c1860300163b6ca4e91b105f61b14194807910c64fcc603400ba47a565463186e3270e18f4b8681470016291c0b482cb153e2a8c5528c93282d0b2e170924f059622fc1d584fb2e210b865868afd15b22b9c2c486d918190b2e5748a6d2bd62b8a156cc1911864b1437385890c461b642e694b3298251142cd827303324854aca94e50a16109c1e18ba123122d42140c4ff05010a8e27e871c85271bfc2a18377018a133c231428b8cba31d20eac1d500210a0e35584de84df151425283b280a3014480e901b0a9e407a133c4f9010d08463b094fc83f71b6c3739766818b0ddc06241c9827a02fa093c76b024e4cfa0aac4fd09c1000600081548367000426641a9800226720d1c0010595062e000868a811300040444185800228520c0c001030905ee0008960816f000405b4079800201e20b6c0010c09056600083b0825700042fa41278002060208cc00107690426000928081fb00040ac40bf80022502058c001286d02b600080ac81230004396408780020bf203ac00112f101ce000921680e30004149406f800225a2036c00112cd01ae000896480af00042334035800200d202ac001010d014e02985c11919014e6238f9a80a30bd41a49102808f1b7c22884fd263e011c56487610caa2a5c14f86f902f61c949e5830314d25614555404789fa09ec45686df263e22dc385923f111e17ec2288acb097623b4375823e804b0094ba98aa6804b009454c95e506160c5c18c8056804b011c02881690ec6011c02881690a7a13e423f8017004a15f454d843d09fe2a5a023caa50e16236c46f866100aa011c0298aa129020c2c18b80578e5e2a5202acaa50dae189439088b70ef222b491f88b310ca20cc375852b0a7a15040b48a9b24ce12ec1ed888f09c2170c2eb855f0e0e03f41d687d30211014e552870b11b6237c3308047130a2a82028c4fd00a2150454d40518a0213f454b93311535011e36b86250e4222cc43288b510fa21cc2c586470b8624bcbc286e92c4a591402383790cde04dc1d3946b0c021f24121818b0365011e32385c304de53cc33740258c4a150496d96210a364dcc54c9237154a13e455086d72f0a1c84bba88b510e60a0a004c6290515000e32482108003011c0288009000210f422180250006244408588f080a3247caca8008804b009400180470a6623da023c8fd2342002601288f702d2245c00185310de2009403680011b4a1cdc035805700aa01bc03884bb008e4cec28884070e9e056c0288009089a53943b685e90b6a42bc484400980061cdc012933b0a221d3c00096cb087e002400187370b21014600180010846157400f88570c92461439e891100ea23a2023c4bb000614c437880010846011c2ae801f10b2215c2fb86510c9248648c2888f0e7a256c4fe830b04cd011e00084f9008e5394b588cc0808f011c25d80030a6201b4035806f00e2288492d89fd282e27d2023c003004a000427e84fb0016288421f84bb000614c452794171461002ea72800a804b01440128047123d01460129595123d0096012833f004a4cec0b4871b00ae014c01284ad096e000c000842300d601540288071012201cc22683af243e108432289090dde1f3400f40738006024438d805700a6009425684b70002108c02a921f24b628842ae91a500e5024629788fc80e7000c000842324c227e45a689ba808f0004035807100e5009602394e5004a14e404880030e6e1db2012c0710a72024402396a500aa) (q (ReplayFast.packedGroup 6 0x6dc3d787b71bee1dc442081910aaa380c0b28cc301160132087c0071a4a03d41c584870a9e2d72078cdf901b6156c68180072b7e3492040c0071a4a12242098df6807b00f4191803d0b1a16241aa80811bf203c46b0814101de340c1c4837d1c1237dc0c295c302223752078c0071a4a340c07a803d0b1a162407885472ae201841aa40f19a0602046fc839f000e34940788dd50286181a078cd03007a001c692858d0b120d5431f819d2aea0e246fb82c908fe38248288da2810300f42c685891ae101be2c6858b06c901362098ce4807b204c3d580071a4a041468140079a0600f4a518d3f01ee001c6f982650b16503423f804d102e28ec6fb849f1bfe51d417e404d807a001c6f9880d05fa0ab46ff403d9ac2001c6f982650b1600f40268dff2af24e843c0849f08fe38146fb837d072e05a440a816b0f7a15c41798df8809b00f468180071be609941c382f5101a204c41c87ab0982568423f80f0807b340c0038df30b1600f46ff83870aa20bd4702880b102620543d595a12b1234fc07992370c3611fc1cb8df6807b340c0038df304ca162462c93a1093e03cc0be8df6800f001c6fc804d007a35842ad85531bfe1e04702403d82724e3c01e80811c1100f6a06847f02720134681803b007a36f40038df901ba16342c5858903b20e3433682df0bb637fc43b854f102a38141b38cdb1bed01360038df9007a36f42c58589009a04e49c7806f105a020470481d9071a19b42ed4081805e0204681406f809a4e3c01781391a0601bc7048081ae963754a92811080df20f4026940d08fe340c01d803d1b7a001c6fc80dd04ca07641c682df098237fa026c03d1b7a09946b0804d0f8609aa026c0071bf2163440c804d274211fc24f95e31bed01360038df91bfe0e2c416881b009a340c01e8dbd01ba01bc23f94f11baa10e417b82b50cce3824a618d8a80df37fc681957b1a7d0136681803b007a36f40038df901ba0994a51934d2af248dc6b08dd51bfe11fc2ad81d70716064441f883d10a6208c92b82b505ee37dc0268d8b1c12368c02fc18d2971001e65780071bfe11c40d3404988da380a003c399007a36f413281891ac2036402f80731a06020409d8dd503ae01241f180071bee100470285512b360e3c4548e08800f075c06c804f0702001c92b847f0f4e2ffc0904049807a36f41cc818900be01cc040813b1baa075c6b080d904ca0124672806f1bee013c003848508123812037c06f0093330c01e8dbd0732062402f8073010204ec6ea81d71ac203641328049023a048423f80071bee1004702855102d214740b840078b1a162c1c080068103015496180eb02cd01ce01d8d0280bf071c040807d031235841cc803d1b7a163c2c692c30236047c69f802901e611fc681805f00763754084895d1c12368c1c7804d00e6043c672808f013d06261cc803d1b7a09942c7858d02722604a5180ef038e34fca06938f08fe00a40798d030076017c6ea810912ba38246d1838f009a01cc67280cf011e4662039c58f080a1f446fb405f9a06017c70481e90221017e6818d3f05ee21e43d1945a807b017c1cc80731baa00f46b082cb130100f602f80731baa340c01e8dff03920794088403d80be01cc6ea803d1a060ad46c58e0d0d2e062442982f7298638220c4cd030f52516c078d2371a7d01be2028ce4807b017c0398dd5073200f46ff806f0a8e155c7018e0d07be062201ec0f1027a072403a8d9f038e07947048da3007a362a039c1eb067d01be23f806f03220e3c0398e088323099426040739a06017c65783811bee01cc088c2b51b1501ce1a2840329920f64306406f896e11fc132883f106e4a7c42988150f820bdc704811102e6017c2c6858b03220d9c0698df719860d146a1405f80de017c039847f1ac237e46ff855b0716036c0c8cdff1ac20994955407380de35846fc805f1bfe156c06d82650b1e1634681803b0322339402481ed01e6040469f808f00e507b60c88ce50092340c01d806f1ac237e402f8dff0ab60e2c06d82d31baa09949548265195e51343c18e0903a607346c5825f1b450646681806f1ac237e402f8dff0716036c1698dd5024200ec0178d131b4601340e687ce823b029c33d4073813e5aa202fc06f1ac20b4c6ea8df904ca163c2c6813d0736017c70481ed0e8a01cc67280e90092330c01c808b0692047407981911a050d262c6847f093e37dc6ba879f2bc5017e09e80db04ca163c2c681db071a017c6c581e500aa32cc0748ce51986012401c949101160b7c04f80f3023901be1698dd5069237fc1cd806f059707946c5805f856a340a01ec03d0b16162416582df00be20721a4c0ed02720b4c6ea8df904ca163c2c5838b0692367c02a8da3038e07b40f2804d1c12362c17b803d10ee215442980690f92175406881b519863394120955486930e2c09c858d0b160e741c88e091bee0bdc43b88152be20d9a19fc39901e201da191cdff05fb16342c489fe85ef162c2c4870103b60e3c2ee42f58b1a16241aa42f381b6278216fc49f1bee013c13282cb07061e4a169c32d1c190b2e2c6858b08fe127c6fb838306cd0ab62c6858906aa35c431f837b1bf237dc2bc849f28d909961328d61025a340a132c265065e3832132cdd5025e340a10fd6790ac1073e224972683231dccaac40038a5e109c001409b875e) (ReplayFast.packedGroup 6 0x152c2379138802b058489c40118f02004400a80cb1d3d0126068812c802b0054879804900223fbc7b580f700b2434428282b5210501667b5805900c226e406e809e807310248964011a26600e474f80491fde3dac07b801521e604dc0089123009e0e043c281d703a643442829082802301247f780f70022039c00a90f3026e04e420981432a1e1e140e381db12b244fa01cc01521e644cc09b8011027200e4891814300ca03cc7b580f101221e1201cc01521e644cc09b83810072013c06092570f4e01247f794511ed503060488015802204e470880c121460c8400a911e8183129c35a81e12696336cba5802f2bf9005600a8ef100923fbc04780110212543c09c824f01d603043cc87812e9644cc7b5913f02620e3c6014109819e037a075c0110396037e19590d08093528c00840158022503400894a31fde038470884a70d7a04e424d84a52266448c1958321009e011488f82f9002a05947b5893b1d3e04c404684092bca44b40248109227e1a84009866d048213aa00ac011093644cc2529123070211fca518fef002a55ec7b5404987f2448200ac4091909004600a94f101d63fbc879902f0092151c3c093132266155c89c80df026a02c47b58167007610241f2950f127e43441f6913f03b60042075c015246d012600a902f016203ac891804925d63fbc2098ef10242107a024c0eb2246104c0759123023e44cc0a1902f0162543c024411fa05e43cc09980eb224602c4ace8fef02ee1ef494d841328423bc2087c4131de103ae075959d1fde3dac07b902f016255c2075d133070240bc027801501623dac02492eb199a3fba024cf6b009244ca048d0f303a603aa024d02f007604d4a7590f3205e04d43ec817e802b40bc058847f093612948999123026a013c1c08f6b007600540488e9f009252242d440eb821e420a024d1330702013c81781350a8e4c4c2ab9139023e10240758ef107820f7c9d391210f1e203c024411fa626102408f40eba1e63dac01d913307da44fcb4381db2801024600a90f31ed600ec24d9133094a448c1c0804f205e04d405880910a8e4c4c2ab840922723bc41f281631fde24fc86883ed227e5134ad84091a2660e043a9902e802b3dac24d9133094a448c1c0902f026a11fc04884c1256a20dc00a96008123053c09d8f6b093644cc25291230702013c81780b12626155c075913901220f940b1913f1fde03dc0be804503b24b220bec13b01d6024489f8f6b051a0754841414fa69a059a0a1c38b025b1004896411f9de240bc879808b014e011409980d902ea296c3df824104964a5485180ab03ba0ae206fc3810aa2448c200913c8127024c06f80c7023a0114a3080df023e18ec2029123081244f40968ced2a3a14740189139028640bc92a858101b2572c7b58c151f8d050e2a3815f0af23dac7f7913307021214abd412d823e518431d80df224204b4817816508ea15e430c412d823e0474022809323ba420c0e894610c76102489e8405224604b40b48a3d0aa244ca096c04501b2151c3bd8121825a3daa08fd46104023844205411da8c2384408e41119c22036c06c80cd225a4344778811128c204761148231081504460668ef101b644b41f291390a9a102489e410fa1e607340ed90a3112e44fa078c04f2a1e104c89140cb81ae032c04f40b181b6033404fd12d08123bc2040c22f2e9101ce1c0838722460d14890406f831a50ea026c76f28a1012619e837d06a500f61f1839901d655ba013c45909c9001e0138dff009a001c6928d0301ea030c3d780071a4a1ca468140278092009c672806f1bee001c6928d030b1a162c2048e05091a0dac40f87b71131009e0138cc3000e349468180f500e6012c01e406f804e330c0038d251a0603d4039804900961014672803d8196022c0884027800e349468180f5007a37cc024826507c6043401387a11c12205403781fd1bed01be1c1806e804f012401e8df301d6340c65780271b160ad46ea81430121013602480071a4a121c2448e05080237da024c0731bf2027c6b080db000e34940248e050aa656fc68140498102027c0268dff009215940b84049813e35840268dff1bf200f46f981690ab20122040cdf9013e358404081631c061564681800707ce3492040cdf9000e349469f80f90162339404780808163027c6b080071a4a34fc6fc80db04ca17cc2fe80b10f7603c42ac879125321ef4404810f1bee104c70284d50a6a231c0a7410f9bf2027c6b082650f221ef440a858d0b160dfc1b240f1807a37cc02680491bfd02c63df809f1ac2001c6928df901b627a204fc0071a4a012c132858f0b1a03c469f80f90162330c01c808d013e1e84a288d028163340c01e8df3009a37fc0b28e03000e34940788d3f01f237e4132810d0f562014087847f016238142a5848d0a0637dc1e081fc816300f46f9839b016215ac431410f800e55d469240f181e201346ff803d1be611b470180071a4a340c07a8141073637e402582650b1e162c06b878b021a33943d080e10d1e1f2402a8241038e06d43c28da3071a1a3470440f182be330a026c0f11ac237e40268d02810303440038d2500960442026c0071a4a012c01d80f5021e3814026808119ca0344088808b011e330c0af8d3e8223163c2c69338809b043c70280071a4a03d401d838b0096163c2c6858b1132))))) (q (q (q (ReplayFast.packedGroup 6 0xbe48508fed1dd60b941278a7e80ab0cc4192832b005600bc027888b1f85013e68891c32a0e49dc025c98f0d4900be1988011050e00ac025832b06620adc83b806f2a8a428401782cd271e3f0a026cfad043a39ea015c04b056600aa025c04d00960cac19882c51eb9013602683311e8d0136037833100220cac7ae82b11e7d012e19283311ed9012662d80491e8a0b247854049858e0b1478340139146004a01dc0ad00ea15f201cc6bd146500ae1988010804f15ac2bc96fc802b1afc36484ae8027429c4518fcb059243da008c015226600447e3804f17ce1224891810f002a44cc0088fc7009e12248918be7009200447e38f6b01ea04940868015226600447e3804f0912448c02c8013225a153c89e838b1ed6049401d804b1c221e9c92b802721e60ad40e681d703b6420c85190d1227e06340df84110102103412b842a804f00447e3804b1ed600ec09280152266004c896838b0f4e495c0278489224611fc02c9313065601140ec81cb007244fa009c013002200548998fc70056448c2448ef11ed6009c1b1402b802a00447e38f6b08022f9caba402780b200548998f6b00223f1c25c95748027016400a9133002644f42a7912d004e0e040344027802a44cc02c8013227a153c89680e50aa240bc0088be71f8e3dac07a81250076012c2029123005624ac89080270eea1eb4061402b80223f1c7b580f5024a114a013c39900a9004e00a9133004e016400a8413224610248969313190a05840708015226600447e384891ed6049401d804b1fde059474f804d00c202141ce8013227e031c015805f0eea20540de807306d1017e02f809080c33dac0088fc70f3a01560e38091027e0152009c24100223f1c7b580f5024a00ec025839d227e004c868832b04c209740488117223d01360088fc71ed6049489083cb009901660278015226600447e38f6b01ea012c5f3848922460164acc812c80b300447e38f6b01ea049408687ab1082005489984892246019c2628065205e01640ce405f83b2037a02cc2d921e60cac02281cb03b20744851913f00be420a00ac01500c240bc02c854700cb00447e395bf1ed501860c3801580223f1c7b580f5024a0434030912d002a44f40088fc702d2154c81781411ed61e843d6889908fe1234891839509a10056030912d00223f1c7b580f5024a024c04680650d1e057c7788e9f0f160052046c061225a3dac7f7808d205e036c235408d8126018489684b700223f1c7b580f5024a04343d0929b1fde14ac0b4808d02de555cadd8ef0812701940a0824100c244b40088fc71ed603d4092804b021a1e843d3929b1022024c0af8e9f02c2035ca1191391de20384209912306fe174c3c29121038e0e6c02a409380223f1c7b580f5024a04343d388110f424a6c0328141048214ac030912d096e3fbc0498ef102d2023489c841322460dfc2e991210736181a046c0111f8e3dac07a8125021a1e843dc957502e613e40b2855f1d3e2164026808d24320f14447814c81270344ab6406580c244b40088fc71ed640bc06d874a80c300447e38f6b024a01847f7809f00ca05cc0b383e501260524778406580ca40ba04fc06102d601961cf8f6b00223f1c0a0860680c3018423f804e80c30e7c030946d00223f1c7b580f5024a40bc05895ce80c301840b18e9f227a00447e38f6b01ea04940b080652246043420287a11a563bc2032d02f00223f1c7b580f5091a54bc3d687bd2f15018689e80111f8e0184891848d009d0186030839f28d9018689c8f6b00223f1c817854d2b7e0334030404f9ed60044aba8fc6807341448514027871600e2008c027205e00447b58065199a3fbc027923680cb0194013902f01b6034c066912d1d3e3bc404983e307ca11d2032c011009e009c81795911ed602bc7f74011804e40bc008913d0aa244cc2a9912d073e013c2a384da80b3036c02c912c809f0044032913d004e40bc02791330aa205a2027c027205e004489e804f225a154c065404f827a0194013902f0022030402780d901a6033404f90d11d3e3bc40628075023a44fc21f8b888183009c090902e809f030424f9123009e1254250847f004e40bc008913d1c22032c2a6913908da11bc7b5912116360ff44958817102a1dd40e3948528aa420a065c06502d1030624f9123094238441be91210876040c62c409f81a6044474f40738b42428a032c0270022495202cc0d901a603348688e9f1de210f408e402780b2009c008940d00ca528c7f74065a2663dac23f912d071644f42a7957a80c310147784027802203bca0680611fde061c23f8059226604e489e8f6b031e04c407b8055038e009c08680650f4e05942928c3d1d3e4abc96d976d00da12f402283f701aa3bc4ab98069880a448a032d2b50a4a0e1c039951d2241009e7b58fef226644f489c8549004d01860c380592266004489e8161227215240b44027a8b61eac01388050782140a02cc1871c22575c23f849f0942448c9c780f3020610ec7b5912100b243cc097810d0f42205449540599c22575c250938f020610ec8908059073e260424f912303de079c0f0913f2106428c2db843080b30044aeb849f224644b41bf94a3009e128423f8e1118b2069c0818f6b00760164192804501ba10ec890892b103e0c848798091025e01a202cd13d225a447c3aa82f90336) (ReplayFast.packedGroup 6 0x46840b44119800e1b5c3128721115a4614b5e852b01ba4cec557975515350376456918518320c2cb5e852b1166219436b811905862a6cb11937127a2055c0a986c515ca590c32f85bb0037006c2d84007800e2c4c31286df023e2c540908721115a46140928ab901ba2ba4932972a81bb001c58986df0242047c58a80dd15ea14bc50587dc824b001c58986df0c4a048439088ad230a047c58a97551549048608f80071626037457a8667024a2ae418180c2823f001c58980dd15ea047c27e8120823f04b423f8667000e2c4c36f86250e4222b48dd88b510e61f6c08f8ab90e162734af28a8f05262fa418581f9160e2a94440820309ae4bbc3ef825104aa0e0c1a0827d095104b606e8af5000e2c4c36f8adb0c4a1c84456923f0e2a594c5749333159604b42bd8a77023e2ae40038b13122a088457f412d95b6037457a800716261b7c3128721115a48fc096965315d24ccc5658147151e149406b8aff2bb229da096cadb01ba2bd40038b130dbe189439088ad247e1384090d65315d1047e0038b130dbe189406e8af5062e049439088ad024248fc36286fd05f2047c56d412589f213f40438ae882430c5c09095e515b50486456923f062e001c58986df01ba2bd408f82f9154a0a7437c968107b62ba208fc14702b6055457440dd81ba047c3b48b12823f468436f8103162a2ba408f9751115a4614b5d8adb154a282cb8f94fb249e048455c411f823a1b7c0818625162a19241818ab90536047c5658aa5021613fc8cf81218a56062cbb740dd800e03740818b1516262ae451c8aa481bb2c4c0818b1509e62ba400886df060e29dc14d8187278e2b2c55280dd151d047e36f84f315d22b6c52385230a662b2c8f7829b023b0c1c53b4117800e2c4a088c307002103fe0c3899e81af02e40b7409181ae05ba03fc5f10fde1a0a033c35b0069013e33191fe805f0e8c1d0857e804713bc82780d11d95002e02780230e6e001c371800b00324c24640925d156657ac395400b91be013c54a8007004605a437187372612320492e8a9f1546192418082a10db6067c43385cd0016243435382dd0fd603fc217842d12a9008e01797530c7a001c98485272b2a04440118c8b022e2d8a011d7531606008c01780072ea64c2429386e3023a019c2e686d9084e199c8d18b5b075613ec434834f26c612dc26584c900fe2dc450194d50121019eba99309023a00bc00385cd0b1218f408885270dc62d3c37584bb00ce23cc2279714823b00bc003863d2ea64c240888527022f07dc1808bef001621ac0a387d702de029c1124111966630a45f792c5114e57cc5e6402fae1a1b8cba980230c7a001c61593090a4211f429386db05422dd433f8c91193a5e5430181f7060200bc0888c7c805f2dd4180979509f641fc9b6802f18090446371845b173e11ec0a3834f05da5ab42ce402f96ea0c04bca8c9d16a60b5c185830d20de02945e04023a9ca5d4c567400b85422fbc0fb83012d5d001e8d3875d0016001ca728c52800f469c3ae800b000e32849848b790c7a30bc3b38b0d0ed2008c3ea92c50b1207dc180919316ce4c1c1128669078e2d7a011cc2f26122de40fb87fd004600bc0a3938880174c2453b804f0472002c8d38767161a291c90188bf0ff2531455c400bad06001e08b811d000e04441878bec800f04748d3876915ea1d9c58681170eba50ac005930908fa539431081210c92109c1d584fb079a209443e83d503fe047c00382152d22309a003c301000e2d7a090cc0f061e2f5a08fcb31061e2ca208ed1a70eba2c5208bd1a70eba2c540058117023a539461c411da612469c3b38b0d0ed22bd42979721023a539462189c1138a22ec607411da9ca2cf208bd1a70ece2c34324876915ea189c21381170a5e1ccc07183ab126a13ec4a5884b104e00fc1c4935f079a0f5426f855d281e21f405386af01a604d40ff89b304e607640f98215280246cc4a24117a34e1d9c58681112612045cbaa8bec822f5aac5ab411180163072087cb6315ea2c9c00c8b2e821b29fc57d8baa821313f4239872082071d8c0c385d881eb19e4342842a81e318d48c440e58e320ffc07285ad013903be53d8a650626298a076cf6d056e421a075c30b00dd039e55185cd153d038e1d584fb084e0f441e640238a1e008cadc40e1aa0e069206fc1bd0fea217206ec4ff0a25036690188bf0eee037446b8b1301b22ba206ecb0115c6036636f84ff2da9035ea5181708197132c264806c8027014c50d85590025031e16d8b16818b2afc2998ac081871db400840c18cae5c5a05ec8b310ca22dc29686eb0976304c11f40b1861e0a943798490815f1bc4228936b115a1c9c2f585ef26bd02b6634858702d1027632b809c813f2e1c5e3409382621302048c6d923710236019828a810b1d7c071407d80fa06e2040c655042101ce06294ec80df0cd4014833680d3214415740678e220f72032c31b163d01862e2871e808301047754059871202f2027c517001500a619891a706620044014818706560c9402c8aa7060e29948c6926305360584064804e80bf1a9454a831114f90166198801100522a9c1818a9480ab2af41818b16809f3e1c159910e805f30bc1808b7880572da45b6402980520cac1928331005643e2014c0ed06560c94198802b005e013c008805529464e3c0148103018e)) (q (ReplayFast.packedGroup 6 0x208496080bb0aba15840698279195204d43c64031939a00c40a7802702aa061418c976102d2045c15f965302e500c64948031139a0612018c03102e600cc3618c4c806700c428a8172806311fc0b4802702aa1c3c228814102fa1be448188a103c5009e019818502fa1be40f78165054a594c0b98451004e00c4295870f02d21c543b08117097605042c486d9023e1acc0a788350c720ebc24783610c2d00ce2a18031804e05a408b8033097600c2019d65302e6009c457811702fa304c44f82d70db61c3c0b481850a5a114425194f704fe391a018c8af0309009e3b184f50caa147429e92e70886009c35a803b005a00c4019834b2e5d080e31294af233a2acc14d8a70836b08d42129508834f069c0da41fd8a2213c20dfc84d11720a8a0d3c19509fe2d420bbc4412d15043e0bb81a6821b2bd408681bf021e2f2439d8bf683f7198401584b282ef0c041838176804f14f40218443010a15f401d802683ef15041e441ef80565ca20f6c02b27bd07a690c87770545078e0f38c132be607ac56a417b957e305c54b4137abe60502084cae709fe2b22070c9d101c100ae18b8013aec205a4009817b14ca00ac09b86fb0dfa1b1435a81090976300418b81a926e24644a8382f917da2e14107815303c607a2084ca65026e1b94362831705f2056c0be8aa5153618cc36b852d021105ee36281e480571bf4015831704fe01ba051c0bd233900ae37e801700261d845514013826e1bec37e86c30d8a1ad418b93712a0e0be49d881c500261d0c015827f28e6058c0b085770672512c23c91cf13564d548f387bd2536575477b40138d8a0c5c17c9191041e187430995070df64dc40e286fd2762079436186b5177e47e4009816102f60ccc6058c7909a2028a0bdc6c5062e0be435a86c30dfa07949b893b12a0e1bec0e291910c3a083c5df91f90026184c13f80a38a4a028c23c4013aa0e054c01a801304fe0cbc3d2859903465bcc226401382a6541c009938502f5004e199801318f221846d281a283d712ec0038c9483d3068c5eb41e38c6a125a09bc6fd0d8a04dc0f19769168a079618b938283c71b14b2c813703c656dca7f41e383c61bec37e8a8315ae2b6c4c48ad883c71bf454c4137826e1bec37e86e50d8a0c5c9c181e303ca29945a58b47169206c4b2c8b1c8363170c31296c1044606c4439892f114e15545f241e583c607940f3c0071619079609b81e3062e1bec37e86c50d6a1b5c0f28c5f002e4dc48c8950705f22e740f9820f028e056c0a9864b03ce31520f2c1370dae078c18b86fd0d8a07940f48b7f17c6192c13c85c305f2482c0ad84fd17b907a609b81e303ca0c5c37e86c52322541c17c81f3041e051c0ad815315b21b5c37e86b5002e191c4c48b9b03cf13f416081a3157d0796362965883c71b1418b93830dfa29ac3b08111026f1bf40c240a98dae1bcc8cf84bf11ba02a42b182d9026e15541f541db88861a840d9858683b35d1cb11922905f2184c10782a91271075e5578a3915350756698824883a71dacbe241d1830e05aa0e6c29512e1031e52f81688017002c06340c38016030a0e5c00b088d071e00586ce8383002c514409f8016027a0dfc00b13c9065600581948377002c18441b980161a420dbc00b0f6506d60058b3e8043002c01041a7801607020c9c00b0325032600580c8834b002c3ab419f801628da0cdc00b260906460058bba831f002c48e418d801624620c4c00b0ed906160058adc82ff002c548417d80162a9a0bbc00b185905ce0058aea82df002c58b416580162aea0afc00b161105560058b0e829f002c566414d801629e20a4c00b16c1050e00586428283002c580413f855200d202ac00b00a904ee0058a7f152629f451c8a9082733c8c7b1855b1ec104ce005819314bd02fe2c080bf0b0504c61838a7a825f002c64b412d8016587a094c7630bb102c60058aeb15da2abc0588a9a824b0e9c34d411f8b120bfa08ccb67153d03ae0d88ab481cf452c8a88551207d033e32781f904820b8c3858aa316de242c48782a503621bdc36f830327da46bc49685090ffa1fec09481d70fb621cc9dd825525de135c07d80cf09160e0c99b401d8c62140400e40e38c4e038a005d59500150196448837300c9037636d8cce81b30e7498840a98c9219f4337403b8b0615f461f8611028200ea01bd6f529a606ec1ba401980322bb400386d70c4a00dc39088b310ca2aa4043d5f3160500de01b811f159d00de27c8aa9124a00dc0438abd009611149d98c8104422c0a01bc037152613e45548007010e4ecc55e8c8116a62c0a01bc4f91552189401b80871579006608c80e7000e2a6c00c8aaf0c921c6c05480eb019102a608c80e7000e2a6c00c8aaf09f2282c36b8667024a2b0406e81872ea20c1c53682ab01b20c2c16195072c464e0c14393e7041a055c35e86c501520ccc3b2950d17320d2c2d840d99536001c16b871b01b104960038a9b00322abc32480eb81d60b0c0fd8121853629b2075c0070dae199c0759751116621940f1964281d70c1c9d98a6c81cf192450580070dae189438d866702420c2c133811f18ca4cc429580e70e72200c46182d510fa03ac49e876d0ade48c208fc501023d048627c8087000e1b5c0738121097d039e33385cd01ce006455941219416192490088c310fa18942ff8555023f) (q (ReplayFast.packedGroup 6 0x5a4024c26d00c6014c12c804880c705f40518aa4807f0a5ca458005005e0a54147803f15ea06e40868b8305ae43aa01fc00500520a5ca4583e12a060a3c14c803f03aa027201fc00500520a5ca459503274200bc14a828f04da064c0258eed1f8a445c7af902501a2574a017c761291601ba006c29505320014014800d0a4a14440178761259e07bc01f86b50d8611e4ab781c302cd00be00685110a3a00bc0318c630a8a05a400280292a0e01b403c832d2762051203cc28f000a00a414b829900de039c03b8d1101b63f6a031c00d0a22147414a828f000a00a4631854500c61a5c02880e702d1018e147800500520a5409981b91785016681f8f6d1f9a1d2409687e280a3027c0888a52805f00bc34b832d001a144428e802900b2318c063816900c6014203ac7bf02ea343a031c2b312c5016600685110a3a1512020c10f033e071c4e5864d10de0642017c005005d003614a829705320014014800c807f1d84017c19700dd00364b8847528e60d74031812700f100160068041258601ec0419579007e00bc1938011000a023c1438295045a0c74048829b0a3a01d4226816905660e4a020c03f064e00440148167045a064ca4e9544801b024c01f808f045a0a1c1098029064e00bc64c831f00b21d240068e8702f23b3a006c22d042627a43de800d1cca403c16480be801b1efc94a87bd0f5a02ac006808b022607740204059807e023c116802f064e004402c80b301a60acc73b40b3864e00fc047822d005201646bc8227045e360c205905280b31dfc049803f011e08b41438213005e0c9c18f8029016601647438fdf01f2553c9438112816702cc73e89af017f077474740b393d21efc94a87bd0f5a02acaa8800d02260b240ee8fe4812700fc047822d042600a4193802f19323e9473d80d302ea1efc94a80ab2aa2022c7c9877f1d7d023e968803e80eb00a4193802f00220acc798405984b608aa01fc02f064e00fc1a88010807f0ac4008402f863e0c9c0178fc30052408c083812f1d3a04d477580cd02ea1efc3d181051eb900be0478781011e0c7c19380292046041c0978e9d026a3bac06681750f7a4a6c3e187c1222600bc0b481030a9a441c88781c907ca0a5c678402f863e0c9c09e8029204604d477580cd020e00bc049851f016603fc05f8e9300ea077c87e9115214200fc02c402f827a03a4193831f00520a4411680711a2a41dc01790ff022a4452049c0e9012a16147f6408f863e0c9c01490232216023c8898551092605a2047c31f064e00a48118107025e3a7409a8eeb019a05d43de87b9000a024c7f68a49011e090418e82e3029603dc7ae4093864e0c7c88580292046041c0978e9d026a3bac06681750f824a7c0b1910f0aae024a09ac2612aad024e08092370c3611fc7ae90ff0702024a097c31f064e029c0148135025e059a09ac327063e00a481181071bbd04be3bf8eea825b4d0c8a0405f8cce0622009c013272d012e025805e823b58ac0b34103a226154c81140a395322a6c53284fd014503ee0f88b1081db14ac2b68c6281b73e2c65e819c818306540d38148817700240b7403b815e1b5c01d84ff264a22b491f818720ba151c221858322d614ac06d930d08ae55c47c340ad810a061c05d86d700762b3c37384430d42160c05685bb0a7212dc55f8703113e2d94b824085830e021205dc085015f1dac58a80bb15b6110c05780c1023902be01d851d0a6602bc27f8acb24a20fd42dd86dd15fd02ee3b580ba81bb134c3b5803b807602ec22191a115a21bac0608a6d030e14740ed80ad0b7612dc06e8ae281af0c143be40bb88861474b87403b8bc22ba2019cab3132e299a018c16f0ca200c40a6811702fe05f4022827504ee004410b82d702fa00240bf816f0626045c373920111821fa43f888650066061c0b4803b0db2050201dc6e7240223043f887e918c212ec14f86830d820af2019c11706760b5436d829f0d06590c6098d2d057900c60bf800902de05f4189812f029a07d408b86e70e1a06340c7827300521b6c16b829f0fe606b4018831f240231848118deb1186230409a87db0fe2219495082530d061c1424180fb019a0e3c99b403180de541c3a880ed0021009e0d48172801300cc439802702aa00c40bf817d0176035c01d8169006621f40138155006205fc3259481062e001408b8165001205cc998814f0c4e109c33785cd02810026018817f03f21bec019802702aa196ca40830b0012053408b8141006621f4962802702aa00c40bf864b0b12188c2e686d9136619bc2cd814f0846066497c95570469035e0be803b02d200cc43e802702aa00c40bf864b0a82150c08b8173030a1bb425d870f08a2050431185cd0a7619c414e82a5039607940b240bb82be57240a04033806605a401dc02702060552019c03b02ca009c0aa8033084e053c1d784230ffa00c40bf817d0f8e14949b781928067229c019852b0176035c0be411f8356487c09640d7804e0c5ca4080d7022d02ee01988a70ffa009c05d81730a5a06140be81170526035e0db964281770594295803102fe05f451787de806700cc0b2803b914e009c0aa817d062e57940f1403380660b8c3fe803102fe149401d814701ae064c3e3817c80771ff4018817f0fbe05f2019d65302e600c40bf81f90a8e216c424802702aa192c0a780c90c4e) (ReplayFast.packedGroup 6 0x23400982f8801f00f418b95e5002e00ac9cb968100525da4007873705e2541c017815300da008405d8007004a2a2c1428a82804300d427c802102b20d6c200802d07e100be18b82f10cc20be4154801b062e0bc417c82a90d7a4634af29507007a005c015968100525da4007873703461b1c01080bb14c6265c5444029862e00f4b1196590d7a1b44014816104c6005c23b4029acb20c5c178801305521b4410481ed0cc61c6401e8029081e104c1318415069a005c06c801b005e050c1f482f105521af4a8380b6805f244c143805b066500a618b82f12cb2198c104831704e201342e78013055204ac00d954100c9004e153813e801f004c017831705e2541c014803d001e00e40b8816b08ea4914074815303ca019c04a40398a4a0c5c009805102a6004c0178317065a00a401e800f2a0e00d402481e500720d6403881452bca4ec2024c317002600bca83852500a2058c1968241289600a40d48d110ec631e4aa28861023635440b495e500910146014918d0239004e18b802b272e0c5c009802f0482541c01e805104f200ac02c82f924520aa4107803500d602340e2406b807a004c18b824103064ee4a83806b000d016618b824103064ee402c95070ec6054c0ad815702c200d403681c5049a03041ad800f08e901b60a9950702ae00d4015808c80b30c5c0f2918d02c2003c9224013862e541c0158013272e090401e8051000e1cdc05d86d72aae09e4199802508260b5407095b32c4e29ca009c03d000e0164009806b805e00f402882790ec600ac39b81690176579436b8541004a1bb40d8806b049a5b5445988b710ca1de40368a2b14d62b5c8c68163036901b639b80bb0dae1b84568406b8a821cdc05d8169019213f4090405981be07841994051805e1d8c0048169007a1894325824100560c5c00395070dae07ec3a395e527625a0401282eb00a213f44d087210b7622d4459887d106621940ff817b0b72016405e8ad680b356cc2d98361037a50c40f08a6b060e16aa028c03d000e0094376801715ca2b4416b808d2b6607ac85c94d700fa0dbc2dd887a80371b1400d40038c4e000a006c00d03cd013e0dd80ba809b0c6c0274043800a073a01fc3ab0ca21cfc45f921909be1abc35580f0807b014402681550e1600fc01e87370ec65d84452976925ce010c1858ad9156e2a8c3728b05161a1144152858b0dae016437a878903f2193c3fd88b30c020bbc26c8720807f05543158afc807b014401e8ab716222a8c0358ad90a724ddc582803f03162a32035c15500a22c3436b8b11009a134c228937f021250d453a8afd0b121c2c8ce94f71159018e29c818a80b3014454689291621014e29793b503d222b445f923f05061ce2028c053009a134c02880fb2bca11642958073160a1bf40aa938d062e2a340678ab680a30554026816900b207a445f84fd00a6014439288ad247e018c58883a924c221141858b05028e2e9c0ec805280c7018cba08ab680c7055402681bf1002579418c8aa30f8e2a3202cc16900a6018c456805916220554ba08303156d018e02681552d4e2bf202cc155009a13f491f9185108a0ea4930814705ca0c2c58281d9156d014e56c816900a62adc0aa804d09fa114458686eb15fa2f2c551405382d22b6402c81550c62014c14d8ac880b3055402684fd161a1b7c05e872080a711540aa40518dbe0552026c04d2ca62b9a026c72b03522b9a020c15b03f900f601e8b10807f48ac46087f1016a2c3201ecaa314720552017c02b062e4ea2016c16308e9005631281692daa1c8c27e81c0801b02bc08b4005800a00f403786930d020034016802f00520f84a8180cb002a0a5414c836d074a23241ae86bf0ce500be0168197000a01bc3b5868100520f84a81802d002a003401180cb052a0a3c14c845902ce05acaab85250a2258ac2f680990d6e1afc1378391095500b600a800d0196116414a829705320014014802f00ee01bc1f0868102ce05ac292962b005a0d7c35b402f80da00bc01ec32d002a001414a802902ce05ac292962b012e00449148192805f0034014845c802b00342b3829705320014014803f008201b422e800d0196159c0178041007a005403681230052001414c8297051e00fc011847f052a0cb4634834302c60144031804c802b01b40918029000a0a6414b828f007e008c23f82950d2e10fc20083fb012a039c00a84b119c2013201ec04100da048c014800505320a5c147800d0196159c01f802308fe0a5446487ed0d8a4bf402995072322551447f8697007a0164026c0ef00220134aba8eb71cee377c7984053852a00340658029000a0a6414b828f0ace00fc256853f0fda4bf446486bf0082028452c84e706bd010600680cb08b200a40028299052e0a3c2b3803f18ce00bc32b814700460a541bd844106da05dc96888910766337c47f88c9112a1fb429f8595074e0ebc36292fd012a46440cb839d1aa205c40ae834709f203cc0208139096a1e143d18074807f01ac080865700a601dc29f84a52a060f840c08cdf007d01ae04192c280c7541caa2402f805e05a2029c657020201dca8183e1083a293469d806b007f541c0b6402f801a032c14c802903a6112428e81cc80471d848bb400d800a0a5c006802f03660a5414782990052522c9d09503007e541c0d480ed2772551468885450046)))) (q (q (ReplayFast.packedGroup 6 0xc0b48a390026005c00e801f00421b7c39288ad237646141dc846115321f142fc81a10011008600b84610006008451c8a9902d2000c00e802105421b7c00f8725115a46ec8c287c50bf20ee40d082ec8043000c36f8169002e004c0148021155500a600980030dbe00740b4801f0e4a22b48c28017035e29fc32887c508c22ab200fc0170026000c36f816903260c0c00f80218e2e000c99388ad230a0ee42308aad2d9a1f14033865114fd007600e800302d214040098021004e28e454b801d00020082013c0010349008600e800309f2004c0108a67034a467499888b5115a2acc962918523260d3c2958013152a48d40384021803a05a400185010dbe0a840108a691482035a010c2a1000628e436f802122fd0076001801b0026075a00bc01b0006005c00e802711f629b48ce822115c5009e0018017003a0a8451c86df147e00860a380d714c9007600180210026005c0c9801d0dde193400d86df14ce2abc0d286332e8a4cc2010c013002e064c00e80030dbe1cdc39288ad230a488402580030026007400b81930dbe1c94456918524c2008401383b90e2e4884185852b116a21cc00d873700520d5c00c8075002100a633286ef0c9a1cdc1b085a7035609a40458004804f0ee400186df0e4a22b48c292610a5646ec0f982070416015c0a3800900062a5455c894f1565008600980170326006c39b80b0802f006c009800303ae00743778013000605a400b84f90a02007c18182a1287e008438b83b90106019c540402180060c0c377858b0dbe18942c98bd30a565ad200fc0011555005e00e801300061f2c93088bf0eee4ed49bd8016803b004c00f80028037004c00186df02d213f417086a30036064c0f488bf24c2007400fcab514722a8200ec0030dbe064c39288b5258a007451c94830b760464532401d80062ab4b7385bb0065006e0b4801300061b7c27e801b0e4222b48c28021047205a400184fd05c2004c00e801f0dbe006c39088ad230a008418587372d42016c09d401d803a000a00fc00309fa1b7c00d8721115a461493088b310ca1a8c1818aad2dce16ec5598465056208dc55c401d9822001a00dc00309fa17ac2f7862b00a6005e1818ab28027005c0d48013153606a400b801302d2000c39b84fd05c2006c17d814714164f0a00dc0030dbe1a8c54c800309fa29f43288a650c660c1c42188bd028e1bbcb3e8aa08027000c36f81690de6004c27e82e10d464f040a382fb293a007400d8a82803b000c27e86df0de60c4c22a93d28037000c53196e9060e1934455401380061b7c39b8a6d0c660c1c8ce86cd002222b45429185002614ac0c58b8a8027498491a801315c9005e0b4801703522a6c17080030536006c98e8a96802f1bcc00b801b8352000c36f829b01921f7403c806f028e4e0c9e1830b0d324f4a00bc1a900061b7c0b487370a560b845c5818b002e48ac45f8777264e0a6c5604013809a0bec18a812b26e20bc40a980510035002e0018acf003a2a4a004c2a103260bb2001c04f02fa000c0a780090016230443287f1022e00bc00280bb053e1b6c16b96430b76010c0a081690b7e1b840af8185007201ac01481ab01122c8c03b831302fd002e01780bb2456026c0bf400982fa002405d8013022e007c91596bd02fe14ac0c5800a803f230443281368027000ca55814e800706a40098627017619241e0817d0de6063c0c681730756009c0b480c90336109c1e680e3000648d400f882510fa23141c39393298e1de406a821e804f05cc1d580270176004c0188185232e13e40e84031804e0bec05d817d02fe0c4c379966f11861f6c01380130a72047c443814d040a5274916967f053a1b14368963d02bd009e00980bb02fa1bcc0a3815b02e6086c0c28027006205fc189966f118621cc08b96c126ee057a018c17d0026051c0ad8027017605cc10d80630309009e0b980bb02d2066c6188a50802702ec0be80270056004c0bf8313006205340d483c1017605cc064819b007d00c605d817d002605fc18986f3004e00ac1e08719040a019403c807302e603240cd81248027045c36d817d05ae0a7c18a8209009a001413481ab004e00ac1e0871901761bcc93282fb26e20bc40b980c90336054c009805d076e050401e808d2b1600dc0af402780620eac0134031828218b400283c102fa02ec0188603006a0534020830b062605fc052807728c20ae2020c031006a053430181410b12001405d817d0de646240bf8315043201da018c1410b12001402280bb02fa1bcc386800900fa05fc3288313006259bc102823b2c0e230caab81dd0c02091c1218ed8807b00240c2845102e600f4020406d800a0124015806c807b037401e4091815a00f2042c085007900ee01d803c8047008c01e4005800a00f2047d2cb0079023607a803c8117199c061408981ca00f2040c0810079010e021803c81075b0c01e407d879e00f203dd19b007901e6044803c80ef130c01e40758c2a00f2039c60f007901c61fa803c80df03f401e406da3ca00f2035d62d0079019e2b9803c80cb14a401e405b851200f202cc89300790146342803c809b196401e40498cae00f201cc653007900d631d803c805f18e401e402d8ec200f2015c76b007900a634e803c801f07bc007402189fa0ea200bc52f1509003e0078029062e177c178802b00da) (ReplayFast.packedGroup 5 0x1e000851d0002003400180070016001400091a1018a0544562400b800e23bc475800100060014312853926ee2b1c00685c3152e3194054818b18ed001e00280030032000400686e700061b5c00286490c4a5b1408597650a5622d4459887d10ca001cb2885cd05a100160008003000a00ac036800900760242004c51d0001001e0c3800182d20004004801100061b7c007800b1572001c5528a770542035c011919d028e2b6c0fb843515d1002e53b83190616003c001919d115a46ec005401180061b5c0b480090002003c0088013152a2994150919d01ae051caf28a990dd60f6c0fb8a9a8027000400481690022003c0c980170026579400a40138026000c1868a630c660f5c25d95e51505005e00186d70002003c004819317c205a4000800f0012273400a80030dae22cc43286e114d623d41108ad4802b000c36b80168027000c36b800f0026273400a801794ce2ab48ce934f0dc1005600186d70be22284370974f14d5004e16b829f00061b5c00982e70be201fc3fd88a10fd2304c37086c10575004e16b829f0dda003c0018a7f14ce467445987f10a1a03ac1674011801e064c009802d0021004e18c830b00061b5c0079751116622b443291bb0026590c14f850d0b860b9c55a4013952a5314532400b80062ae49f68a8e8013000400781690006002c002802d0102002403d965300220704009852d008d004e00183031559002e00186df000205a400380131166002c25d802510ca001caf982d12c85004e001800f2ca60052005c00700061b7c000800f00162a5460988a10eee09ec01380148017000c312800107ae0092004c641017231fa000c009000229ec0018131233a22cc3f480168003004c0d480091552004c0008003157a01540058acf276602e4549804b2e9a0162005c0030dbe00240b486310a024c9c4fd88b51526209443e828727de08d401a80a7084e2c0c4a183d30b2e144483f400180122aa4009801b02d206a40008abd0096002a00dc009053e000c36f926527662af402a8acf0c6200441008717000615d41dc8665046601841858329235a0ba200bc00915522c541228b02802705a4001800915da13f4554829f00262c54505823d002e29ec3c38b02802f05a4001800915da13f436f8017159e01242dc8abd00aa11a49d98a92802f05a4001800915da0a7c36f93a511660f6c4328adf2c8616ec9fa8b0b0b7e2c0a009c05f00122aa40018169162a0044098805505362b3c9d288b310ca590c2dd8087000a00d404740098e6e004c00d801d00120704058400982d2004c00b801d003e000c36f8725116621940048a9508c22ab43708ab88013)) (q (ReplayFast.packedGroup 2 0x5d94459806916050036000851d000600ac01d400788fe001456789210002151c00191a126ee2bb41408b0a800b000400380050a320032002c001000e4684002800315c650d40058a6c801b001400785332d7622fc3bb8001000e0014001820302a20032007c001000e2b540028003286a29ac005c6cb0019) (q (ReplayFast.packedGroup 1 0x240424003800e000c0368000800700140008007286a29ec001800b1605001e0028b15000a2b3c006800300021c2c36b800723422b7c57686eb08a2) (ReplayFast.packedGroup 0 0x2061c002800302520002002c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33621 : (runProg 6 (evenMask 217) (s33621,get4 s33621 0) p33621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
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
  intro h15 h26 h64 h74 h78 h79 h91 h94 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33621 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7411,(R u1 Z4 1)⟩,⟨(R u117 Z1053 117),(R Z4640 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2008 103),(R (R Z5500 u91 91) u124 124),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2736 53),(R Z6552 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3801,(R Z7529 u94 94),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),(R (R Z4925 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2191,(R Z5836 u124 124),Z2191,Z2191⟩,⟨Z2894,Z6785,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4096 u15 15) u79 79),Z7718,(R u65 Z424 65)⟩,⟨(R u26 Z1505 26),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2362,(R Z6126 u74 74),Z2362,Z2362⟩,⟨Z3072,Z7031,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4346 u91 91) u114 114),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1827 4),(R Z5215 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2503,(R Z6346 u64 64),Z2503,Z2503⟩,⟨Z3352,(R Z7164 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3671,Z7442,(R u65 Z24 65)⟩,⟨Z1098,(R Z4674 u114 114),Z1098,Z1098⟩,⟨(R u103 Z2029 103),(R Z5566 u114 114),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2753,Z6602,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),Z3859,(R Z7587 u64 64),(R u65 Z218 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2225,(R (R Z5861 u114 114) u124 124),Z2225,Z2225⟩,⟨Z2910,(R Z6855 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4117 u15 15) u79 79),(R (R Z7747 u64 64) u94 94),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1638 96),Z5071,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u78 Z2390 78),Z6186,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3179 u64 64),(R Z7071 u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z887,(R Z4410 u124 124),Z887,Z887⟩,⟨(R u68 Z1863 68),Z5285,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2623,Z6406,Z2623,Z2623⟩,⟨Z3412,Z7197,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3732,Z7461,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,Z4702,Z1129,Z1129⟩,⟨(R u103 Z2062 103),(R Z5694 u114 114),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2789 117),(R Z6669 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3883,(R Z7643 u94 94),(R Z304 u39 39)⟩,⟨Z1343,(R (R Z4994 u15 15) u79 79),Z1343,Z1343⟩,⟨(R Z2264 u42 42),Z5986,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2936 121),Z6932,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4174,(R Z7781 u64 64),(R u68 Z590 68)⟩,⟨(R u1 Z1672 1),Z5137,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u103 Z2441 103),Z6266,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3237,(R Z7095 u74 74),Z3237,Z3237⟩⟩,⟨⟨(R Z967 u91 91),(R Z4501 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1924,Z5309,Z1924,Z1924⟩,⟨Z2669,(R Z6456 u94 94),Z2669,Z2669⟩,⟨Z3471,Z7244,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3775,(R Z7487 u64 64),(R u4 Z154 4)⟩,⟨Z1163,Z4732,Z1163,Z1163⟩,⟨(R u121 Z2121 121),Z5809,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6716,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4064 u15 15) u79 79) u91 91),(R Z7677 u64 64),(R u68 Z365 68)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R Z5029 u15 15) u79 79),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨Z2318,Z6054,Z2318,Z2318⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6978,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4234,(R Z7832 u64 64),(R u78 Z682 78)⟩,⟨Z1765,Z5176,Z1765,Z1765⟩,⟨(R Z2478 u64 64),(R Z6309 u94 94),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R u96 Z3299 96),(R (R Z7131 u74 74) u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u68 Z1004 68),Z4606,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1962,(R Z5476 u91 91),Z1962,Z1962⟩,⟨(R (R Z2714 u114 114) u124 124),Z6514,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3546,(R Z7310 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3625,Z7421,(R u1 Z9 1)⟩,⟨(R u117 Z1064 117),Z4648,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2012 103),(R (R Z5507 u91 91) u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2740 117),(R Z6561 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z175,Z3826,Z7555,Z175⟩,⟨Z1212,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1212,Z1212⟩,⟨Z2198,(R Z5841 u114 114),Z2198,Z2198⟩,⟨Z2898,Z6795,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4104 u15 15) u79 79),Z7724,(R u65 Z431 65)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5049 u15 15) u79 79),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u106 Z2375 106),(R Z6138 u74 74),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3076,(R Z7042 u74 74),Z3076,Z3076⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4358 u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),(R Z5221 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6358,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,(R Z7170 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R Z7448 u94 94),(R u65 Z28 65)⟩,⟨Z1105,(R Z4679 u114 114),Z1105,Z1105⟩,⟨Z2045,(R Z5576 u114 114),Z2045,Z2045⟩,⟨(R u53 Z2757 53),Z6630,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z244,Z3866,(R Z7604 u64 64),Z244⟩,⟨(R u121 Z1280 121),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z5867 u124 124),Z2235,Z2235⟩,⟨(R u57 Z2918 57),(R Z6877 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4122,(R Z7756 u94 94),(R u4 Z554 4)⟩,⟨(R u96 Z1642 96),(R (R Z5099 u91 91) u124 124),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u78 Z2394 78),Z6206,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3183,(R Z7076 u74 74),Z3183,Z3183⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z4480,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u53 Z1877 53),Z5296,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2646,Z6418,Z2646,Z2646⟩,⟨Z3418,(R Z7205 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3738,(R Z7473 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,Z4707,Z1134,Z1134⟩,⟨Z2070,(R Z5699 u124 124),Z2070,Z2070⟩,⟨(R u53 Z2808 53),Z6678,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,Z3907,(R Z7647 u94 94),Z334⟩,⟨Z1349,(R (R Z4998 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u106 Z2270 106),Z6006,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2940 121),Z6940,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z619,Z4181,Z7788,Z619⟩,⟨(R u65 Z1698 65),Z5161,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2455,Z6276,Z2455,Z2455⟩,⟨Z3246,(R Z7107 u74 74),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z973 4),Z4505,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,(R Z5424 u91 91),Z1935,Z1935⟩,⟨Z2674,Z6474,Z2674,Z2674⟩,⟨Z3498,Z7259,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3782,(R Z7502 u94 94),(R u4 Z158 4)⟩,⟨Z1177,(R (R Z4909 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u106 Z2163 106),Z5816,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2866,(R Z6733 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4068 u15 15) u79 79),(R Z7687 u64 64),(R u68 Z372 68)⟩,⟨Z1470,(R (R (R Z5033 u15 15) u79 79) u124 124),Z1470,Z1470⟩,⟨Z2325,Z6078,Z2325,Z2325⟩,⟨(R u57 Z3001 57),Z6986,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4246,Z7837,(R u78 (R Z700 u74 74) 78)⟩,⟨(R Z1790 u39 39),(R Z5182 u114 114),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2486,Z6320,Z2486,Z2486⟩,⟨(R u96 Z3306 96),(R (R Z7135 u74 74) u94 94),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u68 Z1012 68),Z4614,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1967,(R Z5481 u91 91),Z1967,Z1967⟩,⟨(R (R Z2718 u114 114) u124 124),Z6526,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3566,(R Z7342 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,Z7428,(R u1 Z14 1)⟩,⟨Z1070,Z4656,Z1070,Z1070⟩,⟨(R u103 Z2020 103),Z5531,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2744 117),(R (R Z6568 u64 64) u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z188 1),Z3830,(R Z7568 u94 94),(R u1 Z188 1)⟩,⟨(R u96 Z1219 96),(R (R Z4935 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2212,Z5849,Z2212,Z2212⟩,⟨Z2902,Z6818,Z2902,Z2902⟩⟩,⟨⟨Z503,(R (R Z4108 u15 15) u79 79),Z7730,Z503⟩,⟨Z1568,(R (R Z5053 u15 15) u79 79),Z1568,Z1568⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6150 u74 74),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7048 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4368 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),Z5250,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6370,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,Z7186,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7453,(R u65 Z32 65)⟩,⟨Z1118,(R Z4688 u114 114),Z1118,Z1118⟩,⟨(R Z2051 u39 39),Z5586,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u53 Z2761 53),Z6646,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3875,(R Z7629 u64 64),(R u78 Z262 78)⟩,⟨(R u26 Z1299 26),(R (R Z4972 u15 15) u79 79),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨(R u57 Z2928 57),(R Z6893 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4144,(R Z7760 u94 94),(R u4 Z561 4)⟩,⟨(R u96 Z1652 96),(R Z5112 u124 124),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2407,Z6218,Z2407,Z2407⟩,⟨(R Z3207 u94 94),(R (R Z7081 u64 64) u74 74),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z935,Z4488,Z935,Z935⟩,⟨(R u117 Z1903 117),(R (R Z5300 u114 114) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2660,Z6438,Z2660,Z2660⟩,⟨Z3425,Z7221,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3749,Z7477,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1151,Z4718,Z1151,Z1151⟩,⟨(R u57 Z2095 57),(R Z5705 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2821 53),Z6692,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3954,(R (R Z7651 u64 64) u94 94),(R u4 Z341 4)⟩,⟨Z1364,(R (R Z5021 u15 15) u79 79),Z1364,Z1364⟩,⟨(R Z2293 u124 124),Z6018,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2944 121),Z6947,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4198,(R Z7795 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨Z1724,Z5165,Z1724,Z1724⟩,⟨Z2461,Z6286,Z2461,Z2461⟩,⟨Z3258,(R (R Z7117 u64 64) u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z982 4),Z4510,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1945,(R (R Z5448 u91 91) u114 114),Z1945,Z1945⟩,⟨Z2679,(R Z6490 u64 64),Z2679,Z2679⟩,⟨Z3506,(R Z7282 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,Z7514,(R u68 Z163 68)⟩,⟨Z1181,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1181,Z1181⟩,⟨(R u106 Z2176 106),(R Z5823 u114 114),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2881 u64 64),(R Z6740 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4076 u15 15) u79 79),(R Z7695 u94 94),(R u68 Z379 68)⟩,⟨Z1484,(R (R Z5037 u15 15) u79 79),Z1484,Z1484⟩,⟨Z2344,Z6094,Z2344,Z2344⟩,⟨(R u57 Z3011 57),(R (R Z7000 u64 64) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R Z4314 u91 91),Z7843,(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u103 Z1802 103),Z5186,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2491,Z6330,Z2491,Z2491⟩,⟨Z3319,(R Z7149 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z1018,Z4624,Z1018,Z1018⟩,⟨Z1972,(R Z5487 u91 91),Z1972,Z1972⟩,⟨(R u53 Z2725 53),(R Z6536 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3575,(R Z7387 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7435,(R u1 Z18 1)⟩,⟨Z1088,Z4668,Z1088,Z1088⟩,⟨(R u103 Z2025 103),Z5559,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2749 117),Z6592,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3839,(R Z7578 u94 94),(R u65 Z208 65)⟩,⟨(R u96 Z1228 96),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,(R Z5855 u114 114),Z2221,Z2221⟩,⟨Z2906,Z6831,Z2906,Z2906⟩⟩,⟨⟨Z523,(R (R Z4113 u15 15) u79 79),(R Z7736 u94 94),Z523⟩,⟨(R u96 Z1588 96),(R Z5058 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u106 Z2385 106),(R Z6162 u74 74),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7065 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z864,Z4393,Z864,Z864⟩,⟨(R u68 Z1857 68),Z5257,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2581,Z6390,Z2581,Z2581⟩,⟨Z3385,Z7191,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,Z7457,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1125,(R Z4692 u114 114),Z1125,Z1125⟩,⟨(R Z2055 u39 39),(R Z5684 u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2782 117),Z6660,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3879,Z7638,(R u78 Z274 78)⟩,⟨(R u26 Z1310 26),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2247,Z5970,Z2247,Z2247⟩,⟨(R u121 Z2932 121),Z6904,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4165 u114 114),(R (R Z7765 u64 64) u94 94),(R u68 Z577 68)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5132 u114 114),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u103 Z2432 103),(R Z6230 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3232 u64 64),(R Z7091 u74 74),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z942,Z4494,Z942,Z942⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5304 u124 124),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2665,(R Z6446 u64 64),Z2665,Z2665⟩,⟨Z3441,(R Z7237 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3759,(R Z7482 u64 64),(R u4 Z144 4)⟩,⟨Z1158,(R Z4726 u124 124),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5800,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2836 117),Z6702,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4056 u15 15) u79 79),Z7665,(R u4 Z351 4)⟩,⟨Z1403,(R (R Z5025 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2304,Z6034,Z2304,Z2304⟩,⟨(R u57 Z2948 57),(R Z6970 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4222,(R Z7822 u64 64),(R u78 Z634 78)⟩,⟨(R u106 Z1740 106),Z5170,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2469,Z6302,Z2469,Z2469⟩,⟨Z3263,(R Z7125 u74 74),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z989 4),Z4596,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1951,(R Z5452 u91 91),Z1951,Z1951⟩,⟨Z2684,Z6502,Z2684,Z2684⟩,⟨Z3539,Z7290,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3794,(R Z7522 u94 94),(R u68 Z167 68)⟩,⟨Z1186,(R (R Z4919 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5830,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z2890,Z6749,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4090 u15 15) u79 79),(R Z7704 u64 64),(R u1 Z398 1)⟩,⟨(R Z1496 u94 94),(R (R Z5041 u15 15) u79 79),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2348,(R Z6112 u74 74),Z2348,Z2348⟩,⟨(R u57 Z3015 57),Z7024,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4338 u91 91),(R Z7850 u64 64),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1815,(R Z5191 u124 124),Z1815,Z1815⟩,⟨Z2498,Z6338,Z2498,Z2498⟩,⟨Z3337,(R Z7159 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u53 Z1038 53),Z4632,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1976,(R (R Z5494 u91 91) u114 114),Z1976,Z1976⟩,⟨(R u53 Z2729 53),(R Z6545 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3591,Z7402,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3604,Z7412,(R u1 Z5 1)⟩,⟨(R u117 Z1056 117),Z4642,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2009 103),(R Z5502 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2737 117),(R Z6553 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3803,(R (R Z7530 u64 64) u94 94),(R u68 Z172 68)⟩,⟨(R Z1208 u32 32),(R (R Z4928 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2193,Z5837,Z2193,Z2193⟩,⟨Z2895,Z6787,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7720,(R u65 Z427 65)⟩,⟨(R u26 Z1507 26),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2370 u14 14) u42 42),(R (R Z6129 u74 74) u94 94),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R Z3073 u64 64),(R Z7036 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4350 u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1828 4),(R (R Z5216 u91 91) u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2504,(R Z6348 u64 64),Z2504,Z2504⟩,⟨Z3353,(R (R Z7166 u64 64) u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3674,(R Z7443 u64 64),(R u65 Z25 65)⟩,⟨Z1100,(R Z4676 u114 114),Z1100,Z1100⟩,⟨Z2030,Z5570,Z2030,Z2030⟩,⟨(R u53 Z2754 53),Z6606,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3860,(R (R Z7596 u64 64) u94 94),(R u65 Z219 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2230,(R Z5862 u114 114),Z2230,Z2230⟩,⟨Z2911,(R Z6868 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z546,(R (R Z4118 u15 15) u79 79),(R (R Z7753 u64 64) u94 94),Z546⟩,⟨(R u96 Z1639 96),Z5072,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u106 Z2391 106),Z6190,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3180 u64 64),(R (R Z7072 u74 74) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z911 u90 90),Z4414,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1864 68),Z5288,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2634,(R Z6409 u94 94),Z2634,Z2634⟩,⟨Z3413,Z7200,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,Z7462,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1130,Z4704,Z1130,Z1130⟩,⟨(R u103 Z2064 103),(R (R Z5695 u114 114) u124 124),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2805 u114 114),(R Z6670 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3884,(R Z7644 u94 94),(R (R Z306 u15 15) u39 39)⟩,⟨Z1344,(R (R Z4995 u15 15) u79 79),Z1344,Z1344⟩,⟨(R Z2266 u42 42),(R Z5989 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2937 121),Z6934,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4178 u124 124),Z7783,(R u68 Z592 68)⟩,⟨Z1680,Z5157,Z1680,Z1680⟩,⟨(R u103 Z2444 103),Z6270,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3243,(R Z7096 u74 74),Z3243,Z3243⟩⟩,⟨⟨(R Z968 u91 91),(R Z4502 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1925,(R Z5310 u124 124),Z1925,Z1925⟩,⟨Z2671,Z6466,Z2671,Z2671⟩,⟨Z3472,(R Z7247 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3776,(R Z7488 u64 64),(R u4 Z155 4)⟩,⟨Z1165,(R (R Z4904 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z5813,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2847 117),Z6725,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4065 u15 15) u79 79),(R Z7681 u64 64),(R u68 Z366 68)⟩,⟨Z1447,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1447,Z1447⟩,⟨Z2319,Z6058,Z2319,Z2319⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6980,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4236,Z7833,(R u78 Z687 78)⟩,⟨(R Z1787 u39 39),Z5177,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2479 u64 64),(R Z6310 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u96 Z3300 96),(R (R Z7132 u74 74) u94 94),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u68 Z1006 68),Z4608,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,(R Z5477 u91 91),Z1963,Z1963⟩,⟨(R Z2715 u114 114),Z6518,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3548,Z7317,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R Z7422 u64 64),(R u1 Z11 1)⟩,⟨(R u117 Z1065 117),(R Z4649 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2013 103),(R Z5508 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2741 117),(R Z6562 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3827,(R Z7556 u64 64),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R (R Z4932 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2204,(R Z5842 u114 114),Z2204,Z2204⟩,⟨Z2899,(R Z6796 u94 94),Z2899,Z2899⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4105 u15 15) u79 79),(R Z7726 u64 64),(R Z436 u74 74)⟩,⟨Z1553,(R (R Z5050 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u78 Z2378 78),(R Z6142 u74 74),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7044 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4362 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1836 4),Z5228,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6361 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3372,(R (R Z7171 u64 64) u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R Z7449 u94 94),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z4682 u114 114) u124 124),Z1108,Z1108⟩,⟨Z2046,Z5583,Z2046,Z2046⟩,⟨(R u53 Z2758 53),Z6634,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3868,(R Z7617 u64 64),(R Z249 u14 14)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4967 u15 15) u79 79),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2236,Z5868,Z2236,Z2236⟩,⟨(R u57 Z2921 57),(R Z6883 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4130 u91 91),(R Z7757 u94 94),(R u4 Z555 4)⟩,⟨(R u96 Z1649 96),(R Z5101 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,Z6210,Z2401,Z2401⟩,⟨Z3195,(R Z7077 u74 74),Z3195,Z3195⟩⟩,⟨⟨Z917,Z4482,Z917,Z917⟩,⟨(R u53 Z1879 53),Z5297,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2647,Z6422,Z2647,Z2647⟩,⟨Z3420,Z7213,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3739,Z7474,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,Z4708,Z1135,Z1135⟩,⟨Z2072,Z5700,Z2072,Z2072⟩,⟨(R u53 Z2810 53),Z6680,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3938,(R Z7648 u94 94),(R u4 Z335 4)⟩,⟨Z1353,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1353,Z1353⟩,⟨(R u106 Z2272 106),Z6008,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z2941 121),Z6943,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4182,(R Z7790 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),(R Z5162 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2456,Z6278,Z2456,Z2456⟩,⟨Z3247,(R (R Z7108 u74 74) u94 94),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z976 4),Z4506,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R Z5429 u91 91),Z1937,Z1937⟩,⟨Z2675,Z6478,Z2675,Z2675⟩,⟨Z3501,Z7261,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3783,Z7510,(R u68 Z160 68)⟩,⟨Z1178,(R (R Z4912 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u106 Z2164 106),(R Z5817 u114 114),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2875,(R Z6734 u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4073 u15 15) u79 79),(R Z7688 u94 94),(R u68 Z373 68)⟩,⟨Z1471,(R (R Z5034 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2334,Z6082,Z2334,Z2334⟩,⟨(R u57 Z3002 57),(R Z6991 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z4248,(R Z7839 u64 64),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R Z1791 u39 39),Z5183,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2487,Z6322,Z2487,Z2487⟩,⟨(R u96 Z3310 96),(R (R (R Z7136 u64 64) u74 74) u94 94),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R u68 Z1013 68),Z4616,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,(R (R Z5482 u91 91) u114 114),Z1968,Z1968⟩,⟨(R u53 Z2721 53),(R Z6529 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3568,Z7350,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z7432,(R u1 Z15 1)⟩,⟨Z1076,Z4658,Z1076,Z1076⟩,⟨(R u103 Z2021 103),Z5551,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2745 117),Z6580,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3833,Z7574,(R u65 Z202 65)⟩,⟨(R u96 Z1222 96),(R (R Z4936 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2213,Z5852,Z2213,Z2213⟩,⟨Z2903,(R Z6819 u94 94),Z2903,Z2903⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4110 u15 15) u79 79) u124 124),(R Z7731 u64 64),(R Z514 u15 15)⟩,⟨Z1571,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1571,Z1571⟩,⟨Z2382,(R Z6154 u74 74),Z2382,Z2382⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7052 u64 64) u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4374,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),Z5251,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6374,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3380,(R Z7187 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,Z7454,(R u65 Z33 65)⟩,⟨Z1121,(R Z4689 u114 114),Z1121,Z1121⟩,⟨(R Z2052 u39 39),Z5675,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2762 53),(R Z6650 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3876,(R Z7631 u64 64),(R u78 Z263 78)⟩,⟨(R u26 Z1300 26),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2240,(R Z5958 u74 74),Z2240,Z2240⟩,⟨(R u57 Z2929 57),(R Z6895 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4154,(R (R Z7762 u64 64) u94 94),(R u4 Z563 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5114,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2413,Z6222,Z2413,Z2413⟩,⟨(R Z3208 u94 94),(R Z7084 u74 74),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z938,(R Z4489 u114 114),Z938,Z938⟩,⟨(R u117 Z1905 117),(R Z5301 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2661,Z6440,Z2661,Z2661⟩,⟨Z3427,Z7223,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3750,(R Z7478 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,(R Z4722 u124 124),Z1153,Z1153⟩,⟨(R u57 Z2097 57),(R Z5706 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2833 117),Z6694,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4050 u15 15) u79 79),Z7656,(R u4 Z345 4)⟩,⟨Z1367,(R (R Z5022 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2295,Z6022,Z2295,Z2295⟩,⟨(R u121 Z2945 121),Z6953,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4206,(R Z7796 u64 64),(R u78 Z631 78)⟩,⟨(R Z1734 u42 42),(R Z5166 u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2463,(R Z6290 u64 64),Z2463,Z2463⟩,⟨Z3259,(R (R Z7118 u74 74) u94 94),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z984 4),Z4512,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1946,(R Z5449 u91 91),Z1946,Z1946⟩,⟨Z2680,(R Z6492 u64 64),Z2680,Z2680⟩,⟨Z3530,(R Z7286 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,Z7516,(R u68 Z164 68)⟩,⟨Z1182,(R (R Z4916 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u106 Z2183 106),(R Z5824 u114 114),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2883 u64 64),(R Z6742 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4086 u15 15) u79 79),(R (R Z7696 u64 64) u94 94),Z387⟩,⟨Z1485,(R (R Z5038 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2345,(R Z6098 u64 64),Z2345,Z2345⟩,⟨(R u57 Z3012 57),Z7005,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z758,(R Z4322 u91 91),(R Z7845 u64 64),Z758⟩,⟨(R u103 Z1803 103),Z5188,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2493,Z6332,Z2493,Z2493⟩,⟨Z3323,(R Z7150 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z1023,(R Z4626 u114 114),Z1023,Z1023⟩,⟨Z1973,(R (R Z5488 u91 91) u114 114),Z1973,Z1973⟩,⟨(R u53 Z2726 53),(R Z6537 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3577,(R Z7397 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7438,(R u65 Z20 65)⟩,⟨Z1090,Z4670,Z1090,Z1090⟩,⟨(R u103 Z2026 103),(R Z5560 u114 114),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2750 117),Z6594,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3840,Z7582,(R u65 Z212 65)⟩,⟨Z1231,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1231,Z1231⟩,⟨Z2222,(R Z5856 u114 114),Z2222,Z2222⟩,⟨Z2907,Z6833,Z2907,Z2907⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4114 u15 15) u79 79),(R Z7737 u94 94),(R (R Z540 u79 79) u91 91)⟩,⟨Z1594,Z5059,Z1594,Z1594⟩,⟨(R u106 Z2386 106),(R (R Z6166 u64 64) u74 74),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3158,(R Z7068 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u26 Z869 26),Z4396,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u68 Z1859 68),Z5277,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2582,Z6394,Z2582,Z2582⟩,⟨Z3386,Z7193,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,Z7458,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1126 u94 94),Z4695,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2056,(R Z5687 u114 114),Z2056,Z2056⟩,⟨(R u117 Z2783 117),Z6662,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z277,Z3880,Z7640,Z277⟩,⟨(R u26 Z1311 26),(R (R Z4977 u15 15) u79 79),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2248,Z5974,Z2248,Z2248⟩,⟨(R u121 Z2933 121),Z6910,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4166 u114 114),(R Z7766 u94 94),(R u68 Z580 68)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5134,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2433,Z6246,Z2433,Z2433⟩,⟨(R Z3233 u64 64),(R Z7092 u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z956,Z4496,Z956,Z956⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5305,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2666,Z6450,Z2666,Z2666⟩,⟨Z3443,(R Z7238 u94 94),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3761,Z7483,(R u4 Z146 4)⟩,⟨Z1160,(R Z4727 u124 124),Z1160,Z1160⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5802 u114 114),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2843 117),(R Z6706 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z7666 u64 64),(R u4 Z352 4)⟩,⟨Z1404,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1404,Z1404⟩,⟨Z2306,Z6042,Z2306,Z2306⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z6972 u94 94),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4224,(R Z7826 u64 64),(R u78 Z635 78)⟩,⟨(R u106 Z1743 106),Z5171,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2472,Z6304,Z2472,Z2472⟩,⟨Z3292,(R Z7126 u74 74),Z3292,Z3292⟩⟩,⟨⟨(R u4 Z990 4),(R Z4598 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,(R Z5453 u91 91),Z1954,Z1954⟩,⟨Z2689,Z6506,Z2689,Z2689⟩,⟨Z3540,(R Z7291 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3797,(R Z7523 u94 94),(R u68 Z168 68)⟩,⟨Z1189,(R (R Z4920 u15 15) u79 79),Z1189,Z1189⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5833,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z2891,(R Z6763 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4091 u15 15) u79 79),Z7706,(R u1 Z402 1)⟩,⟨(R Z1497 u94 94),(R (R (R Z5042 u15 15) u79 79) u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2350,(R Z6114 u74 74),Z2350,Z2350⟩,⟨(R u121 Z3036 121),(R Z7026 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4340 u91 91),(R Z7851 u64 64),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1818,Z5192,Z1818,Z1818⟩,⟨Z2499,Z6340,Z2499,Z2499⟩,⟨Z3339,(R Z7160 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u53 Z1039 53),Z4634,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2004 103),(R (R (R Z5496 u91 91) u114 114) u124 124),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2731 53),(R Z6546 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3593,Z7403,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7414,(R u1 Z7 1)⟩,⟨(R u117 Z1058 117),Z4644,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2010 103),(R Z5505 u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2738 117),(R Z6557 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3806,Z7537,(R u68 Z173 68)⟩,⟨Z1209,(R (R Z4929 u15 15) u79 79),Z1209,Z1209⟩,⟨Z2194,(R Z5838 u114 114),Z2194,Z2194⟩,⟨Z2896,Z6791,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7721,(R u65 Z428 65)⟩,⟨Z1509,(R (R Z5047 u15 15) u79 79),Z1509,Z1509⟩,⟨(R (R Z2373 u14 14) u42 42),(R (R Z6130 u74 74) u94 94),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨(R Z3074 u64 64),(R Z7038 u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4352 u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1831 4),(R (R Z5219 u91 91) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2505,Z6350,Z2505,Z2505⟩,⟨Z3355,(R Z7167 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7444 u94 94),(R u65 Z26 65)⟩,⟨Z1101,(R Z4677 u114 114),Z1101,Z1101⟩,⟨Z2042,Z5571,Z2042,Z2042⟩,⟨(R u53 Z2755 53),Z6622,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,Z3861,Z7599,Z225⟩,⟨(R u57 Z1248 57),(R (R (R (R Z4963 u15 15) u79 79) u91 91) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z5865,Z2233,Z2233⟩,⟨(R u57 Z2914 57),(R Z6873 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4119 u15 15) u79 79),(R Z7754 u94 94),(R u4 Z548 4)⟩,⟨(R u96 Z1640 96),(R Z5088 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6193 u94 94),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R Z3181 u64 64),(R Z7073 u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4416,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1865,(R Z5289 u124 124),Z1865,Z1865⟩,⟨Z2635,(R Z6410 u94 94),Z2635,Z2635⟩,⟨Z3415,(R Z7201 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3735,Z7466,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1131,Z4705,Z1131,Z1131⟩,⟨(R u103 Z2065 103),(R Z5696 u114 114),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2806,(R Z6672 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u103 Z317 103),Z3885,(R Z7645 u94 94),(R u103 Z317 103)⟩,⟨Z1346,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1346,Z1346⟩,⟨(R Z2268 u42 42),(R Z5990 u94 94),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2938 121),Z6935,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z595 u74 74),(R Z4179 u124 124),(R Z7786 u64 64),(R Z595 u74 74)⟩,⟨(R u65 Z1689 65),Z5158,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u79 79),Z6272,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3244,(R Z7098 u74 74),Z3244,Z3244⟩⟩,⟨⟨(R Z969 u91 91),(R Z4503 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,(R Z5311 u124 124),Z1928,Z1928⟩,⟨Z2672,Z6470,Z2672,Z2672⟩,⟨Z3475,(R Z7248 u94 94),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3778,(R Z7491 u94 94),(R u4 Z156 4)⟩,⟨Z1169,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1169,Z1169⟩,⟨(R u121 Z2126 121),(R Z5814 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6730 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4066 u15 15) u79 79),(R Z7684 u64 64),(R u68 Z367 68)⟩,⟨Z1450,(R (R Z5031 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2320,(R Z6061 u94 94),Z2320,Z2320⟩,⟨Z2999,(R Z6981 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z693 78),Z4238,Z7834,(R u78 Z693 78)⟩,⟨(R Z1788 u39 39),(R Z5179 u114 114),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2481,(R Z6312 u94 94),Z2481,Z2481⟩,⟨Z3304,(R (R Z7133 u74 74) u94 94),Z3304,Z3304⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4610 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,(R (R Z5478 u91 91) u124 124),Z1965,Z1965⟩,⟨(R (R Z2716 u114 114) u124 124),Z6521,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3550,(R Z7331 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,Z7423,(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R Z4650 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2014 103),(R Z5526 u114 114),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2742 117),(R (R Z6565 u64 64) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3828,(R Z7566 u64 64),(R u1 Z180 1)⟩,⟨(R u96 Z1216 96),(R (R Z4933 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2207,Z5843,Z2207,Z2207⟩,⟨Z2900,(R Z6805 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4106 u15 15) u79 79),Z7727,(R (R Z462 u14 14) u42 42)⟩,⟨Z1564,(R (R (R Z5051 u15 15) u79 79) u124 124),Z1564,Z1564⟩,⟨(R u106 Z2379 106),(R Z6146 u74 74),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7046 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4364 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z5233,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6362 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3373,(R (R Z7172 u64 64) u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R Z7450 u94 94),(R u65 Z30 65)⟩,⟨Z1114,(R (R Z4684 u114 114) u124 124),Z1114,Z1114⟩,⟨Z2047,(R Z5584 u124 124),Z2047,Z2047⟩,⟨(R u53 Z2759 53),Z6638,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3873,(R Z7622 u64 64),(R Z250 u14 14)⟩,⟨(R u26 Z1289 26),(R (R Z4970 u15 15) u79 79),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2237,(R Z5872 u124 124),Z2237,Z2237⟩,⟨(R u57 Z2922 57),(R Z6884 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4134,(R (R Z7758 u64 64) u94 94),(R u4 Z557 4)⟩,⟨(R u96 Z1650 96),Z5107,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2402,Z6212,Z2402,Z2402⟩,⟨Z3205,(R Z7079 u74 74),Z3205,Z3205⟩⟩,⟨⟨Z922,Z4484,Z922,Z922⟩,⟨(R u53 Z1888 53),(R Z5298 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2649,Z6426,Z2649,Z2649⟩,⟨Z3422,(R Z7214 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3741,Z7475,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,Z4714,Z1137,Z1137⟩,⟨Z2082,Z5703,Z2082,Z2082⟩,⟨(R u53 Z2817 53),Z6682,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3943,(R Z7649 u94 94),(R u4 Z339 4)⟩,⟨Z1358,(R (R Z5000 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u106 Z2279 106),Z6010,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2942 121),Z6944,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4186,Z7791,(R (R Z621 u14 14) u15 15)⟩,⟨Z1706,Z5163,Z1706,Z1706⟩,⟨Z2458,Z6282,Z2458,Z2458⟩,⟨Z3256,(R Z7110 u74 74),Z3256,Z3256⟩⟩,⟨⟨(R u4 Z978 4),Z4507,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,(R Z5430 u91 91),Z1939,Z1939⟩,⟨Z2677,Z6482,Z2677,Z2677⟩,⟨Z3503,(R Z7264 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3784,(R Z7511 u64 64),(R u68 Z161 68)⟩,⟨Z1179,(R (R Z4913 u15 15) u79 79),Z1179,Z1179⟩,⟨(R u106 Z2173 106),Z5819,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2878,(R Z6737 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4074 u15 15) u79 79),(R Z7689 u94 94),(R u68 Z377 68)⟩,⟨Z1472,(R (R Z5035 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2336,Z6086,Z2336,Z2336⟩,⟨(R u57 Z3003 57),(R Z6992 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4250,(R Z7841 u64 64),(R (R u78 Z702 78) u94 94)⟩,⟨(R u103 Z1796 103),(R Z5184 u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2489,Z6326,Z2489,Z2489⟩,⟨(R Z3311 u124 124),(R (R Z7144 u64 64) u74 74),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u68 Z1015 68),Z4620,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1969,(R (R Z5485 u91 91) u124 124),Z1969,Z1969⟩,⟨(R u53 Z2722 53),(R Z6530 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3570,(R Z7352 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R Z7433 u64 64),(R u1 Z16 1)⟩,⟨Z1079,Z4659,Z1079,Z1079⟩,⟨(R u103 Z2023 103),Z5552,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2747 117),Z6584,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3835,Z7576,(R u65 Z206 65)⟩,⟨(R u96 Z1223 96),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2219,(R Z5853 u114 114),Z2219,Z2219⟩,⟨Z2904,(R Z6828 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4111 u15 15) u79 79) u124 124),(R Z7732 u64 64),(R Z515 u15 15)⟩,⟨(R u96 Z1581 96),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u78 Z2383 78),(R Z6158 u74 74),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7053 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4376,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z5255 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6378,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,Z7189,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7455,(R u65 Z34 65)⟩,⟨(R Z1123 u94 94),(R Z4690 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2053 u39 39),Z5678,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2763 53),Z6654,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3877,(R Z7633 u94 94),(R u78 Z268 78)⟩,⟨(R u26 Z1302 26),(R (R Z4974 u15 15) u79 79),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2241,Z5962,Z2241,Z2241⟩,⟨(R u121 Z2930 121),(R Z6899 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4158,(R Z7763 u94 94),(R u4 Z564 4)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5130,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R (R Z2425 u15 15) u39 39),Z6224,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨(R Z3209 u94 94),(R Z7087 u74 74),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z940,(R Z4490 u114 114),Z940,Z940⟩,⟨(R u117 Z1907 117),(R Z5302 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2662,Z6442,Z2662,Z2662⟩,⟨Z3428,(R Z7226 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3756,Z7479,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1155,(R Z4724 u124 124),Z1155,Z1155⟩,⟨(R u57 Z2100 57),Z5791,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2834 117),(R Z6698 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4052 u15 15) u79 79),(R Z7659 u64 64),(R u4 Z346 4)⟩,⟨Z1394,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1394,Z1394⟩,⟨Z2299,(R Z6026 u64 64),Z2299,Z2299⟩,⟨Z2946,(R Z6958 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z632 78),Z4218,(R Z7807 u64 64),(R u78 Z632 78)⟩,⟨(R Z1736 u42 42),Z5168,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2465,Z6294,Z2465,Z2465⟩,⟨Z3260,(R Z7119 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u4 Z986 4),Z4590,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1948,(R Z5450 u91 91),Z1948,Z1948⟩,⟨Z2681,(R Z6493 u94 94),Z2681,Z2681⟩,⟨Z3531,Z7287,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3792,Z7520,(R u68 Z165 68)⟩,⟨Z1183,(R (R Z4917 u15 15) u79 79),Z1183,Z1183⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z5826 u114 114),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R Z2884 u64 64),(R Z6746 u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4087 u15 15) u79 79),Z7699,(R u1 Z389 1)⟩,⟨Z1490,(R (R (R Z5039 u15 15) u79 79) u124 124),Z1490,Z1490⟩,⟨Z2346,(R Z6102 u74 74),Z2346,Z2346⟩,⟨(R u57 Z3013 57),Z7018,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4324 u91 91),(R Z7847 u64 64),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1805,Z5189,Z1805,Z1805⟩,⟨Z2494,Z6334,Z2494,Z2494⟩,⟨Z3327,(R (R Z7151 u64 64) u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4628 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,(R Z5492 u91 91),Z1974,Z1974⟩,⟨(R u53 Z2727 53),(R Z6538 u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3585,Z7400,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7439,(R u65 Z21 65)⟩,⟨Z1093,Z4671,Z1093,Z1093⟩,⟨(R u103 Z2027 103),(R Z5563 u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2751 117),(R Z6598 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3854,Z7584,(R u65 Z213 65)⟩,⟨Z1235,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1235,Z1235⟩,⟨Z2223,(R Z5859 u114 114),Z2223,Z2223⟩,⟨Z2908,(R Z6838 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4115 u15 15) u79 79),(R Z7738 u94 94),(R Z543 u91 91)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5064,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6174,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨Z3175,(R Z7069 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u26 Z879 26),(R Z4398 u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u68 Z1860 68),Z5280,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2585,(R Z6398 u64 64),Z2585,Z2585⟩,⟨Z3388,Z7194,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,Z7459,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1127 u94 94),(R Z4698 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2058 103),Z5691,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2787 117),Z6664,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z281,Z3881,Z7641,Z281⟩,⟨(R u26 Z1312 26),(R (R Z4978 u15 15) u79 79),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2259,Z5978,Z2259,Z2259⟩,⟨(R u121 Z2934 121),Z6915,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4167 u114 114),(R (R Z7767 u64 64) u94 94),(R u68 Z581 68)⟩,⟨(R u1 Z1663 1),(R Z5135 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2435 103),Z6250,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3234 u64 64),(R Z7093 u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z964 u91 91),Z4498,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1914 117),Z5306,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2667,(R Z6453 u94 94),Z2667,Z2667⟩,⟨Z3469,Z7242,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3762,(R Z7485 u64 64),(R u4 Z152 4)⟩,⟨Z1161,(R Z4728 u124 124),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5805 u114 114),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6708 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4062 u15 15) u79 79) u91 91),(R Z7672 u64 64),(R u4 Z353 4)⟩,⟨(R u26 Z1409 26),(R (R Z5027 u15 15) u79 79),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2313,Z6046,Z2313,Z2313⟩,⟨(R u57 Z2951 57),Z6974,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4226,(R Z7829 u64 64),(R Z651 u79 79)⟩,⟨(R u106 Z1749 106),(R Z5172 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2475 u64 64),Z6306,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u96 Z3294 96),(R (R Z7127 u64 64) u74 74),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4600 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,(R Z5473 u91 91),Z1957,Z1957⟩,⟨Z2690,Z6510,Z2690,Z2690⟩,⟨Z3543,(R Z7292 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R Z7525 u94 94),(R u68 Z169 68)⟩,⟨Z1192,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1192,Z1192⟩,⟨(R u106 (R Z2188 u74 74) 106),Z5834,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨Z2892,(R Z6778 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4092 u15 15) u79 79),(R Z7711 u64 64),(R u1 Z404 1)⟩,⟨(R Z1498 u94 94),(R (R (R Z5043 u15 15) u79 79) u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2351,(R Z6118 u74 74),Z2351,Z2351⟩,⟨(R u121 Z3037 121),Z7029,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4342 u91 91),(R Z7852 u64 64),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1822 4),(R Z5208 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2501,Z6342,Z2501,Z2501⟩,⟨Z3341,(R Z7161 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u53 Z1041 53),Z4636,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2005 103),(R (R Z5497 u91 91) u114 114),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2732 53),(R Z6548 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3594,Z7409,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7417,(R u1 Z8 1)⟩,⟨(R u117 Z1062 117),Z4646,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2011 103),(R (R Z5506 u91 91) u124 124),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2739 117),(R Z6560 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3823,(R Z7538 u64 64),(R u68 Z174 68)⟩,⟨(R u96 Z1210 96),(R (R Z4930 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2196,(R Z5839 u114 114),Z2196,Z2196⟩,⟨Z2897,(R Z6792 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4102 u15 15) u79 79),(R Z7722 u64 64),(R u65 Z430 65)⟩,⟨(R u26 Z1518 26),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z6134 u74 74),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R Z3075 u64 64),(R Z7040 u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4354 u91 91),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1833 4),(R Z5220 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2506,Z6354,Z2506,Z2506⟩,⟨Z3357,(R (R Z7169 u64 64) u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,(R Z7447 u94 94),(R u65 Z27 65)⟩,⟨Z1103,(R Z4678 u114 114),Z1103,Z1103⟩,⟨Z2044,(R (R Z5574 u114 114) u124 124),Z2044,Z2044⟩,⟨(R u53 Z2756 53),(R Z6626 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,Z3862,Z7601,Z228⟩,⟨(R u121 Z1279 121),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R Z5866 u124 124),Z2234,Z2234⟩,⟨(R u57 Z2917 57),Z6876,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4120 u15 15) u79 79),(R Z7755 u94 94),(R u4 Z551 4)⟩,⟨(R u96 Z1641 96),(R Z5095 u91 91),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6194 u94 94),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3182 u64 64),(R Z7074 u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4478,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1871,Z5290,Z1871,Z1871⟩,⟨Z2639,Z6414,Z2639,Z2639⟩,⟨Z3417,Z7204,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z7472,Z88⟩,⟨Z1132,Z4706,Z1132,Z1132⟩,⟨(R u103 Z2066 103),(R Z5697 u114 114),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2807 53),Z6677,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3886,(R Z7646 u94 94),(R Z328 u79 79)⟩,⟨Z1347,(R (R Z4997 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u106 Z2269 106),Z6002,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2939 121),(R Z6936 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z599,(R Z4180 u124 124),Z7787,Z599⟩,⟨(R u65 Z1692 65),Z5160,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6274,Z2454,Z2454⟩,⟨Z3245,(R (R Z7106 u64 64) u74 74),Z3245,Z3245⟩⟩,⟨⟨Z970,(R Z4504 u124 124),Z970,Z970⟩,⟨Z1931,Z5312,Z1931,Z1931⟩,⟨Z2673,Z6472,Z2673,Z2673⟩,⟨Z3495,(R (R Z7256 u64 64) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3780,Z7501,(R u4 Z157 4)⟩,⟨Z1176,(R (R Z4907 u15 15) u79 79),Z1176,Z1176⟩,⟨(R u121 Z2128 121),(R Z5815 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2859,(R Z6731 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4067 u15 15) u79 79),(R Z7686 u64 64),(R u68 Z371 68)⟩,⟨Z1469,(R (R Z5032 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2321,Z6074,Z2321,Z2321⟩,⟨(R u57 Z3000 57),(R Z6982 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R Z4242 u124 124),(R Z7836 u64 64),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨Z1789,(R Z5181 u114 114),Z1789,Z1789⟩,⟨Z2485,Z6318,Z2485,Z2485⟩,⟨(R u96 Z3305 96),(R (R Z7134 u74 74) u94 94),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4612 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,(R Z5479 u91 91),Z1966,Z1966⟩,⟨(R Z2717 u124 124),Z6524,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3563,(R Z7333 u94 94),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R Z7424 u94 94),(R u1 Z13 1)⟩,⟨(R u117 Z1069 117),(R Z4652 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2018 103),(R Z5529 u124 124),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2743 117),(R (R Z6566 u64 64) u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3829,Z7567,(R u1 Z186 1)⟩,⟨(R u96 Z1217 96),(R (R (R Z4934 u15 15) u79 79) u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2210,Z5845,Z2210,Z2210⟩,⟨Z2901,(R Z6817 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z493,(R (R Z4107 u15 15) u79 79),(R Z7729 u64 64),Z493⟩,⟨Z1566,(R (R Z5052 u15 15) u79 79),Z1566,Z1566⟩,⟨(R u106 Z2380 106),(R Z6148 u74 74),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7047 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4366 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),Z5234,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6366,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3375,Z7182,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R (R Z7452 u64 64) u94 94),(R u65 Z31 65)⟩,⟨Z1115,(R Z4686 u114 114),Z1115,Z1115⟩,⟨Z2050,(R Z5585 u124 124),Z2050,Z2050⟩,⟨(R u53 Z2760 53),Z6642,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3874,(R Z7626 u64 64),(R Z254 u14 14)⟩,⟨(R u26 Z1290 26),(R (R Z4971 u15 15) u79 79),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2238,(R Z5914 u94 94),Z2238,Z2238⟩,⟨(R u57 Z2926 57),(R Z6886 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4142,(R Z7759 u94 94),(R u4 Z560 4)⟩,⟨(R u96 Z1651 96),Z5108,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2404,Z6214,Z2404,Z2404⟩,⟨(R Z3206 u94 94),(R Z7080 u74 74),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z928,Z4486,Z928,Z928⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5299 u114 114),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2659,Z6434,Z2659,Z2659⟩,⟨Z3424,Z7220,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3743,Z7476,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1146,Z4716,Z1146,Z1146⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨(R u53 Z2819 53),(R Z6686 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3950 u114 114),(R Z7650 u94 94),(R u4 Z340 4)⟩,⟨Z1363,(R (R Z5001 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u106 Z2281 106),Z6014,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2943 121),(R Z6945 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4194 u91 91),(R Z7793 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1712,Z5164,Z1712,Z1712⟩,⟨Z2459,Z6284,Z2459,Z2459⟩,⟨Z3257,(R Z7115 u74 74),Z3257,Z3257⟩⟩,⟨⟨(R u4 Z980 4),Z4508,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,(R Z5447 u91 91),Z1942,Z1942⟩,⟨Z2678,Z6486,Z2678,Z2678⟩,⟨Z3505,(R Z7277 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R Z7512 u94 94),(R u68 Z162 68)⟩,⟨Z1180,(R (R Z4914 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u106 Z2174 106),Z5821,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2880 u64 64),(R (R Z6738 u74 74) u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4075 u15 15) u79 79),(R Z7691 u94 94),(R u68 Z378 68)⟩,⟨Z1473,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1473,Z1473⟩,⟨Z2342,Z6090,Z2342,Z2342⟩,⟨(R u57 Z3010 57),(R Z6995 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z4252,(R Z7842 u64 64),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R u103 Z1797 103),Z5185,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2490,Z6328,Z2490,Z2490⟩,⟨Z3317,(R Z7146 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z1016 68),Z4622,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,(R Z5486 u91 91),Z1971,Z1971⟩,⟨(R u53 Z2724 53),(R Z6534 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3574,(R (R Z7361 u64 64) u94 94),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R Z7434 u94 94),(R u1 Z17 1)⟩,⟨Z1087,Z4665,Z1087,Z1087⟩,⟨(R u103 Z2024 103),Z5557,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2748 117),Z6588,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R Z7577 u64 64),(R u65 Z207 65)⟩,⟨(R u96 Z1226 96),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,(R (R Z5854 u114 114) u124 124),Z2220,Z2220⟩,⟨Z2905,(R Z6829 u94 94),Z2905,Z2905⟩⟩,⟨⟨Z517,(R (R (R Z4112 u15 15) u79 79) u124 124),(R Z7735 u94 94),Z517⟩,⟨(R u96 Z1583 96),(R (R Z5056 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2384 78),(R Z6160 u74 74),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7062 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4386,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),Z5256,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2576,Z6382,Z2576,Z2576⟩,⟨Z3384,Z7190,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3725,Z7456,Z35⟩,⟨(R Z1124 u94 94),(R Z4691 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2054 u39 39),(R Z5681 u114 114),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2781 117),Z6656,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3878,Z7635,(R u78 Z269 78)⟩,⟨(R u26 Z1305 26),(R (R Z4975 u15 15) u79 79),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨(R u121 Z2931 121),(R (R Z6900 u64 64) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4162,(R Z7764 u94 94),(R u4 Z566 4)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5131,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u103 Z2429 103),Z6226,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3211,(R Z7089 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z941,(R Z4492 u114 114),Z941,Z941⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5303,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2663,(R Z6445 u64 64),Z2663,Z2663⟩,⟨Z3430,(R Z7228 u94 94),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3758,Z7480,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1156,(R Z4725 u124 124),Z1156,Z1156⟩,⟨(R u57 Z2102 57),Z5794,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6700 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4054 u15 15) u79 79),Z7661,(R u4 Z347 4)⟩,⟨(R u26 Z1398 26),(R (R Z5024 u15 15) u79 79),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2302,(R Z6030 u74 74),Z2302,Z2302⟩,⟨(R u57 Z2947 57),Z6967,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4220,(R Z7817 u64 64),(R u78 Z633 78)⟩,⟨(R Z1738 u42 42),(R Z5169 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2467,Z6298,Z2467,Z2467⟩,⟨Z3261,(R Z7122 u74 74),Z3261,Z3261⟩⟩,⟨⟨(R u4 Z987 4),Z4592,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1950,(R (R Z5451 u91 91) u124 124),Z1950,Z1950⟩,⟨Z2683,(R Z6494 u94 94),Z2683,Z2683⟩,⟨Z3534,(R Z7289 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3793,(R Z7521 u64 64),(R u68 Z166 68)⟩,⟨Z1185,(R (R (R Z4918 u15 15) u79 79) u124 124),Z1185,Z1185⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z5829 u124 124),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R Z2885 u64 64),(R (R Z6747 u64 64) u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4088 u15 15) u79 79),Z7701,(R u1 Z392 1)⟩,⟨(R Z1495 u94 94),(R (R Z5040 u15 15) u79 79),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2347,(R Z6110 u74 74),Z2347,Z2347⟩,⟨(R u57 Z3014 57),(R Z7021 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4334 u91 91),(R Z7848 u64 64),(R (R Z780 u14 14) u15 15)⟩,⟨(R u103 Z1808 103),(R Z5190 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2497,Z6336,Z2497,Z2497⟩,⟨Z3331,(R Z7156 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u53 Z1032 53),Z4630,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,(R Z5493 u91 91),Z1975,Z1975⟩,⟨(R u53 Z2728 53),(R Z6541 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3589,(R Z7401 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7441,(R u65 Z22 65)⟩,⟨Z1095,Z4672,Z1095,Z1095⟩,⟨(R u103 Z2028 103),Z5564,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2752 117),(R Z6600 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3858,Z7586,(R u65 Z214 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2224,(R (R Z5860 u114 114) u124 124),Z2224,Z2224⟩,⟨Z2909,(R (R Z6847 u64 64) u94 94),Z2909,Z2909⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4116 u15 15) u79 79),(R (R Z7740 u64 64) u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1637 96),Z5069,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u78 Z2389 78),Z6176,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3178,(R Z7070 u74 74),Z3178,Z3178⟩⟩,⟨⟨(R u26 Z882 26),Z4406,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1862 68),Z5283,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2613,Z6402,Z2613,Z2613⟩,⟨Z3390,Z7196,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3730,(R Z7460 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1128 u94 94),(R Z4700 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2059 103),(R Z5693 u114 114),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2788 117),Z6666,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3882,(R Z7642 u64 64),(R (R Z303 u15 15) u39 39)⟩,⟨(R u26 Z1313 26),(R (R Z4993 u15 15) u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2261,Z5982,Z2261,Z2261⟩,⟨(R u121 Z2935 121),(R Z6916 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4170,(R (R Z7768 u64 64) u94 94),(R u68 Z589 68)⟩,⟨(R u1 Z1668 1),Z5136,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u103 Z2438 103),(R Z6253 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3235 u64 64),(R (R Z7094 u64 64) u74 74),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z966,Z4500,Z966,Z966⟩,⟨(R u117 Z1917 117),Z5308,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2668,(R Z6454 u94 94),Z2668,Z2668⟩,⟨Z3470,Z7243,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3763,Z7486,(R u4 Z153 4)⟩,⟨Z1162,Z4730,Z1162,Z1162⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5807,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2845 117),(R Z6710 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4063 u15 15) u79 79) u91 91),Z7676,(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),(R (R Z5028 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2316,Z6050,Z2316,Z2316⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6976,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4230 u114 114),(R Z7831 u64 64),(R u78 Z680 78)⟩,⟨(R Z1761 u114 114),Z5174,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2477 u64 64),Z6308,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3298,(R (R Z7128 u74 74) u94 94),Z3298,Z3298⟩⟩,⟨⟨(R u68 Z1002 68),Z4604,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1961,(R Z5474 u91 91),Z1961,Z1961⟩,⟨(R (R Z2713 u114 114) u124 124),Z6512,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3545,(R Z7306 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3800,(R Z7527 u94 94),(R u68 Z170 68)⟩,⟨(R Z1203 u32 32),(R (R Z4923 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,(R Z5835 u124 124),Z2189,Z2189⟩,⟨Z2893,Z6779,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4094 u15 15) u79 79),(R Z7717 u64 64),(R u1 Z405 1)⟩,⟨Z1499,(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),Z1499,Z1499⟩,⟨Z2356,(R Z6122 u74 74),Z2356,Z2356⟩,⟨(R u121 Z3039 121),(R Z7030 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4343 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1825 4),(R Z5213 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2502,Z6344,Z2502,Z2502⟩,⟨Z3351,(R (R Z7162 u64 64) u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u53 Z1043 53),(R Z4638 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2007 103),(R (R Z5498 u91 91) u114 114),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2735 53),(R Z6549 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3595,(R Z7410 u64 64),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33621 ok33621)
