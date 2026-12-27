import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s21894 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 113258757996602) (lf 155653) (lf 155653)) (node (lf 15637881001) (lf 8855355988668131672116) (lf 15637881001) (lf 15637881001)) (node (lf 122609976631495) (lf 1022435875017654328) (lf 122609976631495) (lf 122609976631495)) (lf 13872496543863466033208)) (node (node (lf 1138699) (lf 138547525828732) (lf 1138699) (lf 1138699)) (node (lf 1414162721943142426) (lf 112158642372666) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8302034753247350751392) (lf 7674674275065304383502) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457327)) (node (node (lf 10182836931263069331460) (lf 1008919572671741980) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 14027399365) (lf 1135032458879664228) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 91270471270436) (lf 909355) (lf 909355)) (lf 3359083)) (node (node (lf 1826971) (lf 112158642372652) (lf 1826971) (lf 1826971)) (node (lf 62127843418129) (lf 124809469149206) (lf 62127843418129) (lf 62127843418129)) (lf 1085498367919390896) (lf 138546786828293))) (node (node (node (lf 1335431) (lf 1026932871938015237) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 9150620987438333214772) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 16845946950) (lf 66526963769369) (lf 66526963769369)) (lf 2072701)) (node (node (lf 112709673787531) (lf 3624255516) (lf 112709673787531) (lf 112709673787531)) (node (lf 1597507) (lf 1117015860944044090) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 101165002326036) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195205)) (node (node (lf 5972893719) (lf 1117015860944044060) (lf 5972893719) (lf 5972893719)) (node (lf 12249124497688531386436) (lf 1022431474018287628) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056363) (lf 14765391920) (lf 2056363) (lf 2056363)) (lf 3375481)) (node (node (lf 1335331) (lf 1135039055815114796) (lf 1335331) (lf 1335331)) (node (lf 132506252353741) (lf 1022408385615937568) (lf 132506252353741) (lf 132506252353741)) (lf 2056439) (lf 117656804573228))) (node (node (node (lf 1613957) (lf 1035945571099918422) (lf 1613957) (lf 1613957)) (node (lf 3825639461) (lf 963882476215304246) (lf 3825639461) (lf 3825639461)) (node (lf 136904298930329) (lf 1818723) (lf 136904298930329) (lf 136904298930329)) (lf 3211529)) (node (node (lf 2214731789) (lf 1116991671687872540) (lf 2214731789) (lf 2214731789)) (node (lf 1630279) (lf 138546921832506) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 90170288537626) (lf 66527500755045) (lf 66527500755045)) (lf 3244369)) (node (node (lf 14564139161) (lf 136347898544156) (lf 14564139161) (lf 14564139161)) (node (lf 8707854109071898083468) (lf 1022418280012775438) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484325) (lf 14765572166) (lf 16980484325) (lf 16980484325)) (lf 3441023)) (node (node (lf 1026919682161262724) (lf 131948912001070) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 16845635616) (lf 1728707) (lf 1728707)) (lf 8389566517) (lf 117656804573230))) (node (node (node (lf 1106053) (lf 1135032459483644004) (lf 1106053) (lf 1106053)) (node (lf 1515577) (lf 1117019159478976566) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 114358605185036) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 1204243) (lf 125351036928028) (lf 1204243) (lf 1204243)) (node (lf 8486466157489704943750) (lf 1035941172449427534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 101165807632416) (lf 132506789388489) (lf 132506789388489)) (lf 3318163)) (node (node (lf 1946329101) (lf 131948911968300) (lf 1946329101) (lf 1946329101)) (node (lf 8191291231262545068174) (lf 1022435872601735188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16040911055) (lf 8925954076)) (node (node (lf 7046766631) (lf 1008905279020384308) (lf 7046766631) (lf 7046766631)) (node (lf 990910679371776148) (lf 1022435873809694758) (lf 990910679371776148) (lf 990910679371776148)) (lf 8121147447) (lf 9060171830)))) (node (node (node (node (lf 155659) (lf 125353386082362) (lf 155659) (lf 155659)) (node (lf 3154468899) (lf 9150548929844295155764) (lf 3154468899) (lf 3154468899)) (node (lf 135804116066455) (lf 16845832248) (lf 135804116066455) (lf 135804116066455)) (lf 136905775325369)) (node (node (lf 2885902347) (lf 3892674588) (lf 2885902347) (lf 2885902347)) (node (lf 3959791645) (lf 1080977167783411770) (lf 3959791645) (lf 3959791645)) (node (lf 1013430876934635680) (lf 114358739402766) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3522871)) (node (node (lf 1237015) (lf 1117005965339246620) (lf 1237015) (lf 1237015)) (node (lf 15638077641) (lf 1135033558391292006) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 999913477626265638) (lf 1958125) (lf 1958125)) (lf 3506539)) (node (node (lf 999887088542466190) (lf 117656200593452) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 101553901350691461298454544) (lf 1022405086678351898) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 958563) (lf 8455946245))) (node (node (node (lf 1597579) (lf 112158642372615) (lf 1597579) (lf 1597579)) (node (lf 11216124826914795094032) (lf 9298239976024551850036) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272279) (lf 1044959922079203408) (lf 15101272279) (lf 15101272279)) (lf 139105000128732)) (node (node (lf 112159850864772) (lf 131948911902748) (lf 112159850864772) (lf 112159850864772)) (node (lf 13624729795) (lf 1080989262411497530) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 14899380244) (lf 57731273252903) (lf 57731273252903)) (lf 3211591)) (node (node (lf 3825475609) (lf 1080989262411497500) (lf 3825475609) (lf 3825475609)) (node (lf 121509793849485) (lf 138003608600588) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533805) (lf 114361557975096) (lf 8389533805) (lf 8389533805)) (lf 3473785)) (node (node (lf 12013838499) (lf 138546921832492) (lf 12013838499) (lf 12013838499)) (node (lf 132506252353681) (lf 1022418281220735008) (lf 132506252353681) (lf 132506252353681)) (lf 2056419) (lf 131950321729580))) (node (node (node (lf 581639) (lf 1135024762902249558) (lf 581639) (lf 581639)) (node (lf 101716973740197) (lf 1008919572671742006) (lf 101716973740197) (lf 101716973740197)) (node (lf 23220338714) (lf 78074720927756) (lf 23220338714) (lf 23220338714)) (lf 3326217)) (node (node (lf 5436088337) (lf 112155286749212) (lf 5436088337) (lf 5436088337)) (node (lf 98531217785703672605851654) (lf 963882478899740748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 118757591285786) (lf 66528037642341) (lf 66528037642341)) (lf 3473751)) (node (node (lf 3959644171) (lf 8456093740) (lf 3959644171) (lf 3959644171)) (node (lf 12322920481182758551622) (lf 124809334865934) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584211047) (lf 14765654096) (lf 7584211047) (lf 7584211047)) (lf 9060139013)) (node (node (lf 30239724199971) (lf 112158642372654) (lf 30239724199971) (lf 30239724199971)) (node (lf 14832836819) (lf 1022425978070679588) (lf 14832836819) (lf 14832836819)) (lf 2040053) (lf 138547525812270))) (node (node (node (lf 1646727) (lf 1117019159478976519) (lf 1646727) (lf 1646727)) (node (lf 11511025036863824265240) (lf 131949851967542) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 193520556703776) (lf 127552744914956) (lf 193520556703776) (lf 193520556703776)) (lf 3293463)) (node (node (lf 10134659219) (lf 138546787074076) (lf 10134659219) (lf 10134659219)) (node (lf 5973286983) (lf 1135020364251758670) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803241) (lf 7674737335355692335136) (lf 136905372803241) (lf 136905372803241)) (lf 3490145)) (node (node (lf 14966595739) (lf 113254932627500) (lf 14966595739) (lf 14966595739)) (node (lf 8781650092016033906830) (lf 1044959918052671508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13577312605488510992464) (lf 113258757996572)) (node (node (lf 3825606697) (lf 918833285130829876) (lf 3825606697) (lf 3825606697)) (node (lf 1098999269854576788) (lf 16845684774) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 7986798679) (lf 123154362794038)))) (node (node (node (node (lf 548883) (lf 131950455947322) (lf 548883) (lf 548883)) (node (lf 3288703013) (lf 9298167918430513791028) (lf 3288703013) (lf 3288703013)) (node (lf 9076770979996205891734) (lf 1044959921273897028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136904835801273)) (node (node (lf 13624254603) (lf 123151745122332) (lf 13624254603) (lf 13624254603)) (node (lf 8389042221) (lf 1008923970718318650) (lf 8389042221) (lf 8389042221)) (node (lf 1892579) (lf 14899331086) (lf 1892579) (lf 1892579)) (lf 3309881)) (node (node (lf 10256777044238889312262) (lf 1035945568885194780) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 647243) (lf 1022398488668962828) (lf 647243) (lf 647243)) (node (lf 1941675) (lf 14899527718) (lf 1941675) (lf 1941675)) (lf 3441009)) (node (node (lf 1297089471455625232) (lf 1135030259721961516) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 114912858316945) (lf 1022435873004388378) (lf 114912858316945) (lf 114912858316945)) (lf 811091) (lf 8925855788))) (node (node (node (lf 7158066364012550996100) (lf 1080977169192976462) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 112155286782006) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509721) (lf 124809469689944) (lf 123709622509721) (lf 123709622509721)) (lf 25636626550)) (node (node (lf 13892722831) (lf 98959670804508) (lf 13892722831) (lf 13892722831)) (node (lf 11953832472922519257092) (lf 1117019159478976570) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 101165136543766) (lf 135805189808295) (lf 135805189808295)) (lf 3375437)) (node (node (lf 10805780631) (lf 1080990361923141660) (lf 10805780631) (lf 10805780631)) (node (lf 121510062301325) (lf 1022398488803180558) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 1044957171689521208) (lf 7315693645) (lf 7315693645)) (lf 3391869)) (node (node (lf 8338730055520019054755) (lf 131948911968302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8855446076609906966672) (lf 1022431475360464928) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1859763) (lf 8926511148))) (node (node (node (lf 1630343) (lf 1135030260326170720) (lf 1630343) (lf 1630343)) (node (lf 1098979476296319140) (lf 1117010363385823286) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16980386013) (lf 7674539165976971395084) (lf 16980386013) (lf 16980386013)) (lf 3162383)) (node (node (lf 14026940559) (lf 131948911968284) (lf 14026940559) (lf 14026940559)) (node (lf 127008023060679) (lf 8855473095452583051340) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 127553684439066) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3277145)) (node (node (lf 18143888236557) (lf 1026919677798285356) (lf 18143888236557) (lf 18143888236557)) (node (lf 114912858300559) (lf 16845488142) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735143) (lf 14899937368) (lf 8523735143) (lf 8523735143)) (lf 2953019399)) (node (node (lf 1035920284480454790) (lf 125352782102574) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14832836757) (lf 124809469263908) (lf 14832836757) (lf 14832836757)) (lf 16980549813) (lf 1026919680013271092))) (node (node (node (lf 1646725) (lf 1135039056553410672) (lf 1646725) (lf 1646725)) (node (lf 12416622761) (lf 927853678659469370) (lf 12416622761) (lf 12416622761)) (node (lf 123710025179345) (lf 7674566188674247294990) (lf 123710025179345) (lf 123710025179345)) (lf 3178785)) (node (node (lf 10403111059) (lf 1008918473160097820) (lf 10403111059) (lf 10403111059)) (node (lf 7047028805) (lf 1135024762298269782) (lf 7047028805) (lf 7047028805)) (node (lf 9150634525732254580904) (lf 114359947362336) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424613)) (node (node (lf 1319055) (lf 126450682773548) (lf 1319055) (lf 1319055)) (node (lf 53331750412361) (lf 1130491477466808342) (lf 53331750412361) (lf 53331750412361)) (lf 132507192074417) (lf 125351036682245)) (node (node (lf 11879653543) (lf 1026919677798334516) (lf 11879653543) (lf 11879653543)) (node (lf 47834326425623) (lf 124809469362224) (lf 47834326425623) (lf 47834326425623)) (lf 16712130775) (lf 131950321729590)))) (node (node (node (node (lf 1335429) (lf 138547525812282) (lf 1335429) (lf 1335429)) (node (lf 26941189349391) (lf 9150611980239078457396) (lf 26941189349391) (lf 26941189349391)) (node (lf 53332287348809) (lf 1022435875957178438) (lf 53332287348809) (lf 53332287348809)) (lf 9187586568371679461560)) (node (node (lf 7453250302387237781643) (lf 136347495268380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515681) (lf 117656200593466) (lf 1515681) (lf 1515681)) (node (lf 57731139018789) (lf 8560027921910960783380) (lf 57731139018789) (lf 57731139018789)) (lf 3522875)) (node (node (lf 1253401) (lf 117656200593436) (lf 1253401) (lf 1253401)) (node (lf 13893198019) (lf 1022407284762116108) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 108863462883376) (lf 1958059) (lf 1958059)) (lf 3391859)) (node (node (lf 15100813457) (lf 1080990361923141676) (lf 15100813457) (lf 15100813457)) (node (lf 123709085573265) (lf 1044959918455324698) (lf 123709085573265) (lf 123709085573265)) (lf 2056437) (lf 9060171820))) (node (node (node (lf 565253) (lf 1135020364855738446) (lf 565253) (lf 565253)) (node (lf 12148170899) (lf 126450682773558) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 127558584336488) (lf 15101272217) (lf 15101272217)) (lf 3416479)) (node (node (lf 1140973581) (lf 963869282075574300) (lf 1140973581) (lf 1140973581)) (node (lf 125907840311491) (lf 1135039055815114810) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 14765178902) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359055)) (node (node (lf 12416393365) (lf 1117024657037197340) (lf 12416393365) (lf 12416393365)) (node (lf 8117504253868195217548) (lf 1130491476929937422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 127556503011396) (lf 7315497005) (lf 7315497005)) (lf 3506557)) (node (node (lf 125906229436579) (lf 117653516009518) (lf 125906229436579) (lf 125906229436579)) (node (lf 712787) (lf 124809469231136) (lf 712787) (lf 712787)) (lf 8389599349) (lf 9060139054))) (node (node (node (lf 204817) (lf 1080989263955099748) (lf 204817) (lf 204817)) (node (lf 1098979476296204436) (lf 1135030259721961526) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101321431) (lf 87970325725196) (lf 15101321431) (lf 15101321431)) (lf 3293455)) (node (node (lf 11879587985) (lf 112155286781980) (lf 11879587985) (lf 11879587985)) (node (lf 7896134315035445444742) (lf 9298276018015710412876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 6494001599448057430048) (lf 132506789404873) (lf 132506789404873)) (lf 3440987)) (node (node (lf 1946378253) (lf 98964502642732) (lf 1946378253) (lf 1946378253)) (node (lf 122609573945487) (lf 1022407285298987028) (lf 122609573945487) (lf 122609573945487)) (lf 8523735087) (lf 98964972404764)) (node (node (lf 1384489) (lf 1135043453861691438) (lf 1384489) (lf 1384489)) (node (lf 16443482309) (lf 1022418281623388198) (lf 16443482309) (lf 16443482309)) (lf 2023543) (lf 1116991671687872519))) (node (node (node (lf 1384601) (lf 1135043454599921784) (lf 1384601) (lf 1384601)) (node (lf 136901614280857) (lf 1035940071326974010) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709890961569) (lf 7305658328797149446158) (lf 123709890961569) (lf 123709890961569)) (lf 3195173)) (node (node (lf 14161240211) (lf 1117004865827602460) (lf 14161240211) (lf 14161240211)) (node (lf 13490512069) (lf 1135030259856408672) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 14899478560) (lf 893003) (lf 893003)) (lf 3424615)) (node (node (lf 1269911) (lf 8456192044) (lf 1269911) (lf 1269911)) (node (lf 62127843434513) (lf 1022425977131155478) (lf 62127843434513) (lf 62127843434513)) (lf 132506789224625) (lf 131950321729564)) (node (node (lf 12416524453) (lf 1135006070465839156) (lf 12416524453) (lf 12416524453)) (node (lf 122610110881991) (lf 16845766704) (lf 122610110881991) (lf 122610110881991)) (lf 66528306077785) (lf 8926511158))))) (node (node (node (node (node (lf 548869) (lf 117656804573242) (lf 548869) (lf 548869)) (node (lf 8560118009301034123428) (lf 8265069185507607035956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118211661586583) (lf 124809469427768) (lf 118211661586583) (lf 118211661586583)) (lf 13872496543862660726840)) (node (node (lf 1006739467) (lf 3087368220) (lf 1006739467) (lf 1006739467)) (node (lf 3959857197) (lf 963883575726948410) (lf 3959857197) (lf 3959857197)) (node (lf 1013431976714764448) (lf 101164599672846) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309873)) (node (node (lf 12147925139) (lf 1026933971449659420) (lf 12147925139) (lf 12147925139)) (node (lf 14564270277) (lf 9298240003512342544486) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 96768029491236) (lf 811083) (lf 811083)) (lf 3391851)) (node (node (lf 14966513807) (lf 1135020364117164076) (lf 14966513807) (lf 14966513807)) (node (lf 62128917192777) (lf 1044959918186889238) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367650955440) (lf 138547391594524))) (node (node (node (lf 1597575) (lf 1135019265209892940) (lf 1597575) (lf 1597575)) (node (lf 62125695688749) (lf 9298194940028278063156) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691792317210438467608) (lf 1022435876628267088) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 208915598835820)) (node (node (lf 79174300680324) (lf 3892690972) (lf 79174300680324) (lf 79174300680324)) (node (lf 4765294659) (lf 1135030259721961530) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 107762072190996) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260741)) (node (node (lf 2214797333) (lf 1135030259721961500) (lf 2214797333) (lf 2214797333)) (node (lf 12249124497688531386380) (lf 1022435872064864268) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224444023323630321834) (lf 14899609648) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408249)) (node (node (lf 2617548835) (lf 131949851967532) (lf 2617548835) (lf 2617548835)) (node (lf 123709085556881) (lf 1130494776672829472) (lf 123709085556881) (lf 123709085556881)) (lf 2023651) (lf 123154362794028))) (node (node (node (lf 122887) (lf 1080981567373705302) (lf 122887) (lf 122887)) (node (lf 3825639445) (lf 1080976068271767606) (lf 3825639445) (lf 3825639445)) (node (lf 9150593986187843141784) (lf 1859806) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3227913)) (node (node (lf 3288473613) (lf 1135006070465789980) (lf 3288473613) (lf 3288473613)) (node (lf 47834058006599) (lf 927853681880711244) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 96767358402586) (lf 66528037642343) (lf 66528037642343)) (lf 3260753)) (node (node (lf 7969822190145161576596) (lf 138546921832476) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1695823) (lf 1022425976594284558) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 14899789894) (lf 15906676941) (lf 15906676941)) (lf 3473791)) (node (node (lf 1026919682362613892) (lf 136347495383086) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1728659) (lf 1022408385884373028) (lf 1728659) (lf 1728659)) (lf 7852564533) (lf 125353251864622))) (node (node (node (lf 1187975) (lf 125353252077668) (lf 1187975) (lf 1187975)) (node (lf 66524279136309) (lf 1135033558256894006) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287299617) (lf 118756651761676) (lf 53332287299617) (lf 53332287299617)) (lf 3162391)) (node (node (lf 1543675923) (lf 126450682773532) (lf 1543675923) (lf 1543675923)) (node (lf 1646665) (lf 9298239990318203011150) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 7674728328156437577760) (lf 132506789388457) (lf 132506789388457)) (lf 3375457)) (node (node (lf 10805797015) (lf 138546787041324) (lf 10805797015) (lf 10805797015)) (node (lf 8781587041621250719886) (lf 124809334915092) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1974385) (lf 9060171804)) (node (node (lf 3288670245) (lf 1035926877187260468) (lf 3288670245) (lf 3288670245)) (node (lf 1098999269854691476) (lf 124809469280294) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 8523800679) (lf 112159246352438)))) (node (node (node (node (lf 286731) (lf 126452763508794) (lf 286731) (lf 286731)) (node (lf 3959808043) (lf 9298122882434240004148) (lf 3959808043) (lf 3959808043)) (node (lf 9076798002144061571270) (lf 1022425980218163268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641238745)) (node (node (lf 9597722763) (lf 112155286667292) (lf 9597722763) (lf 9597722763)) (node (lf 8389091373) (lf 1117005965339246650) (lf 8389091373) (lf 8389091373)) (node (lf 827491) (lf 118756785979406) (lf 827491) (lf 827491)) (lf 3211577)) (node (node (lf 10256632912558071889926) (lf 1135020364117164060) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 15638143177) (lf 1135039055949430896) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 114360350015526) (lf 1941731) (lf 1941731)) (lf 3285391)) (node (node (lf 1318945) (lf 1026943867054456876) (lf 1318945) (lf 1318945)) (node (lf 101553901350691461164236816) (lf 1022418280818081818) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 958547) (lf 8926511132))) (node (node (node (lf 1335443) (lf 963883579015348302) (lf 1335443) (lf 1335443)) (node (lf 16174686377) (lf 1080962875072053300) (lf 16174686377) (lf 16174686377)) (node (lf 16711885015) (lf 15235416144) (lf 16711885015) (lf 16711885015)) (lf 139105000063196)) (node (node (lf 1171471) (lf 136347495284764) (lf 1171471) (lf 1171471)) (node (lf 8338874188302428700867) (lf 1135032458745249850) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 7969714098252183502870) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227975)) (node (node (lf 5972959257) (lf 1117018059967332380) (lf 5972959257) (lf 5972959257)) (node (lf 121510062301381) (lf 1044959917515800588) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 118759604551736) (lf 7584194637) (lf 7584194637)) (lf 3187075)) (node (node (lf 11476983971) (lf 1080962874132037678) (lf 11476983971) (lf 11476983971)) (node (lf 8855446076609906966728) (lf 1130504672277626912) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2056403) (lf 136348368306220))) (node (node (node (lf 1171591) (lf 1026943867054456837) (lf 1171591) (lf 1171591)) (node (lf 101716973740181) (lf 1135020364117164086) (lf 101716973740181) (lf 101716973740181)) (node (lf 23220273178) (lf 5682263784414951669772) (lf 23220273178) (lf 23220273178)) (lf 3195149)) (node (node (lf 5436219409) (lf 113254932594716) (lf 5436219409) (lf 5436219409)) (node (lf 98531217821732469624815622) (lf 1008918475173527628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 122060555894810) (lf 66528037642313) (lf 66528037642313)) (lf 3178841)) (node (node (lf 10404224881745549475850) (lf 98959939239980) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12322920481182758551566) (lf 124809469083662) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523751535) (lf 14899871824) (lf 8523751535) (lf 8523751535)) (lf 136348368306183)) (node (node (lf 56628540203047) (lf 1135020364117164078) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564352197) (lf 1022431475628900388) (lf 14564352197) (lf 14564352197)) (lf 16712114357) (lf 9060728878))) (node (node (node (lf 1187973) (lf 1135033558861054054) (lf 1187973) (lf 1187973)) (node (lf 94300641405253634983526424) (lf 1135043453861691446) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123710025212121) (lf 81373390077966) (lf 123710025212121) (lf 123710025212121)) (lf 3326231)) (node (node (lf 10403094675) (lf 8456192028) (lf 10403094675) (lf 10403094675)) (node (lf 7047028807) (lf 8486529212276024311894) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063176) (lf 7969885240535582031904) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3514795)) (node (node (lf 10805764239) (lf 117653516009516) (lf 10805764239) (lf 10805764239)) (node (lf 1712209) (lf 15234924564) (lf 1712209) (lf 1712209)) (lf 13577312605488510992432) (lf 117656804573212)) (node (node (lf 7046832169) (lf 927840484519788596) (lf 7046832169) (lf 7046832169)) (node (lf 1761367) (lf 1022425978875985968) (lf 1761367) (lf 1761367)) (lf 7986798647) (lf 125353251864630)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348368306234) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 1008905281033994292) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061472918) (lf 15235317828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1121531563521933528)) (node (node (lf 10403045515) (lf 125351036813340) (lf 10403045515) (lf 10403045515)) (node (lf 8389042205) (lf 1035945568885194810) (lf 8389042205) (lf 8389042205)) (node (lf 1859779) (lf 127552879132686) (lf 1859779) (lf 1859779)) (lf 3391803)) (node (node (lf 14429659287) (lf 1080981565829988380) (lf 14429659287) (lf 14429659287)) (node (lf 13893214411) (lf 1022399588180606988) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 101166881374256) (lf 1958115) (lf 1958115)) (lf 3457393)) (node (node (lf 10625756950164750401552) (lf 123153758814252) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 123709085573321) (lf 124809334964250) (lf 123709085573321) (lf 123709085573321)) (lf 679987) (lf 98964972404780))) (node (node (node (lf 106501) (lf 1080977169327194190) (lf 106501) (lf 106501)) (node (lf 3959857203) (lf 113254932627510) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043033) (lf 1044959922616074328) (lf 136903762043033) (lf 136903762043033)) (lf 25636626542)) (node (node (lf 13892706443) (lf 98959939239964) (lf 13892706443) (lf 13892706443)) (node (lf 97926681079912863791333380) (lf 1135033558256894010) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 999913476552523798) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391821)) (node (node (lf 12416393367) (lf 1117019159478976540) (lf 12416393367) (lf 12416393367)) (node (lf 121509793800333) (lf 1022399588314824718) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 14899675192) (lf 7315693613) (lf 7315693613)) (lf 3416479)) (node (node (lf 55528357437477) (lf 138546787041326) (lf 55528357437477) (lf 55528357437477)) (node (lf 8855446076609906933904) (lf 1022435873407041568) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1728691) (lf 9060728876))) (node (node (node (lf 204807) (lf 1035953267547095140) (lf 204807) (lf 204807)) (node (lf 1098979476296319124) (lf 1135024762163740726) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353229) (lf 990876589812301836) (lf 16980353229) (lf 16980353229)) (lf 3211535)) (node (node (lf 10805715085) (lf 136347495350300) (lf 10805715085) (lf 10805715085)) (node (lf 118211393151171) (lf 9150621000632472748108) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404901) (lf 6125057710773940551712) (lf 132506789404901) (lf 132506789404901)) (lf 3342681)) (node (node (lf 2214830107) (lf 1080962874132037676) (lf 2214830107) (lf 2214830107)) (node (lf 122609573945543) (lf 1022399588717477908) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449927759) (lf 1818844) (lf 7449927759) (lf 7449927759)) (lf 9060057116)) (node (node (lf 1035920284480454790) (lf 1080990361923141678) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16443449541) (lf 1044959919126413348) (lf 16443449541) (lf 16443449541)) (lf 2007269) (lf 1026919677798285319))) (node (node (node (lf 1253521) (lf 131950321844336) (lf 1253521) (lf 1253521)) (node (lf 12416622745) (lf 963882476215304250) (lf 12416622745) (lf 12416622745)) (node (lf 123710025179297) (lf 87970459942926) (lf 123710025179297) (lf 123710025179297)) (lf 3211553)) (node (node (lf 12013723795) (lf 1026932871938015260) (lf 12013723795) (lf 12013723795)) (node (lf 5973352521) (lf 1026943868799320160) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579047833768) (lf 118757993938976) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457381)) (node (node (lf 14966595727) (lf 131948912001068) (lf 14966595727) (lf 14966595727)) (node (lf 62127843434569) (lf 1022407285433204758) (lf 62127843434569) (lf 62127843434569)) (lf 132507191877809) (lf 125351036682247)) (node (node (lf 12416524455) (lf 1035926877187293236) (lf 12416524455) (lf 12416524455)) (node (lf 12618104419557713788998) (lf 138003608895536) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16577781975) (lf 131950455947318)))) (node (node (node (node (lf 1597573) (lf 8926511162) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 9298185932829023305780) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526963769431) (lf 124809469542470) (lf 66526963769431) (lf 66526963769431)) (lf 1121531562716496056)) (node (node (lf 1155085) (lf 138546786959388) (lf 1155085) (lf 1155085)) (node (lf 1450145) (lf 1026943867054456890) (lf 1450145) (lf 1450145)) (node (lf 107598678076773038304280644) (lf 90169885884436) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3350935)) (node (node (lf 1677910037) (lf 1026943867054456860) (lf 1677910037) (lf 1677910037)) (node (lf 13893197963) (lf 1022408384273760268) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 114361021104176) (lf 1859787) (lf 1859787)) (lf 3424627)) (node (node (lf 1843361) (lf 1135033558256893996) (lf 1843361) (lf 1843361)) (node (lf 132505178595473) (lf 15234973722) (lf 132505178595473) (lf 132505178595473)) (lf 2007267) (lf 112159112134700))) (node (node (node (lf 1155205) (lf 113258758389838) (lf 1155205) (lf 1155205)) (node (lf 98968060313746) (lf 131948912001078) (lf 98968060313746) (lf 98968060313746)) (node (lf 16711885001) (lf 1859804) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 2214731791) (lf 1008905279020367900) (lf 2214731791) (lf 2214731791)) (node (lf 125907840344261) (lf 131949851967546) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 14899396630) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408207)) (node (node (lf 14563877013) (lf 1135039055815114780) (lf 14563877013) (lf 14563877013)) (node (lf 8707800064226900869260) (lf 1022407284896333838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 999913479773749318) (lf 16175177957) (lf 16175177957)) (lf 3359103)) (node (node (lf 810740302977712260) (lf 123151745237038) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 680003) (lf 138003608764448) (lf 680003) (lf 680003)) (lf 8121131109) (lf 8925954094))) (node (node (node (lf 598033) (lf 1117018059967332357) (lf 598033) (lf 598033)) (node (lf 31339772698647) (lf 1035953265466703926) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101321423) (lf 90169349013516) (lf 15101321423) (lf 15101321423)) (lf 3326223)) (node (node (lf 14027071633) (lf 113254932627484) (lf 14027071633) (lf 14027071633)) (node (lf 8486430125394151096454) (lf 1135019264740130892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404841) (lf 91270202834976) (lf 132506789404841) (lf 132506789404841)) (lf 3473755)) (node (node (lf 18143888187405) (lf 3892756524) (lf 18143888187405) (lf 18143888187405)) (node (lf 131405666967695) (lf 1022418280415428628) (lf 131405666967695) (lf 131405666967695)) (lf 7449731119) (lf 98965106622492)) (node (node (lf 2751782949) (lf 138546921832494) (lf 2751782949) (lf 2751782949)) (node (lf 14832672917) (lf 1022424878693253158) (lf 14832672917) (lf 14832672917)) (lf 8523817079) (lf 1135006071070359604))) (node (node (node (lf 1646745) (lf 136348368355448) (lf 1646745) (lf 1646745)) (node (lf 16711622825) (lf 1080976068271767610) (lf 16711622825) (lf 16711622825)) (node (lf 123709890896033) (lf 91268994875406) (lf 123709890896033) (lf 123709890896033)) (lf 3227943)) (node (node (lf 7748434236364146507923) (lf 1135019264605519900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14027399367) (lf 1035953267077333092) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 127554087092256) (lf 892971) (lf 892971)) (lf 3457383)) (node (node (lf 14966546583) (lf 1026932871938015276) (lf 14966546583) (lf 14966546583)) (node (lf 62127843418185) (lf 1022431474689376278) (lf 62127843418185) (lf 62127843418185)) (lf 1085498367919587536) (lf 136348368306204)) (node (node (lf 15637749925) (lf 98964502691892) (lf 15637749925) (lf 15637749925)) (node (lf 135804653084887) (lf 1022424879901212728) (lf 135804653084887) (lf 135804653084887)) (lf 66527500640313) (lf 9060728886))))) (node (node (node (node (node (lf 155655) (lf 123154362794042) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 8855364995867386429492) (lf 3154485291) (lf 3154485291)) (node (lf 135804653068487) (lf 1044959920468590648) (lf 135804653068487) (lf 135804653068487)) (lf 136905775456473)) (node (node (lf 1812045835) (lf 98959536521244) (lf 1812045835) (lf 1812045835)) (node (lf 3959857181) (lf 1008919572671742010) (lf 3959857181) (lf 3959857181)) (node (lf 1013431976714698912) (lf 107761669537806) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424567)) (node (node (lf 12147957909) (lf 1035941170838618140) (lf 12147957909) (lf 12147957909)) (node (lf 15638012101) (lf 1080990362862747750) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 96768163708966) (lf 614443) (lf 614443)) (lf 3441003)) (node (node (lf 1826967) (lf 1117010363385823276) (lf 1826967) (lf 1826967)) (node (lf 62128917192721) (lf 15234940950) (lf 62128917192721) (lf 62128917192721)) (lf 1085497268139327664) (lf 138546786828295))) (node (node (node (lf 1204363) (lf 112158642372613) (lf 1204363) (lf 1204363)) (node (lf 62125695688745) (lf 1035926878798266420) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691900403601495359512) (lf 124809335406672) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1139548161054703836)) (node (node (lf 918813498284261508) (lf 113254932529180) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 5570601027) (lf 123153758814266) (lf 5570601027) (lf 5570601027)) (node (lf 9003074083391570215076) (lf 114359142055956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342661)) (node (node (lf 3825410069) (lf 123153758814236) (lf 3825410069) (lf 3825410069)) (node (lf 121510062301387) (lf 124809334849548) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941613) (lf 127555160834096) (lf 1941613) (lf 1941613)) (lf 3424633)) (node (node (lf 11208532131) (lf 1135043453861691436) (lf 11208532131) (lf 11208532131)) (node (lf 132505178579089) (lf 1022413883174158368) (lf 132505178579089) (lf 132505178579089)) (lf 2023635) (lf 125353251864620))) (node (node (node (lf 188423) (lf 1117010364392734806) (lf 188423) (lf 188423)) (node (lf 31339638464533) (lf 1135019264605519926) (lf 31339638464533) (lf 31339638464533)) (node (lf 5570650139) (lf 2056414) (lf 5570650139) (lf 5570650139)) (lf 3260681)) (node (node (lf 5435957261) (lf 98964502642716) (lf 5435957261) (lf 5435957261)) (node (lf 56630687948871) (lf 9150548943038434689100) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 101165404979226) (lf 62129454243881) (lf 62129454243881)) (lf 3342673)) (node (node (lf 1269787) (lf 3892690988) (lf 1269787) (lf 1269787)) (node (lf 44535523106831) (lf 1022431474152505358) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 999917878491414608) (lf 16980484301) (lf 16980484301)) (lf 3506559)) (node (node (lf 1368103) (lf 138546787074094) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 1022418281489170468) (lf 14430134467) (lf 14430134467)) (lf 16980582645) (lf 136348368306222))) (node (node (node (lf 1253511) (lf 1080990363466727526) (lf 1253511) (lf 1253511)) (node (lf 66524279136297) (lf 126452293746742) (lf 66524279136297) (lf 66524279136297)) (node (lf 193520556769360) (lf 14765096972) (lf 193520556769360) (lf 193520556769360)) (lf 3227927)) (node (node (lf 1812111379) (lf 131948912001052) (lf 1812111379) (lf 1812111379)) (node (lf 4899528773) (lf 1080977168723214414) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899561) (lf 7969876233336327274528) (lf 136904835899561) (lf 136904835899561)) (lf 3408225)) (node (node (lf 10805797007) (lf 8456159276) (lf 10805797007) (lf 10805797007)) (node (lf 8781650092566125297806) (lf 124809469132820) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129722695761) (lf 112155286536199)) (node (node (lf 3825541157) (lf 1135006070465806388) (lf 3825541157) (lf 3825541157)) (node (lf 1098997070428668052) (lf 1044959919260631078) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 8523800663) (lf 113258757996598)))) (node (node (node (node (lf 548875) (lf 126452897726522) (lf 548875) (lf 548875)) (node (lf 3959775243) (lf 963869284760207412) (lf 3959775243) (lf 3959775243)) (node (lf 8191327264458147414166) (lf 1022431477776384068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905641238713)) (node (node (lf 10403029131) (lf 113254932512796) (lf 10403029131) (lf 10403029131)) (node (lf 8389091357) (lf 1135020364117164090) (lf 8389091357) (lf 8389091357)) (node (lf 843875) (lf 122060555796494) (lf 843875) (lf 843875)) (lf 3227961)) (node (node (lf 10256777027746147745798) (lf 113258154016796) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5302231115) (lf 1135043453995942008) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 122060555993126) (lf 2056429) (lf 2056429)) (lf 3375473)) (node (node (lf 1297054836503805968) (lf 1080987063388209196) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 123709085573325) (lf 1022425977399590938) (lf 123709085573325) (lf 123709085573325)) (lf 974947) (lf 8455946247))) (node (node (node (lf 1597587) (lf 1008919575289135182) (lf 1597587) (lf 1597587)) (node (lf 16174686353) (lf 9298276004821570879540) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509769) (lf 16846028880) (lf 123709622509769) (lf 123709622509769)) (lf 210015244697710)) (node (node (lf 9961448974183116652550) (lf 138546786975772) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1613893) (lf 125352782102586) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 87970996813846) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743)) (node (node (lf 5973155865) (lf 1135032458745249820) (lf 5973155865) (lf 5973155865)) (node (lf 114912724033677) (lf 15234859020) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194605) (lf 122060556140600) (lf 7584194605) (lf 7584194605)) (lf 3219847)) (node (node (lf 12013854883) (lf 1135006070465789998) (lf 12013854883) (lf 12013854883)) (node (lf 8265082710607389065360) (lf 1022424878290599968) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2056371) (lf 138547391594540))) (node (node (node (lf 1237127) (lf 1026943869403299936) (lf 1237127) (lf 1237127)) (node (lf 101716973625493) (lf 1008923970718318646) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221015138330) (lf 6493920523659648335884) (lf 190221015138330) (lf 190221015138330)) (lf 3244301)) (node (node (lf 9731956877) (lf 117653515976732) (lf 9731956877) (lf 9731956877)) (node (lf 98531217821735768226848774) (lf 8486529206778466173004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642281) (lf 14765211674) (lf 66528037642281) (lf 66528037642281)) (lf 3211609)) (node (node (lf 10403070090) (lf 918833285130780716) (lf 10403070090) (lf 10403070090)) (node (lf 12322920480632667160590) (lf 1044959917650018318) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211023) (lf 127557308317776) (lf 7584211023) (lf 7584211023)) (lf 2953019397)) (node (node (lf 88858040197222780681601030) (lf 113258154016814) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832787605) (lf 1022435873675477028) (lf 14832787605) (lf 14832787605)) (lf 16980549861) (lf 98964972421172))) (node (node (node (lf 1253509) (lf 1135033558995271782) (lf 1253509) (lf 1253509)) (node (lf 11511308765289750265880) (lf 136347898544182) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025212113) (lf 82472901722126) (lf 123710025212113) (lf 123710025212113)) (lf 3195163)) (node (node (lf 12013707411) (lf 927853678659469340) (lf 12013707411) (lf 12013707411)) (node (lf 5436416069) (lf 9298194958719975735382) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063144) (lf 108862389141536) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375461)) (node (node (lf 1319063) (lf 123151745237036) (lf 1319063) (lf 1319063)) (node (lf 53331750412365) (lf 16845537300) (lf 53331750412365) (lf 53331750412365)) (lf 13577312605488510795824) (lf 123151744991237)) (node (node (lf 7046897705) (lf 963869282075623476) (lf 7046897705) (lf 7046897705)) (node (lf 65426915254343) (lf 1022431476434206768) (lf 65426915254343) (lf 65426915254343)) (lf 7986667575) (lf 126452763508790)))) (node (node (node (node (lf 1138821) (lf 136348502523962) (lf 1138821) (lf 1138821)) (node (lf 3288702989) (lf 8486529193584326639668) (lf 3288702989) (lf 3288702989)) (node (lf 9076798001593970114710) (lf 16845930564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1121531563521933496)) (node (node (lf 11476885643) (lf 126450682658844) (lf 11476885643) (lf 11476885643)) (node (lf 8388976669) (lf 1080981565829988410) (lf 8388976669) (lf 8388976669)) (node (lf 1859747) (lf 84672327663636) (lf 1859747) (lf 1859747)) (lf 3473723)) (node (node (lf 14429642899) (lf 1117010363385823260) (lf 14429642899) (lf 14429642899)) (node (lf 13758980291) (lf 1022401787203895308) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 7969876242132420296752) (lf 2056431) (lf 2056431)) (lf 3482023)) (node (node (lf 1319065) (lf 1135032458745249836) (lf 1319065) (lf 1319065)) (node (lf 132505178595529) (lf 138003474497562) (lf 132505178595529) (lf 132505178595529)) (lf 13651122103079349665842) (lf 8925921324))) (node (node (node (lf 172037) (lf 1117005966346223694) (lf 172037) (lf 172037)) (node (lf 3959873587) (lf 117653516009526) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 15235481688) (lf 15101272265) (lf 15101272265)) (lf 210015244697710)) (node (node (lf 927820697673220230) (lf 918833285130780700) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11953940559313576148996) (lf 126452293746746) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 114359276273686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457357)) (node (node (lf 14563877015) (lf 1135033558256893980) (lf 14563877015) (lf 14563877015)) (node (lf 130306960629901) (lf 1022401787338113038) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501005) (lf 114362363281476) (lf 8389501005) (lf 8389501005)) (lf 3441021)) (node (node (lf 55528894341157) (lf 112155286781998) (lf 55528894341157) (lf 55528894341157)) (node (lf 8855446076609772716176) (lf 124809335013408) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9224480056518695862450) (lf 98964972404782))) (node (node (node (lf 335879) (lf 1035953267681312868) (lf 335879) (lf 335879)) (node (lf 9002839869819446395028) (lf 1026943867054456886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138553499295948) (lf 84671790792716) (lf 138553499295948) (lf 138553499295948)) (lf 3244303)) (node (node (lf 11879456909) (lf 138546787041308) (lf 11879456909) (lf 11879456909)) (node (lf 127008023044291) (lf 1035940072937799756) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 6493992592248802672672) (lf 136904835916005) (lf 136904835916005)) (lf 3359067)) (node (node (lf 15944730714125) (lf 1116991671687872556) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912858267791) (lf 1022401787740766228) (lf 114912858267791) (lf 114912858267791)) (lf 7449927727) (lf 8925855772)) (node (node (lf 126455112851590) (lf 1135033558256893998) (lf 126455112851590) (lf 126455112851590)) (node (lf 14564237461) (lf 15235055652) (lf 14564237461) (lf 14564237461)) (lf 16443547829) (lf 1035926879268028468))) (node (node (node (lf 1384593) (lf 131950456062064) (lf 1384593) (lf 1384593)) (node (lf 16711622837) (lf 1008918473160097850) (lf 16711622837) (lf 16711622837)) (node (lf 123710025113761) (lf 6125057700878335901710) (lf 123710025113761) (lf 123710025113761)) (lf 3244321)) (node (node (lf 14161207443) (lf 1035940071326973980) (lf 14161207443) (lf 14161207443)) (node (lf 7047094345) (lf 9298240000213807661152) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052578913616040) (lf 122060555943968) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359079)) (node (node (lf 1826977) (lf 136347495383084) (lf 1826977) (lf 1826977)) (node (lf 62128917192783) (lf 1022408384944848918) (lf 62128917192783) (lf 62128917192783)) (lf 132507057856721) (lf 125353386082332)) (node (node (lf 15637749927) (lf 1080962874132086836) (lf 15637749927) (lf 15637749927)) (node (lf 12618104419007622332438) (lf 11811971120) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 136356019618006) (lf 138547391594550)))) (node (node (node (node (lf 1138823) (lf 9060728890) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 1026919679543509044) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287348761) (lf 1044959921408114758) (lf 53332287348761) (lf 53332287348761)) (lf 1121530463204868280)) (node (node (lf 42334217805837) (lf 8456077340) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589985) (lf 1035951066443415610) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280612) (lf 91269397528596) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567)) (node (node (lf 2214797335) (lf 1035951066443415580) (lf 2214797335) (lf 2214797335)) (node (lf 1679437) (lf 1022418279878557708) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 118759067680816) (lf 1859755) (lf 1859755)) (lf 3506547)) (node (node (lf 15100813465) (lf 126452293746732) (lf 15100813465) (lf 15100813465)) (node (lf 123709085556937) (lf 16845586458) (lf 123709085556937) (lf 123709085556937)) (lf 2007251) (lf 113258623778860))) (node (node (node (lf 1220741) (lf 1008923973335646294) (lf 1220741) (lf 1220741)) (node (lf 1482805) (lf 138546787074102) (lf 1482805) (lf 1482805)) (node (lf 16711884953) (lf 2056412) (lf 16711884953) (lf 16711884953)) (lf 3383707)) (node (node (lf 3288473615) (lf 1035926877187244060) (lf 3288473615) (lf 3288473615)) (node (lf 15369609413) (lf 1135043453861691450) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 990879889286758426) (lf 1908841) (lf 1908841)) (lf 3440975)) (node (node (lf 12416458905) (lf 131949851967516) (lf 12416458905) (lf 12416458905)) (node (lf 8707854109071898132620) (lf 1022408384407977998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980517101) (lf 114362497499206) (lf 16980517101) (lf 16980517101)) (lf 3383707)) (node (node (lf 1026913085091496068) (lf 125351036928046) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 679955) (lf 1044959918857977888) (lf 679955) (lf 679955)) (lf 8121131061) (lf 9060171822))) (node (node (node (lf 335897) (lf 1117018059967332359) (lf 335897) (lf 335897)) (node (lf 11437512781245968695334) (lf 1117018059967332406) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14967038159) (lf 96766418878476) (lf 14967038159) (lf 14967038159)) (lf 3195157)) (node (node (lf 14027202705) (lf 117653516009500) (lf 14027202705) (lf 14027202705)) (node (lf 8486466154191170060422) (lf 9298122896727891165262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 7674638256163890004000) (lf 136904835915977) (lf 136904835915977)) (lf 3490139)) (node (node (lf 2214830101) (lf 117653515976748) (lf 2214830101) (lf 2214830101)) (node (lf 122609439662223) (lf 1022425976996937748) (lf 122609439662223) (lf 122609439662223)) (lf 16175194343) (lf 9060139036)) (node (node (lf 3288670247) (lf 98959939256372) (lf 3288670247) (lf 3288670247)) (node (lf 16443285653) (lf 1022425978204897318) (lf 16443285653) (lf 16443285653)) (lf 8121147495) (lf 1135006071204577332))) (node (node (node (lf 1646761) (lf 138546921832453) (lf 1646761) (lf 1646761)) (node (lf 16711622809) (lf 1117004865827602490) (lf 16711622809) (lf 16711622809)) (node (lf 123709622460577) (lf 7674638246268285353998) (lf 123709622460577) (lf 123709622460577)) (lf 3260711)) (node (node (lf 10182728842672787832836) (lf 112158642372636) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14564270279) (lf 1080989263351119972) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 7305658340891777351716) (lf 909411) (lf 909411)) (lf 3228009)) (node (node (lf 1269903) (lf 1080976068271767596) (lf 1269903) (lf 1269903)) (node (lf 62128917192781) (lf 1022435872735952918) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367919587504) (lf 136347495137287)) (node (node (lf 12416589993) (lf 7600977391653600460852) (lf 12416589993) (lf 12416589993)) (node (lf 135804250415303) (lf 1022425979412856888) (lf 135804250415303) (lf 135804250415303)) (lf 13872496543863466164312) (lf 112159112134714))))) (node (node (node (node (node (lf 548871) (lf 125353251864634) (lf 548871) (lf 548871)) (node (lf 3959791659) (lf 9298086853637220974644) (lf 3959791659) (lf 3959791659)) (node (lf 122609976533143) (lf 15235219512) (lf 122609976533143) (lf 122609976533143)) (lf 136905775456441)) (node (node (lf 1812062219) (lf 3624239132) (lf 1812062219) (lf 1812062219)) (node (lf 8389091381) (lf 1035941170838618170) (lf 8389091381) (lf 8389091381)) (node (lf 1013431976446263456) (lf 108861181181966) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473719)) (node (node (lf 810731505810817156) (lf 1080977167783411740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 14564335817) (lf 1117019159881777254) (lf 14564335817) (lf 14564335817)) (node (lf 13355938164704931299370) (lf 101166210285606) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3457387)) (node (node (lf 1826959) (lf 1135024762163740716) (lf 1826959) (lf 1826959)) (node (lf 101553310987325458780586000) (lf 16845553686) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974965) (lf 138547525812252))) (node (node (node (lf 1335435) (lf 112159112544332) (lf 1335435) (lf 1335435)) (node (lf 62125695688721) (lf 9150666023434607001652) (lf 62125695688721) (lf 62125695688721)) (node (lf 12691900407449987383320) (lf 124809469624400) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 139105000128748)) (node (node (lf 112159649513604) (lf 123151745138716) (lf 112159649513604) (lf 112159649513604)) (node (lf 13356277955) (lf 1035953265466703930) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 14765162516) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 5972893717) (lf 1035953265466703900) (lf 5972893717) (lf 5972893717)) (node (lf 121509793849541) (lf 124809469067276) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194661) (lf 999913478834225208) (lf 7584194661) (lf 7584194661)) (lf 3449251)) (node (node (lf 11476967587) (lf 136347898544172) (lf 11476967587) (lf 11476967587)) (node (lf 132506252353737) (lf 1130500274231050272) (lf 132506252353737) (lf 132506252353737)) (lf 2023603) (lf 126452763508780))) (node (node (node (lf 319495) (lf 1135024762768031830) (lf 319495) (lf 319495)) (node (lf 3557072917) (lf 112158642372662) (lf 3557072917) (lf 3557072917)) (node (lf 23220338762) (lf 15571116136) (lf 23220338762) (lf 23220338762)) (lf 3293449)) (node (node (lf 3288604689) (lf 3892756508) (lf 3288604689) (lf 3288604689)) (node (lf 98530627489893313900199942) (lf 9298122895628379537484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 114359544709146) (lf 66527500754985) (lf 66527500754985)) (lf 3424599)) (node (node (lf 3959660571) (lf 131948911902764) (lf 3959660571) (lf 3959660571)) (node (lf 43435743043599) (lf 1022435872199081998) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 118761215164496) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 30239724216359) (lf 8456192046) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430134419) (lf 1022424878559035428) (lf 14430134419) (lf 14430134419)) (lf 16712114405) (lf 138547391594542))) (node (node (node (lf 1384583) (lf 1117019159478976517) (lf 1384583) (lf 1384583)) (node (lf 66524279136281) (lf 1135039055815114806) (lf 66524279136281) (lf 66524279136281)) (node (lf 193520556769312) (lf 14899314700) (lf 193520556769312) (lf 193520556769312)) (lf 3277079)) (node (node (lf 1812127763) (lf 136347495383068) (lf 1812127763) (lf 1812127763)) (node (lf 5436416071) (lf 9298276019115222040654) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803273) (lf 107762877497376) (lf 136905372803273) (lf 136905372803273)) (lf 3473761)) (node (node (lf 1319067) (lf 112155286781996) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125265038) (lf 138003608666132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129454063665) (lf 112159246352412)) (node (node (lf 7046766629) (lf 98964502659124) (lf 7046766629) (lf 7046766629)) (node (lf 1098999269451923604) (lf 15235072038) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 8523800631) (lf 117656804573238)))) (node (node (node (node (lf 286739) (lf 131950321729594) (lf 286739) (lf 286739)) (node (lf 11476942986) (lf 8855446060660679245876) (lf 11476942986) (lf 11476942986)) (node (lf 9076798002144061571222) (lf 124809335308356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905641107641)) (node (node (lf 11476770955) (lf 117653515894812) (lf 11476770955) (lf 11476770955)) (node (lf 3557138461) (lf 113258154016826) (lf 3557138461) (lf 3557138461)) (node (lf 1876195) (lf 14765113358) (lf 1876195) (lf 1876195)) (lf 3277113)) (node (node (lf 84023517546404981246148614) (lf 1008923970718318620) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 630859) (lf 1022395190134030348) (lf 630859) (lf 630859)) (node (lf 1941707) (lf 14765309990) (lf 1941707) (lf 1941707)) (lf 3408241)) (node (node (lf 10625756950164750401552) (lf 1117015860944044076) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 132505178595533) (lf 1022431474957811738) (lf 132505178595533) (lf 132505178595533)) (lf 974931) (lf 9060728860))) (node (node (node (lf 1597603) (lf 1026933971449659397) (lf 1597603) (lf 1597603)) (node (lf 131953274978448) (lf 1135006070600597556) (lf 131953274978448) (lf 131953274978448)) (node (lf 136904298930391) (lf 124809335472216) (lf 136904298930391) (lf 136904298930391)) (lf 210015244697710)) (node (node (lf 9961593089371192508422) (lf 8456093724) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 55530505150531) (lf 1080990361923141690) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 96767089967126) (lf 128108608413863) (lf 128108608413863)) (lf 3342663)) (node (node (lf 10268893333) (lf 125352782102556) (lf 10268893333) (lf 10268893333)) (node (lf 130306960662733) (lf 16845471756) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501029) (lf 14765457464) (lf 8389501029) (lf 8389501029)) (lf 3375485)) (node (node (lf 12013887651) (lf 98964502642734) (lf 12013887651) (lf 12013887651)) (node (lf 8855378520966094717072) (lf 1022425977802244128) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1859795) (lf 138547525812268))) (node (node (node (lf 1368199) (lf 1035951068658057312) (lf 1368199) (lf 1368199)) (node (lf 828761849185206420) (lf 1035945568885194806) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101305037) (lf 81373255860236) (lf 15101305037) (lf 15101305037)) (lf 3326221)) (node (node (lf 11879456911) (lf 123151745204252) (lf 11879456911) (lf 11879456911)) (node (lf 118211393167559) (lf 1026932873683042380) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751456828358694338600) (lf 14899429402) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227993)) (node (node (lf 18143888236565) (lf 1008905279020367916) (lf 18143888236565) (lf 18143888236565)) (node (lf 122609573945547) (lf 15234875406) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584210991) (lf 14765719640) (lf 7584210991) (lf 7584210991)) (lf 8925839388)) (node (node (lf 92370185240710) (lf 1135024762163740718) (lf 92370185240710) (lf 92370185240710)) (node (lf 14832836805) (lf 124809335046180) (lf 14832836805) (lf 14832836805)) (lf 2072821) (lf 98964972453940))) (node (node (node (lf 1384581) (lf 1135039056419192944) (lf 1384581) (lf 1384581)) (node (lf 11511308765289616048152) (lf 138546921832502) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025212065) (lf 6493974567954688507918) (lf 123710025212065) (lf 123710025212065)) (lf 3277083)) (node (node (lf 14161191059) (lf 963882476215304220) (lf 14161191059) (lf 14161191059)) (node (lf 5973286981) (lf 9298276023513268551766) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 7969930276531855818784) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391845)) (node (node (lf 14966595735) (lf 125351036928044) (lf 14966595735) (lf 14966595735)) (node (lf 62127843434573) (lf 1022405086409916438) (lf 62127843434573) (lf 62127843434573)) (lf 132507192074449) (lf 123151744991239)) (node (node (lf 11342766245) (lf 1008905279020417076) (lf 11342766245) (lf 11342766245)) (node (lf 48934106488855) (lf 124809335144496) (lf 48934106488855) (lf 48934106488855)) (lf 16712130791) (lf 126452897726518)))) (node (node (node (node (lf 1204357) (lf 138547391594554) (lf 1204357) (lf 1204357)) (node (lf 3020201997) (lf 8855464075059188760628) (lf 3020201997) (lf 3020201997)) (node (lf 1777753) (lf 1022431477910601798) (lf 1777753) (lf 1777753)) (lf 1121531563521802424)) (node (node (lf 13624369291) (lf 131948911886364) (lf 13624369291) (lf 13624369291)) (node (lf 1515697) (lf 1135024762163740730) (lf 1515697) (lf 1515697)) (node (lf 1876069) (lf 87970862596116) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 963853893275631750) (lf 1135024762163740700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13758980235) (lf 1022405085738827788) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 107763951239216) (lf 1958091) (lf 1958091)) (lf 3506545)) (node (node (lf 1319057) (lf 125352782102572) (lf 1319057) (lf 1319057)) (node (lf 132506252353743) (lf 138003608715290) (lf 132506252353743) (lf 132506252353743)) (lf 2023669) (lf 8925954092))) (node (node (node (lf 303109) (lf 1135020364721520718) (lf 303109) (lf 303109)) (node (lf 12148170915) (lf 123151745237046) (lf 12148170915) (lf 12148170915)) (node (lf 16711950553) (lf 16846094424) (lf 16711950553) (lf 16711950553)) (lf 3260675)) (node (node (lf 1187857) (lf 927840484519739420) (lf 1187857) (lf 1187857)) (node (lf 13758931139) (lf 1117024657037197370) (lf 13758931139) (lf 13758931139)) (node (lf 8781695141208057757862) (lf 122060555862038) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490125)) (node (node (lf 10805780629) (lf 126452293746716) (lf 10805780629) (lf 10805780629)) (node (lf 8707854109071898132676) (lf 1022405085873045518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 14899773508) (lf 8389500973) (lf 8389500973)) (lf 3473789)) (node (node (lf 88255274414891845003001860) (lf 113254932627502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728595) (lf 138003474546720) (lf 1728595) (lf 1728595)) (lf 2007157) (lf 8925921326))) (node (node (node (lf 598023) (lf 1080989263820882020) (lf 598023) (lf 598023)) (node (lf 1098977826827436180) (lf 1080987063388209206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025162959) (lf 990879888347234316) (lf 123710025162959) (lf 123710025162959)) (lf 3260687)) (node (node (lf 14026940557) (lf 8456159260) (lf 14026940557) (lf 14026940557)) (node (lf 127008023109831) (lf 1080976069211586636) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 7231862355198526914592) (lf 136905372803303) (lf 136905372803303)) (lf 3391835)) (node (node (lf 1946378261) (lf 1135006070465789996) (lf 1946378261) (lf 1946378261)) (node (lf 131406606508239) (lf 1022405086275698708) (lf 131406606508239) (lf 131406606508239)) (lf 8523735119) (lf 9060073500)) (node (node (lf 126455045701766) (lf 131949851967534) (lf 126455045701766) (lf 126455045701766)) (node (lf 16443449493) (lf 16845668388) (lf 16443449493) (lf 16443449493)) (lf 2007221) (lf 1080962875541815348))) (node (node (node (lf 1646737) (lf 1135043454465704056) (lf 1646737) (lf 1646737)) (node (lf 136901614280873) (lf 1026932871938015290) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709890961617) (lf 90169483231246) (lf 123709890961617) (lf 123709890961617)) (lf 3277089)) (node (node (lf 12013756563) (lf 1080976068271767580) (lf 12013756563) (lf 12013756563)) (node (lf 7047159881) (lf 1080987064327864416) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 14765260832) (lf 909421) (lf 909421)) (lf 3408231)) (node (node (lf 10403111055) (lf 138546787074092) (lf 10403111055) (lf 10403111055)) (node (lf 53331750412305) (lf 1022418280549646358) (lf 53331750412305) (lf 53331750412305)) (lf 132507057660081) (lf 126452897726492)) (node (node (lf 11879653541) (lf 1116991671687921716) (lf 11879653541) (lf 11879653541)) (node (lf 122610110882003) (lf 15235153968) (lf 122610110882003) (lf 122610110882003)) (lf 2039929) (lf 138547525812278)))) (node (node (node (node (lf 1204359) (lf 927853682484691020) (lf 1204359) (lf 1204359)) (node (lf 11142328842871013457958) (lf 8855473082258443518004) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 66526963769417) (lf 15235334214) (lf 66526963769417) (lf 66526963769417)) (lf 2072827)) (node (node (lf 81000833945388945089052676) (lf 98959536537628) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12349472928) (lf 1080987063388209210) (lf 12349472928) (lf 12349472928)) (node (lf 128108474179749) (lf 96766955749396) (lf 128108474179749) (lf 128108474179749)) (lf 3178821)) (node (node (lf 3825410071) (lf 1080987063388209180) (lf 3825410071) (lf 3825410071)) (node (lf 44535388872717) (lf 1022425976460066828) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 122060556075056) (lf 2056395) (lf 2056395)) (lf 3252619)) (node (node (lf 15100813457) (lf 1117024657037197356) (lf 15100813457) (lf 15100813457)) (node (lf 132505178579145) (lf 1022407286104293408) (lf 132505178579145) (lf 132505178579145)) (lf 2007219) (lf 117656670355500))) (node (node (node (lf 1351813) (lf 1026938371845161046) (lf 1351813) (lf 1351813)) (node (lf 3825639475) (lf 8456192054) (lf 3825639475) (lf 3825639475)) (node (lf 136904298930377) (lf 127558584352872) (lf 136904298930377) (lf 136904298930377)) (lf 3178761)) (node (node (lf 5435957263) (lf 1080962874132037660) (lf 5435957263) (lf 5435957263)) (node (lf 8412634141899923931268) (lf 136347898544186) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 87971265249306) (lf 62129454243941) (lf 62129454243941)) (lf 3457359)) (node (node (lf 14563942553) (lf 1135043453861691420) (lf 14563942553) (lf 14563942553)) (node (lf 8707854107422429315212) (lf 1022413881966198798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 122060556255302) (lf 16175177933) (lf 16175177933)) (lf 3408255)) (node (node (lf 8412526037914533249156) (lf 126450682773550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1761491) (lf 15235022880) (lf 1761491) (lf 1761491)) (lf 8389566565) (lf 113258757996590))) (node (node (node (lf 79791760605869320014184452) (lf 1135032459349426276) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11437512781245968695318) (lf 125352782102582) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123160269340878) (lf 101164465455116) (lf 123160269340878) (lf 123160269340878)) (lf 3227925)) (node (node (lf 7674638256168252850316) (lf 123151745237020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8486466157489772093574) (lf 1008919574685155406) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803301) (lf 96767761055776) (lf 136905372803301) (lf 136905372803301)) (lf 3539291)) (node (node (lf 2214830093) (lf 123151745204268) (lf 2214830093) (lf 2214830093)) (node (lf 8781650092566125297862) (lf 1022431474555158548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194319) (lf 3892543493)) (node (node (lf 3825541159) (lf 963869282075590708) (lf 3825541159) (lf 3825541159)) (node (lf 1098999269854691524) (lf 1022431475763118118) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 8121147479) (lf 98964973010996))) (node (node (node (lf 7379454317793767374980) (lf 138547391611004) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1116994424494424216) (lf 1135019264605519930) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1013431976714764496) (lf 96766553096206) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440943)) (node (node (lf 10182836929063844724740) (lf 963883575726948380) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 15638012103) (lf 1117018060370149476) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 8560036937906308562980) (lf 909387) (lf 909387)) (lf 3260777)) (node (node (lf 14966546575) (lf 1117004865827602476) (lf 14966546575) (lf 14966546575)) (node (lf 53331750395921) (lf 124809334931478) (lf 53331750395921) (lf 53331750395921)) (lf 8892402629997261095088) (lf 136348502523932)) (node (node (lf 15637815465) (lf 8265060178308352278580) (lf 15637815465) (lf 15637815465)) (node (lf 119311441649815) (lf 1022431476971077688) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466164280) (lf 112159246352442))))))
set_option maxRecDepth 524288 in
private def p21894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12b21d8c8610c221454364858109ae13a425e814113e209d413e83b110321ebc14187dc8763125c0e1848b0b56168403f83a907360e9434e82df076204244cd8689145e38d4511499b933638d44d4468985061a2234ece3d02120ec61308e410a661a241418a2f1446178c1d8468993f206d45eb43b19c86081c1d8825f0d121a743a382831bde28ba1d8ca6f148a154431a830f0761390e119823513c939064bb899b12c626a42f382350aa218d412f87410d0b1c9c3424e3d8b56168471e4e3f8b861c6e393871b0b2938f62088e289c771c7c3674e398ce2194639586509c5f1c7c33a46c98d9238ba71ac5e30aa238d42084e379b7218d271ac2c10c6a36e42554e2f8b42166414b86169093385c34a46c990c215e426b84e9097a050424589f10a3e145420b884911022c247178c45085610f4578845f00fe0ee4067836313b60b042aa85e907e61b242554e318e5a192a424c8610af2135c25e8141091627c428f8515109210f41f44e27827e036606c807e9093012c028886d06c615442f188390c6a1d0c38a86fb1c2210ac42448618a2a21842be4a1b85160a1c3c948618b32168414b8614828327c42d485a10a2a16640a0886109be15f42bd84a10c2a128c0fe80dd008201fc01081fd04ea06ea4f8c5a10a2a1664273857b12a30c1c309486190c2286c13a89511c6227c24a8c28712a1286e555827514360a0c4ca4861828216842cc861509d2139c713886105060a1c4ca4e278a2a20244038e271c6e01fa430c5ad0a2a16644a88253007a38d4430807f07d238de2c080db053d38d61458e33851a224a4a8c951143505062d685a10b32050426f827d0c2e302409d825316da090c50d89f112a30a2c4a841418b42166430981410c2938c6148896e9c5f30f42358c449c5b10f430b4e2b873610ac714c45f1889389e404880707d13896213864580be19143684e2385e604ac231842707163886367871f0d81387e068807e9c3b050403f4e1b8856103a6e3c5010c690fa6116822b00fd0f861f0859d07d136ce30f8db28d8f1c9c36343b187621b5a380c5070ad2371c3804e198a9617946ae46998d3a1a6270bc7150df5385616b84b28d731cf435c4e138b7e14bc6f94e11858a12aa6e9c6e91ba5189e29e86269b0314e404e8d809c1f0e3c1b14de986260cda381c30500fd1b5e36b87031bd138361888e0b8772111a704c6771c0f191402f468d8e3e1a32348c6e10d21378e2148de29c0b14fc2bd4e038e0e141a700c09d18cd18e631c87309bff0dbc2b64955852a25526e0c30f0a6a37026fec2bd066d18f6374863d1ba5378e1df840e8c7b1b54316863d0b0e378a6fdc73d0da9374e225844909fe374a6fcc5570c651ba639d873f0c7a18e439786d71bf118ee31d86e89bf3112c22484f90b16188a209c54b1b110f061e083c30061103620985a5081937de2ac8d889beb0c6c18c80309be7188c6d68df18bc637be2a8862e9bdb12442b082d70be612ea6f5c1f503de128a6f4c4470b22141a6f3c63d0e02141a36ec459090d13b636e84ed1b11379631d86dc9bc71cbc3114de18a6a377e6ee86230e5e18f436a873b1aed377618885570b0e162c3168ddb9baa111a6ecc7330dad370e294854b1b8618b218bc317062a00c26ebc44b0c5a37561d886d69b7336e43a04dd38b1e18b26e8c493092a00c26e7c5e50c591ad638a86b49b9b14b41b7830d013a0c8a6e5c7310e661c3a6e4cd570e19371e39e870c9b8b16fc3114dc3861e370639f86390dae1cec31e872f0c46162c2234dbf8a9618ba6dec72f0c7a1cec3164dad9b5a1cea6ddc48d1ab936e639386f89b6f082c10f4dab840a088c10f4d599ab2141a364c6fb0e2a1b2227dc6351b56087a10cc4fb0a0a15b410c834a9b6b082c11a82809b6711442e786248d63111c19186d50e7a1ac26d8c73f0c5936be36a8dad8e7a1cba340c7150d0136ae34087150e8536a6136805f0d1e191638586449b4f0a9c16d4259807e07bc0d281be849f093c2cf82589b4b013c0f881ce9b471974675c72d0ce503be060818c81db03bc07685b487ef0fdc1fd85b499d333a467582e719dd33a617482f319d1368601e813900fd367e0d281bc85530144154831305b1334e0ee81e319a5101602784049b3b013c0f9807e9b3703ac0834d9981d604e4083440583a600bc16e4401880a10042da4d9785f60d4c1d94d9580a20bfc03f4cfb99f6159c67840a38076028a33cc72d0cf1364e0f7804f034a074a6c8c04f03e20752353c72b0d4d0e761ce807e9b1f164c2264d8d8c3e15042e686269b1709ec13e807e9b13179c31a4d87861201fa6c2c2350bce35be1408d6f0c5d360e6b98464876318e439f43ab875601dc1d84d8186da0c341914d7f85a600c26bec36d08d126664988999155d1a4e34986970c7218ec39f86dd0c5a13fc2254d7b891e12826bcc6650e3e19526bbc557062218b42c784469aeb09d41294d739aae1b8a314c61f0c51266614489989ae3123c15e84a49adf1cfc6b6c7330d2535ae30f86269ad30db42324d678e5e18f439d86309acb1b5436b863d0c721cbc39f862309ee18b26b1c5450c3e114c3154d618c621cfc31c86d7061e14e46af8591088d357e2ac82051abb18bc6adc5070e7e356639987029aaf1cf439d4d558bce18c2276c63b0e8913ae275807d09d9) (ReplayFast.packedGroup 6 0x1a92357c69b0da51a8634d86c48d071a6c357466d8dc21a0a324c72d0d41191e396866c8b2b1c742ca45078e12141a02fc64900bd1906323805e8c7f190402f46378c7e017a009c63700251276245849c8f3f0e3c3cf473b8a7e1cea049c61f0125189e30f862697f303540514bf3891e37aa5f4c0511b4d2f5e2ab8dce977707bc6cf4b97807a36625c3c03d1b352d9e04680a2839f013c0e741d3809e074a0ebc04f03ad0b7602882dc85c3014417042db80a20b6a16cc05105b10b7e02882de83ab013c0ea41bd807e06f2053c03b014d06c624a81b08557124c1554107807a041a05ac04b016912ee24884ba822f013408b40a580760292054c03b0151128e24784a28973124425c44b7892212da25ac491096912ce24884b2837700fc0dd41bf807e06fa0e0c03f03810afe02082be894b123c252462b8c3e18aa312c61f0c491e7601f879c828314ec0a04b2f842a084462d4b298b921852398c5fd0e461ccc3988622878f16d407d8a22878b0f141e3803094471474511486d824e00e44364a238a3602646e84a1b869e11b41d649f18b36168c309499b8b8e21ae26f861290c317c42af849109ae385231ac051081915562aa85e30c69217e186836d069521462e48e2c908f330c0a88c5c906f32840a78cc4904717c42e4842b0c2d1ff6215840c8c3b0efc1f244418b92110230dc61b0b2e18723e7c4890f4f10fc4cd479f8abe0c4c1b2479d80ce00840df473b8abe0e3c2c047078b9210ec30947058abe0e6c2c046ed9aae1bb200cc03d007e166400c46f9891a15542f5870480331be400c4705839612b237cca1b0f9e0a443cb46f38e7a1cec6f846d78ab2179c6de44fb892213ea36ac15517111b262af839706cd13ee26b85ef09f51afe64b8c5902aa32fa35ec55f072e16022d0c4d70a6315742be41d18772112200dc7150d7d0066298806f00c2006c26b801903a21f1c435803f0fea072c6804531807a00fc29887db0b3309d412745318082050442f81b50f59146628c85808037006c01f8bd5003601040a0885f18261264623452183b62f9200dc5c9003513ee2ae84b4803721fc00d88370abe15ec1b5839710a213ec2d285d90bde21ac2a8862d0e761cf4371803d00820f9420b846489f7006c41b855f0af60dac1cb838f0c2610ac423841710462144250c30f0772111c36a873d0dc61192219c5f1085e184a00dc0410282217c030801900de1eb400d886b0bde15740e784b4803714cc00a834300c201ac05a87c7003201bc25381d10fea01c400d834300c2129c16d85e3040a155c01f81cb0866084427d44338bc6155c0e58c7519fa0d1c6dd4141891e05021d8c6f90e4e1af20a0c5c709be1282049c09310c2135c0a089f1076215e4219838f0a62166429087b08b3314bc2908ddf0f3914c643f881710d61eb441b82070bc6154429983110dae1ccc6d844338af200f402084d7097a122c2d585a10b3210cc29886c910fe205c43587ad061e081c2f185510a0e1c1438387270e2a1be436d84ab05821104187806b075a382c423845d0d9f10ac20546c9807a01042d585990b7e0f9421585210f621e9c3cf830f0bc635947054521807600fc29046438e2a1bca290cbf917ae084c59744338ffa208c145879a8763024c01e803b007e010443084d7028216b42d5851f0b320cec1d883e50c2209542198a1b0ff910ce01d80410865110621b83e4886730b460a831f165d0ec6245887f102e21ac41185e30aa214c418787ad040e35720e1c71f0c86017a049c4410b3216844f8886109d214541d885810282024c36480d909ae125c2d685a90a42158c2fb8c2d178203243678611045a01fc219813502762db401a8b2918420b9c12981c3144636440d846f18de21c9c39a4b2996da00d406482dd005e0a9c60a82ed14472e1c0228c09025207445f4825b03be36a2367cc2d0b32168406c8bc1019217dc61b82f30256118c1c486c10e3e1b3c213444186860504430809307621b2428a858113e216842cc822d07d2362c30b8433088238a206cce2701b2185a395c6cb0cc71cac331499b888201fa06cc13d01b11b2628a852f0a3e012c02883630d9218444cd8b2914451c6639987190b292ca66168c21068a2d42511c5ab009a01442d08411105630dc1f78c20933701345c346c98a3e012c28a805106c601343648b871336096c604499b809e2fa2364c7e51bbe1fea1d8c86113e21b242d085990762185c2bc899b1b1527560c789cb9c5e19924cdcc3717f216ac2d0804d0096013c0288b8716a22fa4610841104360fbc3e0486d8df603f43eec6cd0cbb1cb432e46c987520e9436447c9850e25b23dcc959050e25e237dc2ef084d1b2622a8c3c8d1319d40c943b187620ea47154659845202b434186e10cb10ec6308857909d210f403f804b009e01346048bf9170e2d445f4825b04361ee208cc0e30219024e43084d709d212f40a089f10a2a1b242c083b10b42166430b86890f921bec3ee80d100fe0464219813f0276024c1ac8c448127034405a83ad08be02040458093063a2fcc5cb8bbb16ce2ca4063814f006a027c0c6864b99d6192a37dc48b13b627542a885e30c6a1d0c38a86fb085610f44e7807f1c220e6c4e547dd8d1207545f48b5104362fe23e4c4410d3b0ea403f46898916220443685510bc61f243fb81cb1c6e)) (q (ReplayFast.packedGroup 6 0x73a795c12f026631ac1228c829e5306940dd4f27894a07ec6bd4f2582762e1a24dc5bb09353c8e2bb85730a453c862c1829d0c353c7e6c5807f09d2186a78ec42b1ce53c6e2ae84d70af53a1624885f31d093c661f2833307c53a161df8e849ca717941dc8e529e2f0ee46d74f158b9e189a2c2c3e90b07161428485829e2714fc1d0857a8dff123437f4f118b8a189a6d7c6231b5e1c7a787c02b039d3c3638885688deb1bd43974f0b8e6e1b142b44f0985ae17cc205468983861a226dec5e71b793c1e26485fc9e0b17246044d718ba635c2391c7230bf93c0e2ff87118d4a1c421ccc53d1b6506660cc83989e030b145eb874300360d2277fc2ad06413bf618783209df7152c295837d0ad13be62a28a049def081c4414ef5857a050270cc30f1c313bce2a585db09923bba778c5cf0c513bbe307862e9ddb116c2424eeb856e0aaa774c5a704a13b9e77387428ddf1bbc3874eaf9d5e1d0224ec4c9093a1c8c2ff449b8992126a391c6ef0e453b9e362856a9dcb14a43114ee39b9218b2770c5291dbf17043114945852a251276ec8a30516220a307cdc90ad10066274801900fd182e1d583b501a20da216fc3b309ae0b7a302c60b0c0a16d207ac1330c1e182408b80f381ea03cc2da4edb811603340514ed9802200241a280af058e0d06341865a8673038c07f43358682143c19c4329866a0ca42914ed7826607cc13f4ed58066031431b4575818200cc02280e30c7e1974769456f8aea15bc2914ed382b603f2768c0e5029e03f2335c611061613c425286111d8214ec27843678d0619aa1b0c36106cd1a6e2318d508c9f0ac434d864e9d9f01e42214ecd81ba0ed2765c07308853b2619883b4801f042c00781cc9d8f165c2d283e29d8b04fc2214ec380fa01d41d94ec18c2213ca75fc2eb03853af62e8862487a7110c2e485ef0b690f2e1e583d30b693aee1aa80b49d7302340a640f781ee16d275bc0e301f93ad60f781ce9d670ffc08b4ea786a6101c16c4d7f811a0292329c083015e027c7188652878b0f14753840b022a35fa74cc1f7037d37d66fa8e988e0701043814eb19c0e017c3338683021e00441634eaf8d4a17fa378c6f109353ab6073810a99bb02f405d8cdc9d57021c0574c6f819202fc6374d1585e60bb468a4ea985e630a2753c3c5081d3a962d385b3081d1c2e17c870a9d471a943a04ea18bce359a74fc6331d3b35cc2344e9b81a602a274cc5610a453a5e06680a89d2b15643174e938bb618c2748c5e50c613a3e2c78e8d89fe111a745c7450e7218cc31884f71d13161c3114e8795120db453d4e858bae16d2741c5610be60b5c2594e81861613d273fc1b50b861272502c5d11ad52806500836d140939f66ea844a9acf359c3114e7b885e39ca2eac5d51af5128e2e384a28a07140c2234e79811600c273bc5370c45274e2ac89d29ceb17bc2e54e738be2172a6e9c3bf0821172e2e582750c2d35966b28dd29ce3051c37445558aaa36e437c46e98dd218c2389c55b0e2539be25e84b49c1338240c64e6d8b7231d26bac5cb1ae939ae0f981d4945328a4149828f134128a6514829512a539a603b82be9ccf0efc1f14e6580e60ed2731cd7308cd37162978dc49cc3023c0514e5f8be60b5c1df842908153976160840a894717bc2514e5b889639666f287450c61395e26a87149cab0ee42f285b91ca7359422384f909fe36f66de86229ca309d430a4e4f9aae111c27f862c9c9b12f43094e4b804e08ea724c4bd058212ca251c4d5094511266f28448894712cc25c850917e6128c0e74e47882e17f2722c1a90375128e0d284a29c870a9c16c4a1b98ea0db450d87389c831c6c36c84469c7b0efc1ef4e3799e233b41a28c729c5f07d40e74e2d81da092c0834e2b856238a634d805e9c4715042e686249c2b0bf417f86129c231bd43904e03897a17f26feccf319da0fbc65642bb8a860aec6bd4def9bb21cf22cacde50b2935762a08d5c9bd7172421d861687330e642434dbb833e362a6d5c20109dd36a635286d89b4f10dc2e486129b3f04e408347158a861c52336c0ed020d08a6320866d0451366e22784889b330af41ef4d91821e198c31b4d5d8b9a35ea680c38d0626150c2278dfc99fb150c6fe4ceb886e186a63ac5350c451c762a1871c987b15046d94c378b7230b629a873d184336bc3114c1588363542604c54508a6189250dc63b08c91cf61dc8733861e111a396c01b06951c9e2e286148e4b07fc277471f8622111a38ec5d30e2b0af46bd4713840a1b4a1b0c51706c11c2e15382dc8def356437b4659817a196210cc55b04311c260648e228dff17a47084325864a286a08cc04502311bf62a78daa8937122c24d44ab891a12aa0dbc037036d0ace01c82b2856300e415842b580720ad204fc033013d043e022810e821b01140864111808a0442085c045021503fe01a80fe815b010c05640af808602ba0e6c0470399040601a810081fb00d407e42c980920b22165c04905950b1e02482c6859b012416644ad891a12b2359c7330d651bbe39986ee8deb1cf437a40138e16004a351c70b0d4519f6385867c8dd71c2c37f46578e16195a361c70b0d851ab638586ac8dc31c7c37e467b8e3e19ea332c71f0cc9197e38f865e8d571c7c35546b78dd61ada369c7151c051b1638a87128d4b1c9c392469b8d36) (q (ReplayFast.packedGroup 6 0x35c1988d7e85bf0d4c1fc82df08853ece339818c9b0f07fc6c34095812e02542914fb181ba07fc2bc822e9f5f036c1da4fad846e00c275ac02f037906960d28eb49f570d647d4c0d107593e9e2af83130a7e148a77ec5351df93e9618683209f4716742d286169f430bec16d4d799d56039c6bc4ecb80ee3b2a7cfc28b11bd3e760698b668e0714fc0ff85790e060cda6c2c20b1b093ade2d2859d0c2503e608d8eb681ef03e407b4f9b81063e6a6b8c5431ae13e6e05c809e9f3300e41768e069d933b2404f4f97810e3da27b8c1510066032408e8f708fbb012434440fd81fa1f742124f4b81ae3d2a7cac0851f093e4e1b382ca9af335e40854f91804a028a7c7c2ff05b93e3619980a49d673acc0c64f8b9b4606327c4c0d301453e1e19683ac9f0b031418f809e9f07021404f49d5823a27540864f81840201fa7bfc6910cd13df628783689ef7020c05c80ae9ef3137c29dc53b0af93dde0fd8d9483e703a40f94ebf80923afa7bac017003e01fa7b9c015003a01fa7b8c0451c1103b608385c901d93dbe02482a31c553db610084f09da3048c7684f6b81f20532047c08f0122148a002c035032619cc33a865d0386001407e4f29893e0afa0f7c1ef1e513da61a280ae9ea300d47a84f67806a049c1798f509ecb0a8c25482c89ec711447784f61877e10521adc03b01a601fa1a8c35106b6148a324c2e505460b1c15886490d5119063208f5f8d2209a27aec0290169068e0ed81a3036d3d6e1df842b0b920f927acc6ad1c0e000c1634f5787660eb429f833e9b0f03746c34c4b82ba054c6254f5582be054c58a4f4987de2e0a608cb9108c62e3a606cf4d178a091c5ad4a1981762d1250bc6c50db528562478491142a28642618a1697a7303460882ed185114867a4852117a53d4e095812316c13d46703866101f93a6624784951d313d3e06580bd1689288622982be825f04bc5104f4d848609045ac4f4b866202927a4c1e703c22f0a606c2f505e230327a3c15d02a62d527a1cf430c7d3d1606080c916413a9e75389209e8719740804f41803a018c0524f3f849a0f2a79ec59b1ad53cee614846318653ce604580b48eb30bf43ac4f37984e118c6184f3596c2118c5af4f2b9762053c5c74b5396ba0fbc5a94ef3829e03944364c938d6a0c8a513c645188d249e2938ef28c8b123c24886448e57043439584228c8b191464984c30992249a097c4bf144d03fe09780fe9d93192c0c74eb38ce2198c08543cb891e12541e54ea7891e124448e84c112352fee5ff8bfb063e2c7232cc047043619625d6c4991759385608e810c9ba3168c2d7849109261044207835305b5301e6238c350bf6301a649c48f092224c42608928990b02c41b24b518a0a11320dfc48f092a07ec0df4951828e07423acc49109260fe416e47578eb21d6c03f47558eaa1d5c03f47d9986a30ac2318bbe8fa70cac3a5c301057d1bae12d8b6e84b300f412c46cd97a62da41228c048c8b123c248892b127212fc49944cf8602035c19683b489632c940ad8b62895f2f1424c8bfa894f035c764440981ae0eb2202c5a30b360c244a844038b46166c70a43cb83f206fa168cc1b18620fbc5c0425981d602346e841338622112a098c54b01eb176c3174053808a014c63640578c8a108a02ac4250d5a1b42029cb51169e01240238c8718f604cc25784b105a2014c309861507fe03d2029cb4f16a2011c63d8049190e04cc25882d101e6014c0f98c8a80a7096424b8053008e31ec76b8c83169e2d440248c87026612c416880f3095e324c253805700aa17ec26786eb0da21024098811684b3014c0238c7b1dae320c5a78b510092321c09984b105a203cc2578c9304b231dc1e58c8b0bf61f6479583dd848a0f5e0838c6a835b06b411d43cb808e31ec5a78b510092321c09984b105a203cc0f942d18092321c0238c7b026612bc64984b100a62d445a7859f0b92174c76b8259190631dc1688c8b07960f5c64287d318d504ce0238c7b0092321c5a88b4f0266074c01581ad07ba100c202811687bb0124643804718f604cc0e9802b03e6322c6c98c7700a617242e98ed719060b4464982ff09e10b462e985c91e6e17ec64287d907ba091463541f3826a3aca099c04718f6364c63b8049190e01f403c813319160ffc16e802d022d04ce0238c7b03e6320c0fa8c9300f2014c20b85fb0c361f641228c6b01ff03a408340538092321c79a804718f60124643805305a204cc09a84051906322c25785fb1925014e11e800500a60b44082813118d61b3432e80fe85a30b442eb804718f601246438b51169e1d2a098c05300ae04c409a8c7319163a9c21344098092321c029805707d60ffc2128c8a85a30b440248c8705fa0be403d85d707ca0efc1e1811685a301ec2eb8049190e2d445a780e905a2320c125840885a3012464382fd00fa01ec03b85d705a13cde2fd849910b93cb635186d08fa7091424c87d28e97045c01680f309620b72168c04718f601246438b51169e0b440e9802b035a1026201811685a3322c0238c7b0092321c0268b51169e12bc2588f2d192603cc2fd81170e960b4403f4403880610242da4f35880e3242202c07b00f21012799c1f303a53cc60748f2f825e045a796c4af0962184a753c04718f6012464384631912324417d8ea7080e00b4017811700f2) (ReplayFast.packedGroup 6 0x14fc8014e7f8a6639fa760c30b1d81411629e8a049b2b365403f804b06c1408e1389022a0870c2427a80750769410629f857c89a7134c38e4d99877e10a46cc503f89822bf281ec28505122562814c30707593bde1058ef6a04707ec127501f850e22127f3c1f7053d3b9e35a8fa48ba3174431444a58a821292723c36d1f4937fe3628b508e23149c2648f070e222d426aec6e508c92d462a683750ad1249e2a08a04923b0a244d448f3855a12f46ae48a98a5637fa395c54d06ea3f9a349c5f32051140615382be854b35b46ec8b5084cf197c07c42659aaa0a9413285e1046a1a4c44d850104ce22b2280c265054a178411a8693113622a438e84bd0e861b1470b85010ab21be449a84d30e5614b4811856a915323ec6b088ac914f157c1b148838b221cca3b6c3750ad91d962a585688e571a4c49d45018d2622b2152c28b051a16e42f082a51ace222c6aa901f0a5e1d0c44b88931c2e1c7425e84d3112a1be444144cb8ba61c7415e84bd1c8e0f7a222c1210e550de61bc8348870716e480f42678bc208d474a8d8505121d0c3a0892d091616ec299871b088a099a152c5351acd099e2ac820b0da509966b183830a9604c43a187450c861ad4362863b0a0209946c68267124e126c1be80390eca0a921bdc45d1e11099e47987730ee214ac187837d0ad215b4191846508d2133426580c308423822132c501070604c43a086a50a963d8c6b185e10ede1db4478830f114e246c2dd8d8f1dce249c783826704ca032c1bd8ddb00ad229e6b18f630a0223c418783830a5604c43a186c50d6a152c2e785411bb6243c48e856b1122088c4534501870604c439f8d6d0bc208d40a385008707173c3138d630bc20e0c47b88971ac222a281dc591088a081c29686d28707178481d42a582621d0c32187410bc208d424585bb1b1e3b9c493849b0e36032c133826507060a94715503b846a1a4e0a386930a0140e624d8f07055a105c1ef4f078b763c1a4fec37d13f940de0638e089ddb0e5c7765007a00e283a280c2810a0214146eb503586223efa819ce7d141d254e8198953050a225a819c283051222fa818cbe908211d1e34c87470d2e37941dc862f09fe1132817c40f0be62fa2816c1471fb140ae31d8d68a0530b5c20a4e058abe3812813c37508c926b614289aca04b01d4039827ea047088c14488aca043056462c4d858ab236126bdc9c720362ad248ec52b097a130c48e8d7b06de0ab47d244b38aba17cc26984b28ddf132437742d585aa12ea708c073045d0b4e16982aa84c7098c7084e49861a15a472483489c0b0e3c7024849898636d442486f8a03f152c6de4b5196a20a02391c4c90e46126a7f0c207061a3f8280ec1f503a9406e0e584aca033130c25550178ab207460e890159baa373a809c54b1b9d404629985068a0718b43a085030e7d403e24884eb188d40361428289129d402e1118d8e9feb0c447fa4a0f8aae18b248ec9011d062472501c5270da527fe4ff8a0f06de280a804ceb11fae16027fdc53d0c49356e2a88d5a8a071c6c6ec85029fc70e3c7fd8fe2a00f375438f500599ee329c0ad8c649fc714fc1c78fe2a0070e3c800c31306753ffe36286e6894b010401f84a49ffb12342a983110da53fee76d83628b8f171c7e34ff9932e12fc4ce4ff78bde12ca7fac55b0da519f60278051097507360e6867d0ccd3f762a48fdc9fe70c3c1914ff183961bf2256c549098617742564fef9c72063a764c0850182054476445ff898617742ff4fed86de3e927f5c48d0aa61b4a15cc02f05723f1a7f4c54d1fc93f9e29384c90ad13f961b785688ddf126c37785689cdf1a04362821f0ad607147374fdb86263f6a7f1c31306793f8629c86d29fbf0c442264dff8a9a37fa708c1cb1c213f76261856a9fb70e341b2449d8a4e12727ecc30f08993f5e06a80a89fab142428b83369fa7153c2b54fd18bde12d2047c08f17f10b5602882d500613f3e06b8b669f9b12fc5844fcb89862bea7e4cf2709e635ea5f9cbf303a538462ee8549098612b470885fe9f8f129479381ba9bb7373c1dc8dda9f8b0234053468784ba087c34086869dd3165c7744fc381620d821d1c4bd0442160a1cec3a307393b9e2648eaf9d5e04c26c7c54b0a4e04c42648ee68d2b156410586d30d2a1b6c6c782809e073c0c2b5469d874e1a72002c12300090066273801887a712441e94df5892237d21e2c45d078938d62468e349b7b14a46de400185d2000216fc47105bd03f609380fc9edf0b947b74f5980923d62358c30f0d613cb61748f2c93ab039c4ea4ed9817e3b622bac11d0ae93c062ab8f008cd708043354fb985ee3ee27dbc1251f6d3e5e05f8f969ed302fc7b44f6585e23d92769c1231da5194e05c86529d830804760419988b60662794c3051e51126e293849a8dff154c37f4fc183ee06f266ec0bf19b931be0658c6e9caf171c72b4119823604627d6c1f103a5014e02180529e73033479c4e4385f2390a049c50d01252fa617c8be8977700fc5dd4d5b891a356c6f8423984723eb215dc4e105753efe0a3844a9c3b07f470e4f2d82420a8c1f782b51e5a1092758c0d70151043e2f984b8800301241f78eb11eb20004333810e9f7b011409081c28bab06ec2ea81bc9f7704b40e14fb9825a17ec213464b81aa2d9a077c64b01dd3ede12281009f6b)))) (q (q (ReplayFast.packedGroup 6 0x162c63a44b780a2012c1898347102214a425c836306d6119437386e50d8a376431c86230b163a3425b44b9868e204429485470ac2207402a863d1be21d1431d846702a61d8a25bc34710220144027804b06c60dac2b484bd0e3a12dc72e880889431bcc02a43838a8e157c316880b102108ee78a88111cb2201420b823b10060e0c3ff837d09410e0e72c806900ca3c14221423b9e2a204411d8809082e207453c842b10290d1e2af805100960c4c707423b84760d1c4088141079e388a1a3c23b1cb22014711842b08a6200c3ff876307720df41c18798847715042e6848f0c3e39644028065003e00840348417102a110c1fb881d068e204425c8ebd047512e6229880d0ffd0d1e01085410b9a411471183cf1f8d08761868f00821f043c72c821d10321d8c14a8798843b01a41a1880500c6007c00e8e231ac60f443ff83ad1e821d8c0a6836d18c2331c0aa8ca4821f043c40c834300d2018c72c821d1ac60eb2087c8090b7e01440278417103a0d1c25c88150bb637fc3a086a50bfa12f4260810f00a912e61a180631cb201a410e83b3097220221a3c34300c63964034821d07662024032804f068e110a10ece851032087440a8d3d0e5e355c40e8dff8aae03d269ecdc5101108764048e851032087425cc04f068f13ec02a8e13103908764048e85103214bc2458e59100a0144027804b102215341ba881d1bfe01542f784b9097a2d446448d3d1a161ef43878347043a35626ffc52f1be212fc6ff87429d0b20742ab8e59100a105c74288150bb6358c31687ff20561d12742c3431cb210ac22f4e5d897e015272cce5908b6200272cc459103a02c44014e4f8622376a1a7c55f0a1e0d3c2bd4e0185fa0c1c1af4dc789ae3fda4f9c53713e536f601f8f76906701340288414906320cc4188030956f0fbc65d499f84963a1249cc49503ae2f8a3a3c939133e0a2455b42a587721d1c15282810e7e371a25dc3b91fbd06b617d82dc81e712442f982d70ac21a4c2da84bb01e606b2454c2231151280e2458a029543124424784f0931f14d47f9492192422a84144898e9b67122c10390109b6307ec0de4d99811a00c26c0c5d7007e00f412a4ab18a9a2ac2679c2ff05b514ce245853298c7069c10746f18a5e1bc46e24c219a2e12646814ab599e6057c6314ab384ca294a557caaf00a92ac62648fe4955f09945314aa79bf6393a54eca8d04ca292a522cab904ca299a389c265148914ce29987129527155c2ac89b692c70a244b14a8784ca235253cc5db02623a8c7834a398bca24524f9c2051ab127361058ff4937f152c3194971897e1bfa471c0dd075d1bd62ee852909861cc2256c529095a1bd4311486b8a9a153c4e6485f886e172430b480d8262202e1be8d828d530bf416e467b8a963bba332c5350b1e161c610873289cb0c247c043bb861e376a1c1c539013a1ac202ac05515260e0c55a85e51cb21cf21c1ca791ac62acc4b8829511c502c618885571bb501560588055153a2ad41c18aa70ba60eec5598de114f2113c6cc43bb87062a9c2e98055153a10a41df83bb156202c455a8451073236641ef8aaf14f20ab4098852b06de3b9c3a143bb80aa2a7421785f107062a9c4cd8dbc87070e0c02a8a9d08a20e6455785271e190e0e559852f156a377c0584055956a0e0c55980b10cf6015455883eb0776358c53c43bb8bb618b439f8dd906221d1431d874300361ad41b6885f0e6635a4225834907760ef420f808705961aa432384e502950156058838315662ad433d83eb1472179c31687430d6a01542298a7911c613966c0897080ab179c316873f1bb20c442e285f70e3e0eec02a8ffb155d01563a2863b0e86006c1ba9027069211a417482cb025601521c1c0b10cf60e0c53c8ab509ca2ac4332872f1aae18b42f38a388ccb37746e28623154e14a477a8aae89cb2ad433d85db0c5a1cfc31c89be87072ad46f080b081bf39741a440b194721994559886b155e2ad42f380b11b8629e2058ca8708ba19ec3328ab310d62abc55a8383156217c41df842b08160b3c20781131472179c294880b101a36fc3a1873f0d8a18e46e28623154e170438e8d7113e612f427281b90ad615a403f83c504420dac05881970142037a1c1c383147121ae55a8a390bce19ec6d88665156618e46e28aa710d62ac44dfc5b91cee25c2435c5d30be210ac4354665950e1174332855f0a7a358c4718a7912e240247004665955e28e455a867b0cca2ac44b889bf0a5a37dc11187431b1e1b14553856b0ada150425e871d14f20df46d98a9c8ccb2a1c22e8aaf156a19ec33289711472179c54e862d0e861b1429689bf044615b41be8f0514f1414e09f807f05fa0c1c1b04dbd9b7a11643324f0d9b7a116455a8aaf0cf6066c7118483090a2a9c20b842f06d62ac42ed8f0709923c326decaaf156a2acc33d905313e617046de5053955e2ad4559867b20a636f66de8a38a0a72acc2dc8e7b1561414617880c3209f04ac0f58e089c370efc70d467b937e156455a41ab83e206ac0e7466588520efc22885cf0be2388c411847f0c26102c17d8daa801f199433d800ea09b020c056504b8b8a1892824c313071e0cda37bc6f70df1411e0128073020d165639e83b90b2919be009866f0295368e6d18100a01f123c80742b98a860ae276cc2e71db1397e22b8e5ea007) (q (ReplayFast.packedGroup 6 0xf161e2815702b22c4228ec7d30082144c28d85af0b6212440288be90e16288c1b283db080e03ea1e2cb15182630ec1ed816116a90456289850b0af5026628e851b013201042d185af0b6216a424884950b3601443858a23022a0f141ea83c697c7304c5bcc0d316f230ea5d4c3ef17092de619980a8960f185c582c513091e142c24884eb1c261602536c48f09260c0469e4a5f94be310a532cc27068a306a378c5bf0de112e62478493011a0ccc7348f8c81e3013407884b894bf05a45df49e798260f6c61d49658b4616bc3fdc04d00a210423fcc04b1cf11ee618384428c7b035c19880a8835b124424981ac89731254249803b1b3106fe0458bf88277130425f874680331ee409d84b90b46166c0df86150c2e0c2c3fd848f0b62142c2488d6b053e29bc09f80190ff213ba00cc5130a16160406d8018897304ec3dc81bf0a2616c4285859b1ad629bc31e857d0b0212e43fcc1fb04a2259414889e682771ee43fc87fb037e168c2d8848f092a166c52f86150c2e18940ff84e7045a01fc0de813b04a230344f34a5f8b36142c6b58a6f091e06fc2d884950c7a08ac4b281bd052209444f3463d892229942478a5f0c7a29b2312c5a3091e12442cd86250c2929a624884951f591bae3758ba8944b19c40c649d7891e12542cd89a99f8209424cec99d05260a14560499d92860a1c47547b98f72166c285899d138e0a341448d6b135126764ce88ea93a32dd45c184a916f12676404859b0a1635ac4a1480985162272375c6eb174120062858f3c8f731ee4248849503ae20045f347b98b3606fc248849503ae142c6b587b9053e05d45f181cb16120a3449b47b98b36142c6b581bf092212540eb85b1091e1ff4128880903961ee45e14809892226741418a24900301540e589c68eaf3a3444e41bf837e311c57e81bf0a26123c28584911002202414b857d1d522c14534827503960f2c3ab8bc290130a5c400850b037e144c2be89d69003200413a8b070b36142c6b589d105222022773cbc9182d2c065808bae9d53200424784910e8e40fc5824c0b98160bdc17a8c2298173aa461947d3891e124c3e94bc9985212a45ef4b01974212a45de4a2b9456311a57ec491092a3cca57dcc0b09322f22515cbe70952307a4e8c48f09222c024d7cc47182612645ea478396d63bcc5cd475795fa1e0c51541bf9dce09d40df87571dce09d40df8491092a08040e9848f15f62f9c5ea81cb135e274257dc48f14be3b9c13a81bf13ce2f540da89648eaf123c2488afb144a1d5c4ce40d98402168c24784910b3636ac06c8e0e935f26bc0da89489dcf124424784eb040212e4289850b052e160275ece8d1352227414689789d1b3a34560829511d53a36145828912853a1606a8e5d9ee6028a72cc30b1c251b5636a8e2382b605445aa4e1f840212e2709c1ff15412f1e5e58b19063e2f1a607c51b091e142c2498a21067a0afa3dcc7b9181e28ba3dcc7b905220a2c4fd4e0f8a26142c2c04e0384362e8236ac6d516ad35762d1859b0c2d34fe5ec84a917f934f619682be97b72f0c24c8bda99e7113c15f4bad975a2e7a580cfcd1601303e58081b513512c1e2478491143a12fc5124ae18a921534570421397aa2fdc1098b2c95ff168c2d785b10b52166c0b68167078d202e248849319e5200624888009013123c2488ff89003200426484bf160d200624784911f962bfa3ffc56717ed1ff624784951f811e0e0da89a28eaf06d45ea46f5979e126460746f380123b4a31ec4c1201d189630b830b0e49180e18584ee8a830c1c1d944b986122a8225bc3071c3d12ce2948dde894305a46a943fb99ee353c2318d4887e31e0c14787da87330a4414a8756870710ac30942d58a6a16e42618f0b18e9043e27384e900fd018616a810f100a0184028804b08a2173c1c188010c4a14247be4383821e201416a806907320184031805100960d0c6b183af04750b561f8804b00a20184087880505aa0e0c11d880087e3043c402847700c2354a1c1c38d06c10b5616a8818869f16e437a42d585aa20443ff810f100a01840318051009601a41a7880106c211dc6a9434f86860dbc1d78d4a85ab20743ff804b00a2018408788050d923784400423b9a96350c1a28c90821f207403084170476200c08787ff00a2013465d8d4307e21ccc6fd86e305a9043e0878d63103108ee030810f103208ec2a2834f106616746b5434f80c20144027804d082e17642f985f100aa20543f08df108a61d0469f8d0d196e1a94254825b0c0508ee3ff8061009a105c16a86e50dc608ec6ec8d5710021ccc6f883b70d26015216ac051009611946b4836b06c22002087c10f0ffe0184028804b082e0b54400836106260dac1b484650ac21b8c250881c85ab043c3ff806100a2013420b8311047611941ba8811103a155c6ed8ddf1bba200c2978809096601546f885e30e821a943fe871d1c06205211dc6e50dc637646ab8d771039043e03080510096105c11d836110020db4087423b882e0dac087c4b91ab9018620b8e59100a043c400823b103212dc3ff866500c20e0c40e4061882e3964402810f100208ec40c84b70ffe0144027801f003a0184010804b1b8212e4372846506d60df41b18811069e1cbc6fd873d10060fec16a881d1be201521a7ce6d1b8a205440484df069d12e66ec86390e66) (ReplayFast.packedGroup 6 0x302c247849307b603646008bff163a2d6c23180c9066600d415f82f917fa012402b863f07de19745bb8ed101e22e2a06ccc1318761f4c1ed81e701f200142d1859b0c3201744528c0b01b230ec60983db0fa601742638c2316c22c8c06484b903a618fc608865d1da1131e61d8c1307b61f4c02e818b0bf6131c2318f3516420ccc25c8e971e5630443ad80e581ca3d42263cc3b18260f6c3e9805d03a62484064875b089e3a5c59041e78b46166c30c8513091e142c24880350dde2d843fe85fb0afe216a06ccc13187603e400285a30b3618643e98513091e142c248804301b217ec42e88690af604ea06ccb2301b22d1a0e9cc3b00ba304c31f805f0cba1abc7dc8b6116463b4425c8b9081f3123c24a81d901f207b40f381bd178903e60ec8491092a30140ef81d317c9001607c805d0182304c61d87d31816131c28e83db000a2da228ec05d1826056c1ed8b68898f30ec02e8c13098e14740ad83db16b514766098c3b0fa6131c07c805d018200cc2d1859b0c32229460589e70fba2ff2263c0f900ba168c2cd8619114a304c61d87d31816147426383db16c1131e02e80c10066304c24784930bf6248426383db1c4a01245ae451d81f2017406080330b46166c30c88a5182630ec3e98c0b02b6279c28e85fb0efa1a2228ec51d1831279e247849305f20afc2278ea681f301744528c1318761f4c60584911e6e3cec4f38f3501f230040f6851d18321c2c203857516f914760f6805d02b60304019848f092a012431f865d02023edc11e81c1179903e602e8c1318761f4c79d89e71e6a056c79b80c100662294605846317fe07b428e8867182e012431f865d01f205ec5bd486780ba304c248870b080e15d45bd451d80ba056c6098c3b0fa63cdc060809b092230444338c1717d20d7428e486781ca01247a8485b90ce04ec42d4a2396323cfc58e4a1f9726053c5b14a1985e60e1c71084228e13123c2488aa109de17dc2b18708942b04ac08e8b7c920701240238bdc914b04ac0948c008eb7032450c46ef806a00dc5ac465f98663d2460e45a9891e12445688ad309922b32278c8cd04ca2372097c491142a04bc09d84c9143d03661998e9680bb017406c8bbe82d711bc6214165891e124c1828cf281f71254249804b011600c42d785b102d6059407d412f892204bc50a44c785f233ca1e2c04b07d103660b88b4e813315ec513405d98260f1404c805d01b10f5629386ee80bb304c02e83d4822b045432243d589220d0c5f4817514c9099e61483451839058e4588265116503863b1877f04ca1d7202ecc1300ba1f4c180848f09260afc53680e101b60d0c2d7859b07c611f41d985130b62123c24a859b05320a6c82082531b6203a6606875a81c301040558afe80bb304c53680ab0082017402680e902c6288a02ecc1307aa123c2498301057e0c74536849106862fa42d185af082201743268f9b01c22c9a02ecc1307aa12441a18be9060229b4020826700b90f1e515884080bb306c593805d1861099e1ea849117d216bc2d1841101c311d422f405d817200cc71d804305d201747de872505322dda02ec13701b6123c24a81d900fe013c02e81bd0a41017602e81d905d2123c24884f10bee2ea421240d989220d0c5f480410b4616bc2478493175e0d145d88bb9060229b415f8b17063a00cc05c8f9b0c9a197c71d80d907aa2ecc17480e116de10441f78fbd024224440ec8425098e17dc5508bbc81c302ac02680e902f6288a06ccb5701f206145b74099878a304c0708099175e0364247849305f20afc248870b17d202ac289851b06ca101c5b7826706662ed2133c31d0a36142c58b833d1f360f6c326826716ad03665d7849117d20d4c5dc40999826123c24980d9060229b415f831d0132194c58f4099891e124c18082bf09222fa41c7870b063a29b4055809902c6194c6e8842b09d6191459540d98156304c289851b092203645f4870b08ba0d9206cc0ab0a26146c24783631206146c28980ab06c6123c60985a9060a01042d184910ed2229427880d910a2304c1828769097a0d6c60783c6914b07fc0fa8beb17ba086c45245a98156144c28d85a906c63074289848f0a1612444828a5f120516a6289851b0a1612445f483650eb215ec4f88a2681c30f1460980e118562de42478493060216a415f4b7994da2cb20d9c48f092206ca392c2e91f7516a618e8652836715e439240e185820f1405585130a360dac1b180e118262ed4160848f0926240c0d984bd060a28841e3c6f1121506ce2488905091e240c289850b177a2c0425f890714d215fa070cc1316f2304c1e2851b0582144c055836b06c603840d983cf02d2168c2d7840b02c60b4447f41b38922241424789030a26146c2858493067a0afc1828a5f1871038628d82c10a2602ac1b5836318261da4020850b14463664070833d17c5038660982c10a36144c055836b06c61da40208a231b32168c2d7859b0b6216a41e380e1017e010c1e781b302de30c20d9c16f111a123c481849516ca3d9c0ec81b3037a2f426ccc2c10b4616bc1ea80e9082223fc1ed8c2f07de2dfa5f1c5af091e124c2cd82bf06060f8a52fc4bf0af6241a1e2cc1314be0f145f18bb5091e124c19982bf00ee02a25f1cb170daa0f6c5da43c594be304c5f18c3b07b60f1269ecc070e8e1ffe62387ff1855))) (q (ReplayFast.packedGroup 6 0x16bc08a841080b7016c5964059965a03146158059165a030c05c80b7060e06fc09f81cd167e012c0d981d307660afc0f3801501690afe2d185af1d8a05cc20a41e78a26142c087857c83a7073459680c301722cfc1ac8bf0839b06fc02c8b2d017207340d98b4e839b0a740e6810114d227440f381d3169a2d0c2548b3c83cf29a42d8848f007e00f46c081e7031e34fc7a687d083cf16c46c0803d007e2f943668c0504b61f320e6c101060e16c4247849114d20a740e681d3007e00f44298d810fda1f543668003055a12645ed84af04b62dca0e9c04b020204fc18385a30b5e166c71386151d8a10541e283591d850736001848f09222ccc5a68b3d1682096c3f78a5b0fda126471381f7167506fe02e8bbe80b32cb402e805900b611f423b8bb480b703146154059965a03142d185af00b21044207845702ca30aa02ccb2d00ba06fc0e6805b00b22dbc23d8b7e80b72ecc23d8c2e80b31184061805d00b2016c00181d3174a2ebc0808a6905460fbc58082cb0d4e1b2c21141d388f630ea0e6cb2d018a01745d88c2508de309a0dfcb2d017203142488493035a0b845a2835d184d045617d8dd080bb016c05b8003018202ec02e81151e8a2c3c0808a6916562c6c0d98b1f054612a40df8b1303ce2c5407381cd03a60b2c1b38e1483a706cc58f8003055a146c1f78b2716460d64238830707a23d5a0e6c115018206fc589805b1e8a02ec587805d14d22c6c0808b2b03662c7c25481cd00060a8c02580b70b6212442cd8b1103a60fbc59183071c3a1ff458e82551632091412d89e283cf05fc59341d39f2604620e6c003091e124401f885309322c620dfc115018202ec5878183164d045605d8115169d06ce1aa8164831f000c1568afb09522f6a0bdc5e7046a0a920b2c49109263e8208ac1bf00b9040618481b281f30a8c163408b839a042a02ec0c717ed000e6098003079e30ea002c2e71c0d000e02e8c13091e124c61d87d300060c1415f83db063a0ccc00281ff01f2022c3848b6102b62c8a07ccc1318761f4c0018305091e01740c587d9092628840b284bd01f100166098003060a30ec3e9848f092200147078daa81f3246c3788922800b304c61d87d300060c14002408b9642056c5af40058b46166c583400380060764002848f092a06f457e85208007304c61d83db00062d8402e8f53000a03e40e98c1318761f4c61180c9181603945c8808b09722c8a045c00300ba304c61d87d31ea62d8461180c901f200d46198c191d7e19d404584c681f3022c02e8c1318761f4c0018c23019200141308c0b091e12442498be905f20d0c15f83db089e0c741998f5316c20e1c59181e702b61b043b781c28117304c61d87d300ba062c3ec4003982630ec3e9805d011601740018463000a304c61d87d3181603e40e9812b091e124c08a80350c7e017c718865d0d061abc0bd82bf00ee0b340728425182217dc0808d7f1641040660b815b1da615d4080801116f608f41658ed71dcd05ee6098c3b0fa60174231831d06662c840ad86f3013d045602e8003182630ec3e983db1e69036631f8e310591000e0028c1318761f4c60580f903a6036402e812b04c2000c18e83db0a3a0e240f381c300ae19d408a8b1116a62d940bd8e23031d04560e9812b04c2079c712805701ca2e6c08a815b163e0fbc589817b164d04562fb8114871330ec60987d31816001407c8493091e000c18e83db0a3a15fc15f807703a6036402e812b04c2144c28d84b91d2e02941b18081071200d407281c3171a2cd432a8f68871304ac2478b5d16aa2cc41a28f970caa196c71d81c30d42108c2138037105e0e241f685f9093915fe0e9805d0256304c3e982cd16be00d402b451d98261f4c02e875b1d2e3d12001cc1318761f4c02e808b1876304c3e98c0b000a036407c800303a6017409582610a3a15fc0f38b2d0c7e38c416485a907b62d722d4c7d307b62d7c5aa8345166205fc5b2457f98261f4c1ed833316be2d741a28e971661147661d8c130fa6302c00280d901f2074c02e812b006a017c0e186a10cea1474596833300ae389416685f70716158c26185a88a3b0174263c15b03250b260a88f8283cf00d401b803314462c420e9cafd1205000e02e812b18261f4c24781d303ce0b341c386c11c76109c60f86ab1d7e000c16484c11096113c41042cd80ba04ac60987d3182e01241f78c2716f605ec5c780e507b62d7a072c14f01c9079e60987d300ba022e05b875b1e8a022c7c641d38256108c36586a703a603240638c1717da0b345348bc883a7108c3688a191eb2305a07ccc1318761f4c02e848f0922124c5f482f90e160d0c15f83eb07b60c74199844f03a63d1407c41d39876304c247849305f20afc19983db0fa6017479b84631e6a219c59040f98256108c50c86af16422d7c019815b0ede017a06cc05d0256304c61d87d3091e12442498c291e76032406c8be905f21c2c1a182bf07d60c7450c40d980ba04ac6098c3b0fa63cec06c8b2b0a3a30a40648c0b183a0124019868881b33074024805d182630ec3e98c2901923cec0958c0b07b62da401a81d2800b304c61d87d3181601742478493114a03e400280d9186630a45958f3b01920f6c1998b69057e00d417c8c1d0092074e02b863f0cbe19740788ed1173103666098c3b01f2001402e88a50fa6) (q (ReplayFast.packedGroup 6 0x173c1f246f186be0c2430546ef88ca3ffc2b446ed84463f4a375c107005606ea155c02f07820aaa0dfc25b037d1b5e2f8842f13351b3e18083ae8d9b1d0c00d82468b9b173437f439381aa08ba0ccc19b08b60664243839307051b2e22c82f88d83088414f465784fa09ec32b839d0911079e308829e802b00540f344b7802a12da087c015021d161600a85848d5f005482946ad802a36521cec01507391a7600a869c8473005411c4683802a3c7a32dc0151be9195e00a8dba8c3300543e7460f802a1e9a1f4c01507d10c5e00a8316878300541e045fb802a3672018c015006101fe00a807e8bbf25a44c1828d111917366dc8bd68b43075473581f50c3515d624585c304621c62002c049000906fe07381be8a63012439242a58bca0a92293c527156113662af84d8848f0dbc123451d892224e2256c5b9095903e617280f889f7152c43544f581724132128c5d704a1095e2eb825684a7175c12942a9877e0aa2272c045197513661898fe286f315341bc44bf8b761c8a000c12100010b7e18482de895700e47b744a98a563fb2252c015061607fc71340058192001224dc6d718e9105609886ed09350fc6031801d01450b361df842b05990ec6284850f06c50aa6028804d085617c420842558bae09520d5c3b9200d005e29f85f909f6124404985a11e36005c0d582a91e450e6626d8530870700546c542c7802a139206cc03301b1003632b86ad015e003416342b585460b9415a42f9877e17c436742e180ee01d427942d389560ec41a442cd8b920f8a164c0c105910afe2ef841b1e0d09b62a686c500360dbc7244247861a15341a4424383ba0bcc09680cb00ad06f60ef825b04da3dfc08841b58be217241c141a9805200b40a6407181a23aea037c0150b4e16cc41982d3006101b61be836f150901ae2e284bd097e184c2f780548083005403f8e1d03fe185201fc01501ba361c70e8614807b175c14b824f04a607dc0d481bc802f14fc2ae839f09b215ea00ac017002a206a00bc017007a0a343a7403d8516005e00b801510fd00ee29a8ede802f005400b8d63104d005e00a80170fbe0afc431803b007e1ec40da82cd18b5005e00a801710f63d8c15f886300d601bc03890451df213d41da8873104e132420a4017802a005c28e87de802f00543c5828f0f61005600a8017048612943d585c500da0fc417082f90f52149c1cc85750ab200f401d8041048e35ac6278ca30a8a12643cd84a9063e183a00ac4a5002a1d3a252c4a5073115d63eb82230f250e661f882e100d601bc117803b007e0e643c9849d9a06085c62e439980d60fc4037822f007a00fc6818247193d0be6035806f045e0afc01f88570f4a1f441118d03007a00ec10b82471899090e03783f100e2005c15f85f709ea176c170806d073200f401f849d05f2088c2ba87930b76132475782410486326224ec3f1101e1f5c142877885f30b841cc82f91b1e15d217cc017057e0e646c782f905061f42170c3f100da15641cc803d007e093c130849d0bb617343f882e10f2a16ec29384c904463c0a2e6c3f100da0e64132880f0f2e402c17c449d8a3a1eac24e8812802f173400b83f100d600fc037822f1a0517361cc83f110de1734036401787320fc4437806d002e173611187ac802f0e6401d801718ba085c3d6401780d60fc4037822e802b00ec01f8c5b007a326c00b801502aa053466044a5807600fc59743f19e2a0e6401e803f07e21f6c12787f504ea205c132887687e30e64252823d07e112961cc8f150f5901b603687b70f76099428e87c480db1ed41cc87c7057e1f0c03681b50f2101b6036806b002e005401f806f00e21eec2528754895317ec3c843998b9a0e6425487928bf737dc3ca43998b9a01b4035806f00e20e622e6c5cd05160a543b045f98aba371a2e6c03d007e093c3ca82750f5609943cb45a99b7e16666d68ee48aff175c72845758f5a0afc3d245218a7a412a28ec03d007e1662280c5ef098f135c30944b98b7e31d2257c4170c2512a6149874e894b05340a38cc0893b0a243bd44578e8e109e2a583ba884b01146c84415807601046348d39063e35321f6cd691ae637fa1e2c58f1b7d0e263978d5702610e1e2458e3e86cf16cc1f343598b2e16941f342f9900e0afc40b42e18fd60afc3fa42cd813a1e2a165c5291be50afe2e684a483a70be428041cd81a20bec1aa8f5d05b506fe08e8eb28367272c0c6418f950e24fa097c5e7118d04562eb88b30b9e23a4148888881f7377c46d405981f6016476d8eb10662045414d81be822b2fbc05e8b4881f706fc14c8115037e016401d8003055a144c2d785b1091e142c24a859b07ca04fc07d818f1f820954606812f045615ec1858e84825f063c24784910c4a13ac0978b4d017e30a208ac1bf00b202dc08a8f91026e16c424784950b3602d408389a9031d04560df8059022a02d414e818f9e9e2cfc05f8bec822b016405b8f90816b00ec24a84930ff101665968059018602e459f805d174a05cc5f8405b80060ab42d7859b07c9016602d8059016a06b459680b900ba000c156848f0922040408a8a69053a2dbc59b8bb3177a2c045d783ef15d62eb40be8f3f0daa244208ac05b00b2017408a8a690b4604042cd8619016a06b43fe8c07091e124452e8a6114a2063c32f411594d20a6c37540b58b46) (ReplayFast.packedGroup 6 0x74c26a82da8c83096c32041278246049a351c0bd18e11986091818c824f049c08d8caa876b02bc3288a248563035c1da40e58a7e4122003c1231da2039433080070d460ac23d4c123029e3e2c76843ff85fa0ffc09a84428f4f00e471547a587de21021a0c50b0a360cea07cc3451f2e0d0407c479b818a18dc0e186510c9a3dec1b6809e8f2f341c0ee8d128c57063471c80ac831f063c474432f88da0cbc315479582be312a18fc5f30821004673e80f48017086c005400990da0024008831e8f2731fc1a28d188f2307940f48d02893b2cbc24e477b84ca24f215bc27510bd00c615b80308eab155402a46f18a6e0814188855b0de21b4c36d87370e3e162c73b46f18b2216246d746b79b5a39da155c2ab00611a6e3b1828b0f0d171621786dc8b871d546ff45758aea1cfa190c52b0d8a1ad419088f30ad116561be830f0ada1c3c6ec88831ab112de02584b686030c0476641a7834e06ea281c51b0a260d8a24fc49f1d6a3ca2196c32d1d6103f606b83011f0d038e1f780e301f913f603c8e10854b051c15244ef8a96097224cc02b020d000612d800087a73e8c1f243b788c6331a136c5e7110d08ce0ca81428463338469584631a5103b621583bf0be203fc0768e1b082211744054109809e07d403f406b9952053c67c402f805e0f4c141806b11d600bc14783d280d700bc08483d3046217146b585251b1a3c447b1806b1552238454d809d09ee0df435b8ff280d70a3c46f88e506fa26fc34d806b0e85042614183d2805f17141e98231093213f414282331b1a1c8c2e1848b005e35ac292850918123c447b18891112e221c1be8595137e152c2f3869b0a06223c3a18109082e0edc2f8826d06f613ba2a2ce4d0ec913f624c823112b6179c78889730a9618bc3a1873f0e8a3d8c35a8dd90c7625b427e8888893325e4017849887a708c4017854512962564187802f0b8a18a47b1894f110a0f4c6f28fbe8ddf1ad46ec863b09f91516118802f1e223d8c2a286ef118a0a244fd46ef8dde22ec14489ee8ddf152c18784f7137e379431d86b70e861ccc22584fd207622ca2a2c95313e908c601785c5181208c42a289e9051222d234dcd83137d163607b85b51c9605322a2c02f0b8a3024118894c89df22dc446828311b506f634d8d4a805f17146b5850b1b1a18a413a85450b4e3ba4129810307a2186c6d88027029a09d42e286291ad6142c2a285a704a60f4430d85ef1b1a3c4477481fb09de0c246048db1004e029c411802f1f1e040c7978bbb0bb23d8c28785090bee1dec0de845f02e60ec20dec4bd0de216346a28d3b19663424693811f07de06f22c6c77d0dde1c9c2c6862f0e86385c3c588ef11da1bfc47a478b86fa0db4483477d999e0564633477b84ea17143148d6b0a1615142d3825307a2186c2f78d8d1e223ba40fd84ef0d0a0a7a393c91f11e20dbc48045958bda165224cd03d1139085e10b84990e451a1603b807d045d12d62f88e1a80db01b47438a9e80db01b453a837514e109866618cc70ace334212ec14703a108c61188283050a222a118c25d046228c212ec9670ef6097413087430d0228c402a8ff1136909867888a7a84bb363453b85ef0ef61d0434287430c86171473f84bd1ad61c9c2848261096a07145408a310bce0972035c4170c8601ac73f477b8efa2a04141877a8efb3c4431885e7137e290a3bdcf1112fa26fc4c04779828e022a3b7cf731eea05321adc35b003a3e223b0c5570c5e2f5c6f885e7149d042639f8dd90e821a1444288951112222c119873d111e0424443475b8742366a391c72312dd1d563a2863b1af91d3e1be8e9c8e471c8c71989948e4b06540cb810e89fb0c3c295837d09fa112a391c9970e46224a21fc19f033a1c94087843f08fa1612392c19f033a1a0c08783a71e411c8e0a38d6312f60c3c2258de509ee3d8c4c54719851e25e2377c925127a0df447e464f8706208a315c07b1cc9188e0fd820104a90e1e11983868b1b15442a589d28a7b094411b81ce89fb11a40a88ff289eb15341ba86ee889313fc27e8e40863f3e1418f864e8117112427b400f89ee18c43198de51d1d002e0ee800f0caa02b4004800b0115097e05c8fef09e904262f385f10856208c1df81b504c212f412f81091c6913de3a286310e8a18cc3a289bf1d1613dc2ac85e71361141e17d83551f5113de3a286330a7a13dc28387450aae18c46aa85e50e3114f628387451be2355453144f78a0e13da140c235028e0a0227bc7451d2613da283c53d0a0e18aa2a2cd8d0b8a187c2a245078e461d146f889bf0c463c444cc85ef0922171430f8d8d0a0e151613a85cb0e4e0f241e887250b69141e39186230e8a26fc78885c51ad615141e985250a0d13762f784dd0e0d141e3a28507128e15646c489608a0f1d143a78559040a18bc2c685e70a0e0c3c521474f91460a3c4d543d38e4611843a28df1137e188c78889991b1a17bc30f895304ea172c41188511bd60f241e8872707a61c9612782371b611c8e3118745137e3a4c78a87468c471d14749872309ef1ce431886331aaa161c27b862314d51c8e3a289bf0e721c8c392874f1bf218c4319858709ee188c38c8a668e9f1d1474847258e8a3552391c7451aaa1d1431987450e7213dc3918e890c611c8e3a28df114c51c66529886114951c261cd8c848de7))))) (q (q (q (ReplayFast.packedGroup 6 0x277648e8ac082f717b40bd81ab15191f564ee828d151e2aec55f85290fa9279e2dc89a693bb17b473886859caa02c45454575850a28b2226c44d14de28f452584ef97ae1cfc6ec84ba889b0e1c226828d147d113622680b1146511362778e550e8d0e1e1dc86850bda17bc2e48437056e184c26a89dd13c60c442ba8147089a0a241c386d88aeb17b45608aab0aea27e24f1ca8d050a281a4eec9d31c1a379439c87451b8a0a4c5eb8a1c93a70a4c14689ea8aeb15d45eb46858bde0adc3428a3d050a2792342c28d0d091e562a18794917715847e845858b0a22ec448c02f112127466ea8df0939715641dd4795857a174c7e345c18b82394a2c2c7c90b0a2a942e787950c4e2a7a3cac02f124204c439f8dd91ac61e522c2c7c90b0a411480645858b0a264e14489928b0b16144908265123613bc52644bb828e12ea4dfc3b92059256648d89208b3316e42cc813091bf161444844498892074245dc5851242237c2c28921117616e4146895893632d9c03549918e76117a4b6ca1f176921be5da886f17251f1e4238cde8f2b2a4439e8a7482b72ee45b2815b164d01ae0358cce8acf0f446a9426184c21f1c0a885668a3b300c5a58bf11702145c28e4585805e1f2228bc0bd0f2906b628981ad06d1143e2af88a50a1e38042c2450f8a1e145c2bd494f8bae094c2d386149027051c55241e983be07a4682474b902602e4639434180060ab41a0460d80f601cc1d943b7876e32fa0dec1bd19f1138e27184e100fd14ee1c7855f0a761d2a303c60d0c0e16d2487c34308bd237e49189251caa243a3e4c7c911be0a54146896c91bf26441448aa282f7051c0bd489191be24823e4c9231f3e2242148c94f13620a443e4494f942227bc145894e936326441418aa2935b00e401b8cd683ff07fc11748a184ca22824d5ce5509e126a66a78cb907de3502383c5c90e0e16941ef499d91d2230c141889a9337239449d828b112d265e67b815f18c9265667b815d194d254e4a98973051e27d2466c5e50bce23324c5c5290a5a226a45fc99d13f60a3451746858fa2277228fca29117e24ec14388e486db147c1b6420f8d0a3b320d7cc63041e06bc12849838b96169c6ba4981933a23121cac39b072a25f2441c537110525f61c1861b0af20a7a4a5c295129525ee145886892df0a2c14888b28e2729fc3898ad8923f23a448f893e92d322b44d689c492c32a4453a8427153d09e628f8af684ef09e413b43a5874a0e7c03f43b581760ed24afcde509ed0e1e391838712ad25665488e53154922ee45d8aa286cb143c28b858081233b6c0538eb101220d923bdc77b0e8d25367318dfe928f0a3457c477b91ca1dec4684155999e319c0aa8ca892732bcc54d826514a9247e5438942917722ec57c491b95ee2a7c1328a5692230a244af4903851e25b246fc925119f233c13288de86db2b5c1b68ae4843731ac10d8c9c9203144c2858b050af523d65528a130506264a479c1eb03d234c2478c30b060e160a45dc26514b11f763ee84b70b012296025805106c1167e2af859e8e131c24287870484ef09dc03f48939aae35da441c52f0e4521fe00182ad17a62ef46148b2b17323dc45c148559456215208cc119194121ee43d8cf88fbb012c3ee487388aa0cda28fc51f10e60dd4561487b9952056c633451f86fa21ca19dc50d0a3e0cea333c90d1212236c13288ca83670b9c704411982b6317a006c119001a199a086c0e703660432429c0e71c2905367358852812f025c0a647098abe1c22376c52d0dd90ce62948b508237046c19c47598eb2218a24fc1fb093d21de2a78e6e807f0c1c01f40f388ba03ca169c55305a5036606080d885ab152416a487395be0dbc565486f82a22c92436cd63015121ae28a851f06d121a644c888904ca221a433c0db0765218e28d851306c9217622e83608f1f32443298c6681c303843c7485b9996054c67a485782a62e52429c1a503ae08dc12848519dc615b2425c08d01d60532417c275053d205e05f80cb18fd002e40b800a890b113c24240c58186031468d48278a5214ac47d482182be0574627481f88ee0eaa40dcccd194e05546324817996a342c12d8d28902702ec0608c48901f33c4630815b1949202e6708cad04b6336a092c11b024a32c2403ce03166d1eb608e812919611a8e3d686a28017346c6858d29196a322405e811f00151fe647d836f12151fd6666815918c91fc667b815319991fbe01486a88acf3174634856718c11fb6034806508851fae6108d248fbf07ec72247dd819e01023edc7cd19bd1f5e6538cf7029e33323e6cc9f029e330a3e3ccfb19bd0ca673083288f2b047c3ca43378f8e054c3e642ab8a16146c19b4031862e00c4155469b8d361d4a3eac5b91e2d1f4e11c82528f2b096c005426784ce2d3235fc7950d7d1f46142829314791f3e03e8ece8dab1b5458b8e231622053c58a47cd82be314a3e3cc5702b232f23c5c93f11ce0a1c46047598eb2140a393c5630e4e1e2c1ba88ec8f8b02347b547c38a962b823ddc049008e010c63c47b78ac627fc1ba89fc8b3f0c4c1b143678b3e0d9a1dac08707691eb606387ac8d471a8c3d647b5819202ec64046a381961a8a108c2110e451ec61be8375103d00d601a8f4284d7096c13547ad99ba31bc63e47ab8246368c0c643058616110a16dc305054e) (ReplayFast.packedGroup 6 0x2b4005808b019e066c2148483089e075c7eb887a83af033c0cd80ad011610a4241844f0016121c2e080ff081a0bec471835503ae0622067c00b0536033a0cacc6102b2331a067c08b015a002c2e080cf00d605e40be84351ac6173c6c6864b041e0654233880e819f002c0458823015a170406781d789fa2e1a067c0ff0312033c1018d631de20f4410781d68407022c07f81890fe20f442068457037a0a420eac153192902fe6568c73135a202c05f40ad801602b46b18fd70b82022c22e845907560a6c0c0828506da33c20e0c2bd0ba60f92056c08b1046002c2e0808b08b20efc22e818503020a440e0836b01ba365c2a08411063e22fc13185d9015a054c37482b6838328a445f855306ea0a3c0a98cc6801710d414f817502ce002c6b18e9b02a906561df840d03a61bca015cca702ae3332005c62f01160a7c21a861f0b9e0ce40ca81071ac600ac41180ff032e066c2e081711b1a3bc40ea81c109d60f44101840d1eea0a4c1678285001503e607c8d1a867312442f983388cdb201c5d24499837a18f46a94449890e18f424141d7837a11220eac1d503ae01e424c465998e6196466d414f96da2e740a78bc0839b10a46f1840d090e17cc0e644ef89de34b22e0cf15086903e668c8c7f1a2e03e466145198b82073a288c5110a3118be0ba829e8c0316042c1855d203917061cc81d68a2f32e46878d2f1a42145c64745b78b6e2e9a1facd6307e90f8e1df83e28b7b172478c44ef991a347c65b85171a190f9e1df83e6841b08344ed44b581fe12d2271c4e30e3910962ed85e709dd098e14888bf04c6154a05fc0bf084916de5b88b391756145c5d1458d99a633640ed8cd48aeb03fc35f455393a6278a28fc3351faa3b6c7ed450f8b2e167420744ef8bc62982233c61f077e358c142836110c60ff42c6436586ca33bc1778ce286cb0bcc1768ce4850b0a141b2444988924034481445786aa0eca224c9211426278413289ee850b0a14036436d82a6057c628427986da09e21f1c0ff07a2103a02bc2f300ad0d961b289fe87670bec1d9436588c21edc500432981aa0ca2193c3e3064e0f9219cc1370cd90a4e17d8fae851f0dd4131c4690dca1b8c6ec889284bb1d3c809423f89863b946e5833880230c4400840ad8526147c14289690fa22af41318054811713bc04580ad1412154c50640ad851e26144b580ad1311022e277857506ca3c5400b823f0bca0ee412e8aa708361b8c2338153011508fe78a828f047e358c224423f8bca08fa224c45712fd09763a3854b04b90d962ba84ef0892143c72a83648a1f255451642b7856e27e2224c4ef0aea005c2f2850f047f106c2de83b9154e1b8c39084670c02054c11f84488aeb15d481e89fa8aeb40f438c450f8b82143a106c20d13891596242813084bb09744fb455393da09944ef450f8aea2af2277c02f0869136e6e28722886b136c21a836589b60d944fc44db851e0a141498976898b348c25dcd111a66324428b8cba890b1d0c39f86ef0e8910d6146894a87eb029c82380a887e7009c3ca43a39bb23f62048c55f1db61e7c04842638b7a098a1c3c09d131d0de60ed8e24867b16e477242a5874214fc19e41d1a00a3c9419b40178b0a3d8c00b40ad84ca257200bc1d1054a161400b8ac1015a27121b9c555147902b622d819b06e602b453f437393962a5a152c585002e07441524365850a0a244ab435f8b4a0f92152c2a505bb116c0cd80ac854b0b7411a835f0416051c14086971bca0a946c28af0854b0a944df8ada86bf08d44ed82a5139d0b765298a6f1366051c80b421f8b7217f20e8c01703a216140cd8eed072e116c243855f114a02b421a843907a202441f4850f0e120d94356835f09b60b740d486be83a30744146821e83a3005c2c281d1051a28ec4e08a950bda066c22d8559152a18bc056873f1bde29ea0e8c585002e0a3414a896b0336152c22d838703a102b61c68484802f005c0568ac1152e0ee42f29007151902b600b80ad13b62bc457484bb028e1b7c34c8db514dd02b60568289130d02b627789f4802f005c146821f0d0a2a0c4dc86f112d5005e2c280ad051a005c10fc29512f1005e1468a93002e2a0c4dc8311146a179c50790070e7e16444f9896a802f0a342f281ab0bca2a4c4db8a33077218bc3a1873f0d02385c6ec873d088e29c428283a1002e01540e586f90746087a15bc9e504ca28b2106c9b304ca27620bdc5db1d2902b605689eb015a05ec15b8add15da083454b434d8e7e376481a42b7815a27a2106c9d1206902b60bd82b70b6e2c24574887d15822c2c16285530bd212341dc831109761b6c36c801b1c2e1b1c1a6834906f21bfc1f983f50aca0dcc2628fbd139a3ff432a820d015916de15b817b0b6e1c561468aba8b6f0a345478055058a14a470686db0036385c12389710dfe3c5c5408aad097a16dc38a42b7856e1f0c57185571572405425d47c382f60adc3e149fd8416356a3e1c7c313fa393c54649fd8f861794316873f1bb212ec4fac2890bbd0ade0bd828d00aa15446e7873f1bb2383414a85de82f716140bd82b713d72a641468af0856f27a454b82b715662bba15bca97050a0adc50549e993d20a3454a49e98a520a346ef8a828fab2b141328a4082f705ec2c2444d953a2b9a1c3c15319f10ade2f782b682f70e1c22687d502f6)) (q (ReplayFast.packedGroup 6 0xd0422a40f98532002202ec05d03da07845ec405d980a077c5f2400980ba03e42d889d70012019400f810700ba3a6407c8009016a03a2004c009087a01742d1859b01f21854004830b0495083e00182ad091e12444d7885482ef3f0412b41658006123c6238b2d042e2f5207cc29700bb0a7c13a80090c2201741e5817680bb0a7c07c805d06620024308816483cf168c289848f0a1612442cd8581051e18520edc6111c1e1ffc0ed80b500060ab424789af125105de00182ad091e2fbc61c8bcf0dea084207ccc3b01f200242d1859b0c2a0174183850b0a2615f423b82b102cb076c061405d801210ac248849300121aa407c85a30b36017430a40f983ce0022068cf3f0187000c156848f0425017600486110a26142c2bd80b509221ffc4988afd145500962358c428013357461d805b027200242028afd17ce011c79f85a30b36184c0808bf701f202d4012848f092236ac2b1805d0a1635ac00180390d3609d400a839501fe03440b2812102ee38243368228804b3d2c01282751b3d002600487d910021f2202ec05d174a030c58b41db80060ab4285849503f21752004cd5d001209f41b580b50b46123c28584910b36184c20284bd020208046d586bd07421a743bb89650ed61da43b385e9058a0c34169417782ee000a004c59b0b46002430b415b800600e431f86891c622ec45c48f95162d03c622c8f3081c72e7c0ed8ba080130024081846104ea3cfc2fb80030072124424a80ff00b2048479981e301c62ecc5cf83791741038e05a85f7000600e40c986890cea38ec37d8bcd03b62f82004c461001227c4289848f0a1612440ad80f10c9616040718daa82b717dc2308bbf00061e0c61a4121942a0482081c00305da0bbc6114009800630d417780b50bee000c61a8c2b16d6002459640e388060b8c05a85f7186a307c5b580e3170902d613080b5027e056c0058275060e168c289850b0b36040c30a872509d21f74080804d02ea14720adc0b50b4616c424784950b36056c14e800b0c2a36c4128415b8a16144c2c0800b04ea040e13085a30b62123c248859b0522185205ac0b50206098205ac20f016a056c13f80b58c7a002c05a85a30b363942081c3d1187502d66218261050a040c05a83d1030221ba081c2610c22208a05ac249001609841428103016a1d6422f429184a20a3e0fd8602850b098430885130b62123c28584910016188c12a86030ffa160213fc1810da909862d185cb0015083e107827f12d9092e1f48624849302046214121976604845b741e3808e01145ba41b197be076c5e541579e8e2e240ab8b5681f3078c0ee8bc2817f3d5458b8159171102062308459002d00f60c2803183020b6c00580310c3e16b417d8455007a2fe400e829701aa0944129810517f2138c0138fc0807b0bec30f84550662145428685808063060416d800b0bae0be401883290a1215cc2ae85711ad63b6c04083eb08aa1c740a68333007a2fe4115829707a2009c2ea87c904620754130828f02a602fa040c03105b60be4148832880630b6c0c083550a7e358c17c833100160d7c14f845d07d60ccc2b185d71e72160430085110b061574124810307a2092c12684011ae206c419c8069006202043e481d502a6163432c80f88493175c142861d049219aa1afc99106ab0be400585d70c4e115219cc29f0b06267c7b6432981aa0ca4054402980523e3a17dc857176d0be60c087f085b7060410142cf92422134260884e842726bc10987228557144c28582ab0af90ade034806715410aae70f8580847f16e411f429384560e92148c55f08bd0a3e0f681df03ca33fa130c12904c10a161fb861c84ff000c1568fc51f9e0aaa0f4c1e90f2d098e1fc88a684c3047c0968caa841f12c45da41d5876e3322006cdfd001905760ae81d5192d0746198840882ef0b941778c1881db1c4c56d408b8b2e0d7a038c3c10381002e0388299001501c6076808b085601c2076c1d101fe03b410781770d7d083e076828502f20742076c00b03a2409407f80ed13610746038820f04c60742107c20f00e20f440be826084c73b6c107426181da01aa107c00b01da40940c48b9716ce02b20e6cf5b05b60be2038c00b01da098c0388b9710f501c6045826300e2073435f407184c6022c07680710be2083a038c2630d7e098c142808b01da002c07f8d9f02721034012827f052e080403882610b0606f44ac428581da15d40c4426381da1124045826300160a145b38fc505264092142c08b04c61fc4147802f05090a3e076849900164094436829084c703b400580ff172e3b6c0c4400d99d2325c6398cad1c6e003467640ed830203b415b828f0116117400586bf02de065c13140ed81160adc0058139036a03b430f8434856f05d414786bf001610d46b1808b02720a3c22e845904fe01f403a820103fa0eb4130858312a50a3e0ba82cf005e022c16782b7051d0b3e00584351ac6409405442b787ea10d2149c3bf0b79098e154826309ba0e0a147c4590d7e1f5c142c3bf0b9210ac78c845484c717c41df8f5b085640c2107c08b066e0f8c35f40bf997e32b4678836501ce02fa101c203204232fa101c15302be31520ebc0c91f3104660eb864b023233820e6c45901fe07340c441d7906e33820b0cfb5015905760ae8157197d033e32580ad904231640b08c968017) (q (ReplayFast.packedGroup 6 0x23e439e891483c3172404981e1077e17c47ad8823020606d20f0c5c90a0205040f0894311f624b449a891711d20ee41878551088e37946d9889a83c307840f2c96f203e22220f1c8dd050e22e20f0c275105e260c30d822d020a139c34141938ec237c4482415b88c21b7400b4143957a0a244d240f99fae080a076c1050285034607c80ed0e8e034449d893d1caa1b7448940d181f203b43a380d1148a2c2a068c7470b720a3455d80d1138103b60ad80f9123e056c07c8461002e0efc0c980ed08c2005c22c830f041a06c40ee85f31e12102c16081e1028e078c5378a4b0bb640ca0f1c265123907865608a3d151a1b346fb41dd955e2c220d8c30f0a56123426181b1028e1a544248a6e83630dcc560419395b22c34535830f0bce2af40a38e5a82b71b740c980f90362056a0edc8fd1caa23ba0d8c1b1135620220d8c8dd1caa23aa0d6c5b911fa30b448c41938a5203e4230801708b20efc0b2812102ee0a345408ddf14e105de2dc8ee50e5e355c1a18131025904861df8121051a16e4772872f1aae1cdc35a8131151e37344bc412188b23c2409040578b723b9439a86a50e6e1b14294834f095a0b547ee85ff008e07741c08056824316e477287371c2e016c09081471af628fa0b5cabf1bbe2a2a0b2c295051a25d20adc8f900b62502071c5dd01c5055e2f182cb1b7e162c1d1873e825b16e477287350d4a1cdc36283eb0a5220a44128ac31e122b542a484c3069e12b47ee85ff048615a202bc12d00ad05460a88c9282430c3c2258de50e723b9414a89e681f303e4090813b890e1714468893d08b6244c2f381ab120d03e607c81210276116473d84b48277209c243845b0276152c074813d9bbe016c476413b8bee24644a188fd121a1cf4616836f0db616fc7988d471a6a32d400d8f2d048d0486230800b1cf6005a081c003027238b4303410191b20eec46e40f98b9218740788441090e116c2e485a50c2612f42e5882709f6260431987430e7e1b1431c87650ff23b8445a8fe9116d03c6230801681d323ec1dd891681c7152480c40d19476126c53d40c38bb628e205fc54b0aae241a05acda50a31026e1c6851e813314ec2c1405f82a2194a02ec09b0e95005608f801480b737043328dbe80b3010c3cd40258a56165200cc0bb0c5500560ef826a801317241e94003987600242d185af000601a400a805f08f23b140ba8832802b000c0328063003a01a40048015004a006402d844308a6028c02e845d2052016202dc00300c60074051805d00b5006600180150032009202fc00312ca002415b8051009e01342488c35170a28ac3d28c1e804b002415b8051009a168c2d7848f092220cc3f682d1108a20fc42084c1187d006600c8003003a00947a5805c80330064001405d80060194031806700d21dbc05f405b92ca002415b8051009a123c248876b0efe1dd43bb84c10cbd016602580510a06002415b848f09221dfc3ba877700b61da2012c0150012000c15b8099004a0f4402e8058804b002415b8051009a123c24889650fb220f4167865e802b002400182b700a2013c02685a30b5e124400a8833004a11dc16883c680b7130413340258a26000c025851b00a200541b485af0b4620cc2308b4f14ca005c3b4401588da002400182b708d601a448080150ffe014402787fd041d00564b28009056e0144026848f0922210c42c88650276197a001cc4302ea02d4012805f07a2005402d8002816b00942d8800b13ae016e02f8f3f00b6005431e816480b7005404c850b0b3635ac02f805b01c5017e02f8025002a18f43fe816480bf009402e8015013101762d8848f092a05dc00540038ffa002400182ad091e301c4d7892a802b009414d80250012142c2cd8d6b0202396400a87d90f91009640081750049016e00a825903c100fe02a8895051624d2012c03f002a0f4402d8025053e3cfc02e863d0185017628585130afa1ffc3ec8af5052a263202dc009091e124427582ab053d00fe0ba803f00b300940c08156807f016c004848f09220c2c7b6829e804b0024289850b0afa289a00ac01508da310a00ac02508a205ac00a848701e2016a00ac0b5007e016c00a87fd001216c40b28b0500f62e1c14b8250802b0024289848f0a1612442c0801509d6034201fc12100b202d408184610012000c156848f0922125405f803f01d229a40f1805d09d6158c6d8805f02b62fec0f28bc680bb0024289850b0af60174322887e81d302fc14b803f8012144c247850b09221604275803e816b016c12c80090a26142c05a857b144e038e5df8153173502d62478009092213ac289850b089e402204cc0090a26142c04c405f80be038c0c986770d860e2c0d8405f800600e402f86890d420e2c5d8403f8ffe266a00ac0090a26123c28584910b0213ac69e4009802a142c8258009016a006624784910eea1ddc3c385bf0a5e1d7400c85eb1acd00560f6800907a202d42d8848f01f235d43ce80e88013076c00481e708fa04fc09e80db0b46146c2cd803f002a05d40b88541104606b20f3cd5d027b00240ed80db027a0c1c1c1413d801204f40ed80db058e27c20edcc3b03da00242d1859b03b6079c252861483cf07b40ed80b50b4616c4248859b0c2a079c25e825107a2303445888bd113e155400c41db80120a740ed41ed8b36168c07c861683c3) (ReplayFast.packedGroup 6 0x345c68c80fd099e0a9c04c42339a260a6466f81f91a0600dc03a807d00f217ec68280470402349462e824b1a4606140c08187195e330c63f825505ea0bdc17882eb1a36347468b8d1907f208ca12ac0c103b201d403e82470c6e3dc406c86511a360c747bd83430759092e66f812b024634741258c9e82ff05fc691424b87a23482120c1751a4507ee68e83d1193d042e0b78caf0216039c0b38cc2821705bc657807900fa036c0848d0504b607ec681811f03b2042c3348691048209a20b7c16f1a45091e1238d208493030405d824318b9091e12a8247195e013420b824900ad091e69082471a3611b4691424784963474179825718fe091c690846100ae014468c83ef1db21112125c24b1a41095e1238d210096092c02b42559a3a092e2358d2281ef03dc75c424988de348a123cd2308de3482121ce9718fd08ce1a98e42845321a444e421785e23492109c2f305ce0bb468e8d191a2e0d741fc8e42842308141118876841f051c3bc84f70b1e164c6f28fbf0a0a13fc6b741fd8af212220f8c42f0be20844219859d0ff6186c0f88583074e0ea41c141f1841e10bc108861b03fa17c4219859d0ff609f402b869d03e1083e21782110c360a7421782110b0611d410742118dae17c4106809310be08440e986ca84230efc2e485f1085e040c30e408f8a7e157c047873a841f073421f420d8742113c21b847f02ea1d6a0f8c61b053a122202cc0830086030401980590d1107b6185902300fd079e63d825b18d904ee21a813a83cb0a5c41141dd80ae120a0adc1f102b5073602686348363117422c81b1039a077482288f483bb2b7c1888af70a9a358c4928acb04f2204c22586db0d8a149c1908af2839b099422c845d0362073400590451492246c1a68130839b116446741b188b206c44a389248363099422c8a59051a233a0d5cd8d0e45067602b848083332b2453987d5005e2b1c14688ee831f122c264870082ef228c4578edd115a00bc45088aa82cb16cc1e68252828705940a14161851a0a243d7415b834a14f20abc54d1bcd054621480f0827b113c18982a5089e0c4c29f855f068e1af478980d50e0610e40ce875a827707944ce4133885a10c41f441218b721cc2089c46b00ad040621b805681d312f47f440df82022362068d0450015015e2288056818705840ae40bf861a1ad477f405781be015c4a180d1089e02fc1d483a70186193c0c740c3872e242c2ab80e8817f113c06f80571286034423680bf0186063a05fc2111275015e22780df01a211b405f80c30242015c1cb86670266044c3c582651bc22322089c3a70226055a099cde111b1015e1f5846102761dec6ef86671cbe015c2cc88f9126622ac18789fc8243202447540c39ce604ca05fc0df01a211b409e80bf072e07b40d583a7075225f205fc0c30242066405f412190be048430d413d86d623f448c813d07520e9c4c0873d0db61ad477e82ad041e1a0c1c18105001104f649e820f12320ee447e830f0a6a23ac1b58461027a243439e86b10a9a310467c8d510db62734095825f0e5904f646b88eb0332217c30d85ef097a24dc2a488af091a082c37b4133904606d425a81990399048646684bd0bde04f449888f7122623442a884ed0e79037e227812101a211b41b5846103ce002c00b81131cf60efc38981b1089a05dc18780df028e2ae455e852b02621d0c0a88cf881bf155c099815b0db617cc00d80de82b710940ad8dd68363118400b800b1cf60e5c72f820d028607740d88a4483cf04844ee4003800615ba018c003006100f6001803c811f000c0474095800602520f1c0031f4d076e001835081ef000c07b41ad80063c8a0c9c0030c0905ae0018522825b000c2da4121889e034423684610016005c089812d024205dc0058e7302d616e42ed8cf902a635920b5c7470a520a340b541218016044c0908177874e055e34e83e904e20a7a090c00b1ce6064c38a828d02422a02096c00b1ce60efc236836b08c20e5c784812d084a055c2dc8177028e35920abc46d077e3c240058e73072e04b4212874702ae14a40a389c314fa0154187848d1abe25d2089c113020a09cc11941779e1201540d6817714f506b62dc82d518ea1cdc35a838712e5055e23683bf1e12002c7398397025a1d1c1468a7d02ae0152096c193077e0d0c2308715024204b20c9cabf0512269a068c44f01a1056e2a58551160504f6294854b1b7e1d0c36286c10ad504ee294853511ed034636e80d08203232413288f880af1d7c46c88e700ae0152068c0d102b6121c10781ad031d030e0f380c30421034636e80d107b6056c0ed810111f6245c1dc87331bca1d1424385e5141e116c4854101890e03440ad83db07b2076c080850103c2116c09e81930e7e376439e81e282030f6c0ed81e10276152c080828703c60eec45a41db83c22602061c0c303ce076c39f8dbe827b23bc05888ec817f02fc09e84f90a52376c489413d9bbe04f448342118a9603a20f3c7471276395448941db8c7237640f38e6d03b5083e48c894311fa30dc4a041e184ea186c2e582750b4e127c12a40d1890e1164068815b03c2083c47d830f122e0ee42238de50e8a250c0618630841f03440ad81e1035b116c0d681ab03db16e40f68dff0e7e18e463a81da8357030c48a81ab121107b647f8c3711d906b60d6894083cf)))) (q (q (ReplayFast.packedGroup 6 0x21ca018c3470156013402581890102032401840f3815603cc0178161103103ce07980e781ce2202079d045001602aa077c54b10a1039e3fb881904ca21e2070c051009a354455b8d4281b3360c31640c98552117a062c051009a26a2060c2230f6502e63f387c103962102057c1b1100902ae0558787005e0382008c557002102ae3b1828b0ea5027e2a6876c81333b1c73383e10816174c0e940879cbe3a0c1858ded03ea17cc2b0867d077e1a4c09a807f1f860efc34981351d0610ac2f985610cfa0c2c6f681f500fe0e6c1c884b71d02182c43585d306320c6c07980858bae08e409640798a863f2203ac2811269017e2a6830d06de0d2a02cc4d30e8d014e237811280931b6c3a183c5088d011e00588c08087103428783bf205e38f201bccc7032a054c74d8cf0802b03cc6f68e83046e38ba009c6db0e8635da001c30900e60c94001860d065e0d5c0b5400587e20014641801318e631240af8297000e08543a94013800a0a646414005800a013c02681e718da047c00986690221004e009804f009a079c63d81df18da047c7af40138042019c11e8015047a004a002c065003e001411e83d7000a08f40108067048a00560dd8c76800b01346368051190e32441f78c8b07d6013c63d806500d200dc002868f002a17dc221846b191d00160288c8719120b9c027804d03ce1d246368c9107de322c63d81df023e014c0028e0718e611cc3f48377070a0dfc3f287f30b3e1f8a01bc04f009a31b40288c8719220fbc64583eb18f6019423887b90bee0054345865d023631ac1e88c8e8027019400f83dc800f001c63f81871a45001e023824119be054c02f8caf0482337c08e80bb000e191c7d940078482017c6578cdf023a02ec0c6805900be32bc07380870296082c03c823d0482337c08e80750176010c33886730cea19dc32886630cf21a3405788530092156c2f683b9046a001c2f6855b1a261a1c1268013006e340a003c24119be04740038bf5037e34146db81cf034a19fc0d08d030f221c6c0db85bb04dd01e6120805f028a02ac0c4824700f2243c1208cdf00be32bc005811d076901e6005824100be32bc66f811d01760fac0864075828a090466f80bb193e1f6c03a865d0ce6198203acc9f04823b4466f401387d60d0c0e381c91c0e004c17182c305420b6468c405f830a348a02cc24119be054c0bb4049823a3ab2003c007008f031466140078132017c02c800706623482003c07918fe02ec02980470252017c02c8145009207641238d1b000e16141f580851a421f34199807507a2027a003cd1b063a07642318d211a3a0ccc68b82ed07a2001c64f409f8da2347468a8422810b0fac05d89d5024501e676d805e80eb0cc41998d1b03ae345a02fc059063a05140238c5d00be337c3e3812901de0b2202fc0fd18ba02140198059063a012402381d900a631fc05c805f19be05bc657811f00ea070c3268159013d01d60b78caf023e02e403c807500fa030468d82f505da0bcc6928d171a3a0424682825b1af20d0c72183f91a4503060608d1706563482060c10b042d017e63f805318ba016418e8049008e076403c8075048e04a402f8ec901b20d0c1b88d1b076614fc1cc8be91a2e0bc41778d251a3a0b7c69140598092011c03a807d048e030463f824100b20eb41a98d2280b3337c094814503b201d468d80c90152337c62e87c700b1048e65784071a45032617680c8818303040b88cde8193345c1798d21079e3472060c049048e141c68d8e9718ba07646918183195e084c7b84049809202661208cde8093031468c8049008e076409480c918ba211c01980c1013206cc68d409980fa01d40ec80471a3202640628cc3019231744238d21024631fc1238fab1a45048e0608033025204ac0918d1a82570b9c02c41238092091c1d683431d5619540e1853105ca34741e78d168193026403a80a8818b060469140999a423464024804703b2032462e80330246337c0b78caf023e026468d80c505ce18dc095865119863e5c0b44099808e048c66f816f195e047c0648c5d063a34641958d17013202e40b4c0fd18fd04ae0b48d228247032462e831d1a32011c0ec81290182048c68d832b0956345a091cd1900920b9c06c8ed5198619440918f7b02fe31fa091c17f0f25032618e8d19008e0cc41998d1b1a2e048c0648cde82473464023816f195e047c04c881701fb05cc69140c98252032404cc1d90955011e03c807500fa344c2fd81f904023414692829919be08cc04c80fd1a36068c68c8047063a34841998d170fd60a8c159869f0d4e3d941a18f390f25011e68d8201013207e4681807500fa01e42fd8d051a42076403a8d7f1986011c095812303f5011e0648037008e18dc3288f970485068e11980750152344c0fc82010466348469281a3066630820d1cd13040208cc04c81f91a0600dc03a807d00f217ec68280470532337c07e8d1b019207640e8863f0cf2068c11e800b1c11074608e812b024632bc68e81f3193d03f6119807d048e03f40e88d2081fb344c119832d00fa091c14c8cdf01fa129c69040fd868607e410087eb1a2e0264681803700ea01f403c85fb1a0a011c69281d9048e158c39d8d7f04923a5c6618c7f1d56195435586e103863d94268811d025634642fb8caf07fe347204ccd25048e0bd417882eb1a36) (q (ReplayFast.packedGroup 6 0x14ac22c89190e7a1b6c35a86c51f4a0ab41ef80e91d6d010e00d803b063a158c02f802508b2017c18e801b086e39ec021405f803610dc2e48019022200ec2958083122e2f5c10e8743126a1b142f78544803704442a6803b00be022420b842b0036161406c85871435006e186854d0a56249450d84650b121b9c369801b0d8a046a044c05f0032044401d8089018e0b0405e89190be2374c739852b063a231407f8ee1007202fc39b40c7861a153429583490d761ae4359870d064615b410a889c817b0b041628937017a1cdc25c84a3125d02f62f785c90a9a14ac3628e4d0ad1022602f80839bc2044202fc019022200ec4a1810d0f021e14186854d0a56017c35d801b0d721acc373870d09520c8c23490271df641442b6405f8f021e14186854d06920d2c46a852b0bce104c07780d90e861d1405e82e90d8a18ec77d904f08d100e622a83e0803300bc088803b00322504186854d0072042449540399132122c186854d00923f8447340199ec60062012c10b00a6352a00cc62102220c342a6803b021a00e419086db0dce1d0c6ff87890f1a23ac38f844b08ca11a42c8814908423bdc186854d0a5600946ac801900bd00e601d81110c42043406381110c420434395870d1aae37fc3c6852b061a00ec38786b306461c5c31d86b91bb215341ea82af0072132424584f5069611a421080830e3e112c08083bd01120062063c30d0a9a14ac49787710ee6176c6ff83ed0b861d0c077841f0842031c35a801b0d8a12a41a48efb056a1334714405f8d76017a08dc21902ed044e1d786cf06121c1a085c3ab103e042a088c111021f242c08781128223016c486403b86de2434088836f007624242dc8c7506de00ec1c4890880770dbc088811b00761cbc6ab8413119500ee01d88b682370dbc21388ff063a39ec393411186de242c0888113805e2422088c36f021f17dc333410d9122248a04dc9190136245c46e828b111d026e278802f1229026622d809a80870efc02180ff0131042e23d80568207002c47541018622055a023c02f008d039e1ba85e30cf5005607380151372040408689bb0836040c4e290451382271c406810a81cf002c0bb4015938e005408189c501a205da00ac0151382152c080810f1bfe1d0c08189c5020226ec362872b137a039c085410f820227042ed8103138a043c3a187410c861a9422883bf0b9e40e461e89bc821f00546ff8100802b0054086c1031ec6271200ac9c1002a040408687430261043608189c50202130c4dd86c51df6042e6b189b4802b26dc08189c50c3e01542f983bf0b9e00540964087810e0dea084c321009104064e18101020725140bb4101805e271207ec459019100962a7837d004a11942348227044a108420f8e0881e7153c105818e8113022410582090cdd039e187837d0641021e16b808680cb08b403240858be206d41df85c91046040c166400180020212029c00100a5038600081ec819300040ee40c580020672061c0010265015e00080568183000408040b980020a4a038c00100e102be00084e28157000413b40a580020e9203fc0010fa501be000843e80d3000439240678002195a020c00100810196000810e80c70004357406180020e72028c0010cb50136000861880970004307403180020c5a011c0011b410086000807e803f00041c1401d8a5a0842000c04b00a200c403083610002007c00e802100460194418806300960144018806106c2013403385851a96358c3d8406781560134078406580c200c4033406181560134030800b0062012c028845f07622814031c0ab02c21e6414a881880c30204055404d80c2066c025806108b20134032818880c30aa4030806900c602ac0008871051a2042034c0310096014442e8921105a02bc11d406380c2039c05580fd077e00c4025805100c22174055804d063e0a340348055047e2052030c01d0156018c2e78c09014a0184032820280c305d403040698002007c00e8021004620e4418883b0b3220d2030c069039a02ac03082a9051a039a034c1cd0156002c2eb8051009a3d842d3829904a60f44314404f81862652018c0650062062c1b580010156014400f801d0042012c03480b910ce3ebc14c800b02ea0c4c14d8369000e151c027832b018203140e6806f07a2094a062ce9f0b09030600087cb018221d2027c04f0096013428b40b9806202ac028804d08c211d423e840d002d00c60558063003a028c1014001819200c4000847508f6354a000c0c900620004002c47308f2354a000c03101920144025800108de0382000c0c9000207c402885f9009e343c06280b8800303240188051009e012c0268299053603cc239846f08ea001400381e9017a35246a78d0f1a8232e46978345000103ce018829b0192042423e8583097a105c028804b0d9203cc11d883b106a1efc2ed821f1d4605ea084c031015603240798051009a1034084847b052a03143d0410980a2032402580e18d920144026840d009608ec070882a819303cc05580c9052a1e8a064c0f302120324055828d00c220540e68c1510050426055800b04ea01442fc80f30212186c25e828d103a1ef43aa87e0821302ac07980fd851a0182064c1750061019e028804b047500c6018806580ca018c03380690edd00c605580f30c4201340258189010200740318031014a) (ReplayFast.packedGroup 6 0x358c56789271ac6002c47e405380a62a0477c810280a7358c47e80d11ec6358c47e814715ae012456580591586015c029819880af25446d482be80a70efc52385e100a6105c02b4059a06a285c395405786f62b5442489c880a70fac25f8f070e2219243948ac31c2e1174071808715a901266b1802f00a62264473820711f225041878f151b1a1d1c495854b14060122029c00b005e3d8c4908053208a28143a3852500ae0a2410789a680af0df44ba809d061e3fcc35a8049157d014e0178a7d051225fa028c16d0536001c14c817102ea12ec0d2817502ce014414d819700a6358c054849d0efa08a2029c299034a05d40b6813b04a23ba412785b30ace103a028c2991045003e0078454808f057c67c402b819206f42c2402380720a6c01180810079008e6a9802b00460a6c01c803f10f500ae14d8039007e192c035802380160a6c011846100ae030c00b4023a08a0f44011829b005618f4101402b853600e401f829b037a1f22011c29b0c960f4402b80230c3e115400583db020a02e419d40238046002c822829b07a2015c3e4402385360f4402b8039007e08ac11681bd00562e5c0119045073e1152015c3d101d60a6c01c803f037a15dc2b98095005606bc005403f80a600f2015c1bd012e06b2010c00b0bae0f9c078800b0bae0f9c1ac836707c200ac09f87b901b615fc3118020805700fc19a8f9d005500fe74d84a11035007e037803107520e9c00f403180ae1222012c89d004a225c0078d631136262c01f8031113201e46ef888c80631c7425e8d71057a152c2ed81310b721d0c3a086c50d4a15a42fe84cb06d6105c1e18cfd066a0f8401880510372041a01fc7231ac6226c2df8025112e09b42d44025804a003c01f8723057a03944468ef51132176c26988950e3a12f42dc8dff0b9a1d0444786a5077e132a01fc00f092e21a4290889b110616fc7298ddf1b8a223c446872f10c2355c6f88894804b358c44d401d8126023a007c00f08a63af2007c00f003a009401f88890a6e377c46d807911c216fc750403f801e231a012c01d004a221c0bb855911a616e435b80f4804b21a42f3801d0a6e05dc6fb87430e7e1b1431c8dc51cee16242dc8d5f12560c4438e8909097a000c3768058803b114c474800f88a6003c46a84530276003c48f801d121602c478e809a803b114c007889b040e355439f8d6d0e861a0448f813b003a01d40bb8ff10086006a00ec453027609d42b080250bde006c00e8176801f113c46f8453007e0a2c2ef802d001e1cfc31c807909b500fe2298035050e0a2c6aa804710d21cfc31c862109b63bd472b871d112e00fc25e852901ce173446f8e7b0135011e459804711860a2c442404780ca011a03cce57000501ce0cd805680cb058c462405f9bfe3724395404b8ba2002a021c27500720a7c0b685d700d205d40b8861b0c2a253c2f783d1029a13ba01cc05f045a08ac010829b045a08ac14b804b03ca161430d8e750b963e8c2bc8065037a00e42eb8105011603b4193845f0e16060c4534039805e04140f08038806b00d4021401b8036266a038c3151dd5008621d843d0041012e025805703fa186a02fc02f0275010e46388d50516221a01ac035051a258a01ac95b052a28f2016c91f12f61d5a014c72305120a54555401b80360a3414489a0803725cc14a8ab8801b3b6c0b88336801309c47f3825080070c4c2e982bd0e3a340402f80030b560f94185800920060e3c26f80911db601e445380a307f200a2004c71d00be174c15e80030b560f9418585150a863c9c6b8831309e63b047ad843d0112008480080b701a6035406683631f1e00b415c81a9047a364c08b85b7029e1eac5b640038006003403d80730e3a150c2e982bd1e4e006c27980ab00be10f4004401ba00639840f14003801a01cc02185430ba60af47938d010e3a35c41a1831d034e1e5401380a32002000c0ed800b00e6009c051878e801b017c02185430ba60af47938d010e3a35c404490011db6006c0d382b90f2a1f7c0f781e3004e028c7c48bf9016e0b847ad8f8f06c2002c2c28177001a00d41e48192806b0af4004400d9d82001c10d8185030200343d481d480370af42a1871d0ba63c9c04490011db6017c02184531ae208f40dc808300e201dc171830b05fe13847308b6703fe0d8400d87bb0532001c351815d02ee266c10d8225030a049c01a4071857a150c38e85d31e4e0224800805f1a02008405080710c2201e2044c30907220082041c5430ba60af4793871d20023b6c041835b05fe05d41b0408380be010c38e8083061605940e04083857a150c80085d31e4e3a1414f40798a86400476d831300f23b2c131809080bf150c2e982bd1e4e017c15d900300a202bc742870480bf017c38e83090a86174c15e8f270722008409b80231f620a7a02fc2bd1ae2150c2e98f2720020144375871d049a017c06a80d3049a0a7a02fcedb1b7a07fc317836080a301cc08283f30145010e2a185d3057a3c9c38e8313067e37a407280d701460c2472e802709e610f42e3810507c100ee1f58e3b084500962f784d71651006e5f98f0f00a1006608880190036247c6f081110032006c48f89410b7231d439b86c5113a22a40bb401b80760c742b1801b004a006c18e8563008610dc241847f033e044a021c0430036044401d84370b92))) (q (ReplayFast.packedGroup 6 0x5c6b880a9003602846c78028802f0a6c07c8005853600142308181002e10a40644005853600140674009808e319a002c00902fa006414b800b030205e40ad8d53001608f4011829b07a200ac7da8005156a319c019815f00ba32b46738cdb05de00ba004c0230536212c4cb83d100620374005818102f23a94004822e8063265c1e88181037a025a00cc2970536338400c81191a5e054c0af8cc518be05f40bc8fb507a21eb41188d2900621ed469581910b0a0bcc01d867480330a5c00c81811a65006614b8019007232c200cc297198a0a6c670811d0086061c64180bb031a19c4331801910a5010e14b8d3280730614699402183ee0e4a009c0510049001619583008003009401c800500863b1417e829900ee002c1818021079201c4171813f060a1ee43e7831d032e05b414d800700260c4c3178063188a380405985610001004e22f8ca9024a352c69b8d4309ca23cc0658012807301dc00280431d8a0c0c01c4043832e002c03b8299027e03844a74039808a0082012c09b003300e400c801f0086009461b88988087013401cc019003e028a00cc0110072014c00c806505ba02c4087401980a6017c04a80030072004402182070032386422d8c4080a70044021804d8516000a021c897084e009201cc04300060a2c05180430072237c026805f012a01d402c805f20261d0c34086c502ee088c3768ff10dfa027c25e806b038a22ec087404d80060a2c021c03911be01ec44b87510e9a22742a5852920261794012874306fa1b1412e80d901de15a420e841903d640da01cc003005a007e021809c801f3c7404e400391d601bc01c800f0006237c02680530c1200c400f827b04fa2394030801911b1014e02d809b001e01342f780550072236c00188df0b9a12f4675404d8006237c0078039009a236400c88e500a610dc00f404d8006237c007806f018210dc42f804d00cd016e036800311be003c01c88db03e2016a037c00f00da000c46f803911b601bc02dc8e5096623aa029c00f0006217c46f40398006237c00784370006237c01c819b006100e600188df11d601b41cb838d11ca016c46c400f8006237c473800f00720e5c05788e48073000c46f819b001e116c475806d11ce031421489aa806f10a407e400f91d6003c46c806d1bc2236a007c8eb0006237c00788db11ce113c680809911c20ab401b841511c900de00788db000604f446f400f80da000c46f84b3006e2392001c8eb001e239c2ed80b7001e239c036800311b239b43978d57001e3a4c473400f801e01b403c88d900a6236c2af80390e5e37041878dfb1be2382c02a88610135014e036807911b214d4029800f0aae18b43a1873f0d6a18e472384b9055a0504470403980da01e446c800f097200e4470407980a6000c05b4053801e04542ec85e50bc6026c02a842b098d003e03688e50a52014c473800f01f5014e2cc806c801f01b400780550bc6000c6e18052801f003c470854b022a395c2f784d511b23a0c1be809b0bca12bc06c400380da000c472859911ce003c03c88e0801f01b42df812f0b51000e0368461000623842df8dc51ca61cbc04d8d571be2015416b800f09b1000e2698002816f01b446d85570c5a1cfc31c8ddd1cee222201bc20d11ce176c01b88db141e1d0c1888177111201b429b82050a663fac47084d300a900de10688e70bb601b41d08e050e7612f414d8889006214dc01b40af815e16e47728389015102be2fb80a2810f021c0508898810f0284043828b11cd00be0ef802e80fb003c6a9403980723de2029c8d900a60a544b3407782ea159a026c07d00ee01341848da681573c64022401180221d5a054c0111d7900b6008802c8053004401440a38022247a050c01102850276008813a812f00443e4401b8022006a04ac0111315023e00885de81170044529408980222a32043c011127d020e0088a9680f7004444d407580222352036c01111d101ae008893480cb004447d405f802224ea02cc0111285015e0088af080a7004453f4049802225da022c01108a900de20b8120806b004401a402f808a047c32040119ec60042012c025111500062fa800080270a8c3d3400f801e0046008800b005d00460088013006e083c0174013802200dc0248265122200ba008cd63006e41140088a75153e258451b830f077e01640368a85002600dc2a580490d8a0c8429389388023358c0178037208a01240298057002225cc8228d6314f614e41878037077e01242ed845d010e26642468d5f0029004653d8a890b86054c0084057806e358c0178053009204c42428a3100ca29c402f805680cb0efc02cc0370092016402a845d010d016609887431c2e406c00a4053a08a358c01b80530772016453d895f0e65016601b80491ac64114029841b2026121453c80579b1a29da029c03700922a542b28198805f358c01b8053005e037a029c049006e176c01788691ac205da01bc03711d60124029806505062272029c037208a24f46c68f63006e237c0298049125e23ac295837d061e03cc0bb403780ae00dc4c98aa48097014400b403781a200dc4d1803700a60df4024852b12f20c3c0d580f3129100de029804b08c20c74024802f013a01640058927006e0a2431e8aad0992410c634405985122aea01bc31d06fa00dc7e28c6080af1144025405380a6) (q (ReplayFast.packedGroup 4 0x62c000804701522534003401b8026014414a828d182a25aa00ac00b001a00040ba8021007d003600681751aa50036006808101920544006c7f50002006c7988015001a062422f801d0036003479881890fea005422f85851fae0004015801f00663ac405383b10fde0fea00ac001007a005200dc001003600f442d401b800200bc04240178076186a00ac00d03110006000800a8023013c1fd815d015a1f14055400f8ace06f2003c003011e0a5414480888007000c00780068007003c00d8003051608a2007c025001e004400b845d00f9004600880230a52377c00a4023801e028a00fc02d00720d4c01140158b322422003c01b014500060028001000e021c05481310e7e18e400a82650069005600a8223067a0122000c275000a3c7400c800102da05c40ba8e750b42131200dc01f003500fe01f801a803b007400d403d807a006a025c0b50035011e048801a8087029400d404191e2006a01dc069003500e62fc801a8067402400d40318f3e006a017c093003500b626b801a8057157c00d40298a7e006a011c5830035004e0258012804300144174019800a0a7a00bc19b006e0092002c297000a000c01288230059001614d8005040603540ae8023052e002c01085d71dd2041400b85cb0876010200bc0230536001410180210442) (ReplayFast.packedGroup 3 0x1800b00023f14007809d00420022000c00b03023114000800b001e05f4018801310f60004005800f02fa004c0d4809d0042003404b80050bae023407b807f04e60044027804108860ff411d80068027003c04e80210016212c004400f82ce002a004c00d000200f4004400d806e03c2005c00b001e05540ba800c801f00340ba8f89004e000474d80291db605b4002829900961312006c15d00170034005807307a20032005c0130532005404b800f0016004c0008271001a04e402180448027004c00a877c8027000400683d10032005c0508015001a00641e8801300a2006c00e841b0116020c1328056803b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21894 : (runProg 6 (evenMask 217) (s21894,get4 s21894 0) p21894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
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
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h30 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s21894 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4380 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1016 68),Z5359,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2226,Z6514,Z2226,Z2226⟩,(R Z3075 u64 64)⟩,⟨⟨Z175,(R Z4732 u127 127),Z175,Z175⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5531 u93 93) u127 127),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2502,Z6986,Z2502,Z2502⟩,Z3540⟩,⟨⟨(R Z466 u42 42),(R Z4852 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u68 Z1857 68),(R Z5862 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R (R Z5137 u86 86) u127 127),(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨Z2046,(R Z6222 u47 47),Z2046,Z2046⟩,(R Z2909 u128 128),(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,Z5409,Z1182,Z1182⟩,⟨Z2261,(R (R Z6652 u64 64) u128 128),Z2261,Z2261⟩,Z3158⟩,⟨⟨Z258,(R (R (R Z4769 u78 78) u87 87) u91 91),Z258,Z258⟩,⟨Z1659,(R Z5569 u93 93),Z1659,Z1659⟩,⟨Z2607,(R (R Z7127 u64 64) u128 128),Z2607,Z2607⟩,Z3633⟩,⟨⟨(R u4 Z555 4),(R Z4886 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1945 u46 46),Z6006,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2750 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3858⟩,⟨⟨Z811,(R Z5188 u86 86),Z811,Z811⟩,⟨Z2070,Z6298,Z2070,Z2070⟩,(R u121 Z2935 121),(R Z4156 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4604,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u30 Z1299 30),(R Z5445 u91 91),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2287,(R (R (R Z6705 u47 47) u64 64) u128 128),Z2287,Z2287⟩,Z3352⟩,⟨⟨(R u4 Z345 4),(R Z4796 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1765,(R (R Z5586 u93 93) u127 127),Z1765,Z1765⟩,⟨Z2668,(R (R Z7319 u64 64) u128 128),Z2668,Z2668⟩,Z3691⟩,⟨⟨(R u68 Z592 68),(R (R Z4902 u78 78) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1976,Z6058,Z1976,Z1976⟩,⟨(R u117 Z2784 117),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3883⟩,⟨⟨(R Z915 u86 86),(R (R Z5231 u87 87) u93 93),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6348 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2953 57),(R Z4220 u87 87)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4688,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1394,(R Z5500 u91 91),Z1394,Z1394⟩,⟨Z2454,(R (R Z6873 u64 64) u128 128),Z2454,Z2454⟩,Z3417⟩,⟨⟨Z387,(R (R Z4820 u78 78) u93 93),Z387,Z387⟩,⟨Z1817,(R Z5746 u127 127),Z1817,Z1817⟩,⟨Z2704,(R (R Z7443 u64 64) u128 128),Z2704,Z2704⟩,Z3756⟩,⟨⟨(R u30 Z669 30),(R (R Z5098 u86 86) u91 91),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z2025,Z6150,Z2025,Z2025⟩,(R u117 Z2844 117),(R (R Z3994 u78 78) u93 93)⟩,⟨⟨(R u4 Z980 4),(R Z5320 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2184 106),Z6430,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u57 Z3003 57),(R (R Z4316 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4400 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1036 53),Z5387,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2235,(R (R Z6532 u64 64) u128 128),Z2235,Z2235⟩,Z3088⟩,⟨⟨(R u1 Z192 1),(R (R (R Z4754 u78 78) u86 86) u93 93),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u30 Z1508 30),(R Z5538 u93 93),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2506 u128 128),(R (R Z7026 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3579⟩,⟨⟨Z493,(R Z4856 u78 78),Z493,Z493⟩,⟨(R u68 Z1863 68),(R Z5868 u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),(R Z7620 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3808⟩,⟨⟨(R u79 Z753 79),(R (R Z5164 u86 86) u127 127),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2055,Z6234,Z2055,Z2055⟩,(R u57 Z2916 57),(R (R Z4045 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4511 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1207 u32 32),Z5413,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2269 106),Z6666,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4780 u78 78) u87 87),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u65 Z1698 65),(R Z5573 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2623,Z2623⟩,Z3644⟩,⟨⟨(R u4 Z563 4),(R Z4890 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1959,(R Z6020 u47 47),Z1959,Z1959⟩,⟨(R u53 Z2755 53),(R (R Z7722 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3862⟩,⟨⟨(R u65 Z845 65),(R (R Z5192 u86 86) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2076,Z6306,Z2076,Z2076⟩,(R u121 Z2939 121),(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4616,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1316,(R Z5457 u91 91),Z1316,Z1316⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z6730 u64 64) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3359⟩,⟨⟨(R u4 Z352 4),(R (R Z4801 u78 78) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1788,(R Z5679 u127 127),Z1788,Z1788⟩,⟨Z2677,(R (R Z7391 u64 64) u128 128),Z2677,Z2677⟩,Z3721⟩,⟨⟨(R u45 Z619 45),(R (R (R Z5072 u86 86) u87 87) u127 127),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R Z1998 u47 47),(R Z6086 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2807 53),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z3914 u91 91)⟩,⟨⟨Z928,(R (R Z5257 u87 87) u127 127),Z928,Z928⟩,⟨(R u106 Z2163 106),Z6374,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 (R u106 Z2975 106) 121),(R Z4248 u87 87)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4699,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1415 u32 32),(R (R Z5505 u91 91) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6883 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3428⟩,⟨⟨(R u65 Z415 65),(R (R Z4824 u78 78) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1827 4),(R Z5752 u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2710,Z7468,Z2710,Z2710⟩,Z3762⟩,⟨⟨(R u79 Z735 79),(R (R Z5104 u86 86) u93 93),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z2029,Z6162,Z2029,Z2029⟩,(R Z2880 u64 64),(R Z4008 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z5328 u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2188 106),(R (R Z6448 u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u57 Z3013 57),(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4408 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u30 Z1087 30),Z5401,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2239,Z6622,Z2239,Z2239⟩,Z3098⟩,⟨⟨(R u65 Z208 65),(R (R Z4761 u78 78) u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u30 Z1518 30),(R Z5552 u93 93),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3586⟩,⟨⟨(R Z518 u15 15),(R Z4871 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5958,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2741 117),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3828⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5176 u86 86),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2060,Z6274,Z2060,Z2060⟩,(R u57 Z2926 57),(R (R Z4122 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4538,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1239 57),(R (R Z5419 u91 91) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2275,(R Z6678 u47 47),Z2275,Z2275⟩,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩,⟨⟨(R u79 Z316 79),(R (R Z4784 u78 78) u91 91),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1734 u42 42),(R Z5578 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,(R (R Z7247 u64 64) u128 128),Z2659,Z2659⟩,Z3671⟩,⟨⟨(R u68 Z577 68),(R Z4894 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1965,Z6030,Z1965,Z1965⟩,⟨(R u53 Z2759 53),(R Z7730 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3874⟩,⟨⟨Z859,(R (R Z5218 u87 87) u91 91),Z859,Z859⟩,⟨Z2080,Z6326,Z2080,Z2080⟩,(R u121 Z2943 121),(R (R Z4186 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4666,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1336 u94 94),(R Z5478 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2386 106),Z6773,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3382⟩,⟨⟨(R u68 Z367 68),(R (R Z4809 u78 78) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1799,Z5698,Z1799,Z1799⟩,⟨Z2692,(R (R Z7397 u64 64) u128 128),Z2692,Z2692⟩,Z3729⟩,⟨⟨Z654,(R Z5082 u86 86),Z654,Z654⟩,⟨Z2007,(R (R Z6100 u64 64) u128 128),Z2007,Z2007⟩,⟨(R u53 Z2817 53),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z3979 u78 78) u86 86)⟩,⟨⟨(R Z966 u87 87),(R (R Z5302 u87 87) u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u106 Z2175 106),(R Z6390 u47 47),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 Z2979 121),Z4290⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4716,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1431 96),(R Z5521 u93 93),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2485,Z6940,Z2485,Z2485⟩,Z3469⟩,⟨⟨(R u65 Z424 65),(R Z4842 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u4 Z1834 4),(R Z5816 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2716,(R (R Z7478 u64 64) u128 128),Z2716,Z2716⟩,Z3778⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R (R Z5110 u86 86) u93 93),(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨Z2035,Z6176,Z2035,Z2035⟩,Z2892,(R Z4025 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R Z5334 u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2204,(R Z6482 u47 47),Z2204,Z2204⟩,(R u121 Z3028 121),(R Z4354 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4416 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1132,Z5405,Z1132,Z1132⟩,⟨Z2247,Z6634,Z2247,Z2247⟩,Z3102⟩,⟨⟨Z225,(R (R Z4765 u78 78) u86 86),Z225,Z225⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z5558 u93 93) u127 127),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2576,Z7093,Z2576,Z2576⟩,Z3596⟩,⟨⟨Z546,(R (R Z4875 u78 78) u127 127),Z546,Z546⟩,⟨(R u117 Z1909 117),Z5974,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3835⟩,⟨⟨(R u79 Z793 79),(R Z5183 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2065,Z6286,Z2065,Z2065⟩,(R u121 Z2931 121),(R (R Z4136 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4548,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1271 121),(R (R Z5426 u91 91) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2281 106),(R Z6694 u46 46),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3331⟩,⟨⟨(R u4 Z335 4),(R Z4790 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1744,(R Z5582 u93 93),Z1744,Z1744⟩,⟨Z2663,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2663,Z2663⟩,Z3680⟩,⟨⟨(R u68 Z586 68),(R Z4898 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1972,Z6044,Z1972,Z1972⟩,⟨(R u53 Z2763 53),(R (R Z7817 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3878⟩,⟨⟨Z899,(R (R Z5226 u87 87) u93 93),Z899,Z899⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z6338 u47 47),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u57 Z2947 57),(R (R Z4196 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4680,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1340 u94 94),(R Z5492 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u79 Z2434 79),(R (R Z6792 u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3388⟩,⟨⟨(R u68 Z377 68),(R (R Z4814 u78 78) u93 93),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1813,Z5705,Z1813,Z1813⟩,⟨Z2698,Z7411,Z2698,Z2698⟩,Z3737⟩,⟨⟨(R u30 Z660 30),(R (R Z5087 u86 86) u127 127),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z2012,Z6114,Z2012,Z2012⟩,(R u53 Z2821 53),(R Z3986 u78 78)⟩,⟨⟨Z970,(R Z5310 u87 87),Z970,Z970⟩,⟨(R u106 Z2179 106),Z6406,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z2999,Z4303⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4724,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1436,(R Z5527 u93 93),Z1436,Z1436⟩,⟨Z2493,Z6964,Z2493,Z2493⟩,Z3489⟩,⟨⟨(R u65 Z431 65),(R Z4846 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u68 Z1848 68),(R Z5852 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3787⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R (R (R Z5114 u86 86) u93 93) u127 127),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨Z2040,Z6206,Z2040,Z2040⟩,Z2904,(R Z4034 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R Z5338 u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2220,(R (R Z6492 u64 64) u128 128),Z2220,Z2220⟩,Z3066,(R (R Z4366 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4388 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1018,Z5366,Z1018,Z1018⟩,⟨Z2230,(R Z6522 u47 47),Z2230,Z2230⟩,(R Z3077 u64 64)⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4751 u78 78) u86 86) u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u30 Z1505 30),(R Z5533 u93 93),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2503 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3550⟩,⟨⟨(R u106 Z476 106),(R Z4853 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u68 Z1859 68),Z5864,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3803⟩,⟨⟨(R u79 Z749 79),(R Z5146 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2047,Z6226,Z2047,Z2047⟩,(R Z2910 u128 128),(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1186,Z5410,Z1186,Z1186⟩,⟨(R Z2264 u42 42),Z6654,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z4770 u78 78) u87 87) u93 93),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u1 Z1663 1),(R Z5570 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R (R Z7151 u64 64) u128 128),Z2608,Z2608⟩,Z3637⟩,⟨⟨(R u4 Z557 4),(R Z4887 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1948 u46 46),Z6010,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2752 117),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3859⟩,⟨⟨(R u1 Z814 1),(R (R Z5189 u86 86) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2071,Z6300,Z2071,Z2071⟩,(R u121 Z2936 121),(R Z4164 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4608,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u30 Z1300 30),(R Z5450 u91 91),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2293,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2293,Z2293⟩,Z3353⟩,⟨⟨(R u4 Z346 4),(R Z4797 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1770,(R Z5662 u127 127),Z1770,Z1770⟩,⟨Z2671,(R (R Z7342 u64 64) u128 128),Z2671,Z2671⟩,Z3692⟩,⟨⟨Z595,(R (R Z4903 u78 78) u127 127),Z595,Z595⟩,⟨Z1977,Z6074,Z1977,Z1977⟩,⟨(R u117 Z2785 117),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3884⟩,⟨⟨(R Z916 u86 86),(R (R Z5232 u87 87) u93 93),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6350,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2955 57),(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4690 u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1398,(R Z5501 u91 91),Z1398,Z1398⟩,⟨Z2472,(R (R Z6877 u64 64) u128 128),Z2472,Z2472⟩,Z3422⟩,⟨⟨(R u1 Z389 1),(R (R Z4821 u78 78) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨Z2705,Z7462,Z2705,Z2705⟩,Z3758⟩,⟨⟨(R u79 Z732 79),(R (R Z5100 u86 86) u91 91),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z2026,(R Z6154 u46 46),Z2026,Z2026⟩,Z2859,(R (R Z3996 u78 78) u93 93)⟩,⟨⟨(R u4 Z982 4),(R Z5322 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2185 106),(R Z6438 u47 47),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u57 Z3010 57),(R Z4324 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4402 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1038 53),Z5388,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2236,Z6602,Z2236,Z2236⟩,Z3092⟩,⟨⟨(R u65 Z202 65),(R (R Z4756 u78 78) u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u30 Z1509 30),(R Z5539 u93 93),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7030 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3582⟩,⟨⟨(R Z514 u15 15),(R Z4857 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u68 Z1864 68),(R Z5871 u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3823⟩,⟨⟨Z758,(R Z5172 u86 86),Z758,Z758⟩,⟨Z2056,Z6250,Z2056,Z2056⟩,(R u57 Z2917 57),(R (R Z4046 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4520,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1226 96),(R Z5414 u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2271 106),(R (R Z6670 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z281,(R (R Z4781 u78 78) u87 87),Z281,Z281⟩,⟨Z1706,(R Z5575 u93 93),Z1706,Z1706⟩,⟨Z2634,Z7197,Z2634,Z2634⟩,Z3645⟩,⟨⟨(R u4 Z564 4),(R Z4891 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1961,Z6022,Z1961,Z1961⟩,⟨(R u53 Z2756 53),(R (R Z7726 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R Z5204 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2077,Z6308,Z2077,Z2077⟩,(R u121 Z2940 121),(R Z4178 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4649,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1317,(R Z5462 u91 91),Z1317,Z1317⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6732,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3373⟩,⟨⟨(R u4 Z353 4),(R (R Z4802 u78 78) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1789,(R Z5692 u127 127),Z1789,Z1789⟩,⟨Z2683,(R (R Z7392 u46 46) u47 47),Z2683,Z2683⟩,Z3725⟩,⟨⟨(R Z620 u15 15),(R (R Z5074 u86 86) u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z2001 u47 47),(R Z6090 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2808 53),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3963⟩,⟨⟨Z935,(R Z5266 u87 87),Z935,Z935⟩,⟨(R u106 Z2164 106),Z6378,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2976 121),(R (R Z4252 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4702,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1418,(R Z5506 u91 91),Z1418,Z1418⟩,⟨Z2481,(R (R Z6900 u64 64) u128 128),Z2481,Z2481⟩,Z3430⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1828 4),Z5802,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2713,Z7469,Z2713,Z2713⟩,Z3763⟩,⟨⟨(R u79 Z736 79),(R (R Z5106 u86 86) u93 93),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z2030,(R (R Z6166 u64 64) u128 128),Z2030,Z2030⟩,(R Z2881 u64 64),(R Z4016 u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z5329 u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2189,Z6466,Z2189,Z2189⟩,(R u57 Z3014 57),(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4410 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R Z5402 u127 127),Z1088,Z1088⟩,⟨Z2240,(R (R Z6626 u64 64) u128 128),Z2240,Z2240⟩,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z212 65),(R (R Z4762 u78 78) u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u30 Z1519 30),(R Z5554 u93 93),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7036 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩,⟨⟨(R u79 Z526 79),(R Z4872 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u117 Z1900 117),Z5962,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3829⟩,⟨⟨(R Z784 u32 32),(R (R Z5177 u86 86) u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2061,(R Z6278 u46 46),Z2061,Z2061⟩,(R u57 Z2928 57),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4540,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z5420 u91 91) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2278,Z6682,Z2278,Z2278⟩,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩,⟨⟨(R u79 Z322 79),(R (R Z4785 u78 78) u93 93),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1735,(R Z5579 u93 93),Z1735,Z1735⟩,⟨Z2660,(R Z7280 u47 47),Z2660,Z2660⟩,Z3672⟩,⟨⟨(R u68 Z580 68),(R Z4895 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1968,Z6034,Z1968,Z1968⟩,⟨(R u53 Z2760 53),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3875⟩,⟨⟨Z877,(R (R Z5220 u87 87) u91 91),Z877,Z877⟩,⟨Z2081,Z6330,Z2081,Z2081⟩,(R u121 Z2944 121),(R (R Z4188 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4674,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1337 u94 94),(R Z5479 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2391 106),(R Z6775 u46 46),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3384⟩,⟨⟨(R u68 Z371 68),(R (R Z4810 u78 78) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1802,Z5699,Z1802,Z1802⟩,⟨Z2693,Z7398,Z2693,Z2693⟩,Z3732⟩,⟨⟨(R u30 Z655 30),(R Z5084 u86 86),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z2008,Z6102,Z2008,Z2008⟩,⟨(R u53 Z2818 53),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z3980 u78 78) u86 86)⟩,⟨⟨(R Z967 u91 91),(R Z5303 u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 Z2176 106),Z6394,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 (R u106 Z2980 106) 121),Z4291⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4718 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1432 96),(R Z5523 u93 93),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2487,(R (R Z6945 u64 64) u128 128),Z2487,Z2487⟩,Z3470⟩,⟨⟨(R u65 Z427 65),(R Z4843 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u4 Z1836 4),(R Z5842 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2717,(R (R Z7482 u64 64) u128 128),Z2717,Z2717⟩,Z3780⟩,⟨⟨(R u79 Z740 79),(R (R Z5111 u86 86) u93 93),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z2036,Z6178,Z2036,Z2036⟩,Z2895,(R Z4027 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R Z5335 u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2210 u47 47),(R Z6484 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z3039 121),(R Z4356 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4418 u93 93) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,Z5406,Z1135,Z1135⟩,⟨Z2248,(R Z6642 u47 47),Z2248,Z2248⟩,(R Z3103 u128 128)⟩,⟨⟨Z228,(R (R Z4766 u78 78) u86 86),Z228,Z228⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5566 u93 93),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2581,(R (R Z7094 u64 64) u128 128),Z2581,Z2581⟩,Z3613⟩,⟨⟨(R u4 Z548 4),(R Z4883 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u117 Z1913 117),Z5978,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3837⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5185 u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2066,(R (R Z6290 u64 64) u128 128),Z2066,Z2066⟩,(R u121 Z2932 121),(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4552 u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5427 u91 91) u93 93),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u106 Z2282 106),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3337⟩,⟨⟨(R u4 Z339 4),(R Z4792 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1750,(R (R Z5583 u93 93) u127 127),Z1750,Z1750⟩,⟨Z2665,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2665,Z2665⟩,Z3682⟩,⟨⟨(R u68 Z587 68),(R Z4899 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1973,Z6046,Z1973,Z1973⟩,⟨(R u117 Z2780 117),(R Z7820 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3880⟩,⟨⟨(R Z911 u86 86),(R (R Z5228 u87 87) u93 93),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z6340 u47 47),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,(R u57 Z2948 57),(R (R Z4198 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4681,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1349,(R Z5494 u91 91),Z1349,Z1349⟩,⟨(R u79 Z2436 79),(R (R Z6805 u64 64) u128 128),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3390⟩,⟨⟨(R u68 Z378 68),(R (R Z4815 u78 78) u93 93),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1814,(R Z5707 u127 127),Z1814,Z1814⟩,⟨Z2699,(R (R Z7422 u64 64) u128 128),Z2699,Z2699⟩,Z3738⟩,⟨⟨Z663,(R (R (R Z5088 u86 86) u91 91) u93 93),Z663,Z663⟩,⟨Z2013,Z6126,Z2013,Z2013⟩,(R u53 Z2822 53),(R Z3988 u78 78)⟩,⟨⟨(R u4 Z973 4),(R (R Z5312 u87 87) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2180 106),Z6418,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3000 57),Z4306⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4726 u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1438 96),(R Z5528 u93 93),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2495,(R (R Z6970 u64 64) u128 128),Z2495,Z2495⟩,Z3501⟩,⟨⟨Z436,(R Z4847 u78 78),Z436,Z436⟩,⟨(R u68 Z1851 68),(R Z5856 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3789⟩,⟨⟨(R u79 Z744 79),(R Z5132 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2042,Z6210,Z2042,Z2042⟩,(R Z2906 u128 128),(R Z4038 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5339 u93 93) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2221,Z6502,Z2221,Z2221⟩,Z3072,(R (R Z4368 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4396 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),Z5369,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2232,Z6526,Z2232,Z2232⟩,Z3086⟩,⟨⟨(R u1 Z180 1),(R (R Z4752 u78 78) u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u30 Z1506 30),(R Z5535 u93 93),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2504 u128 128),(R (R Z7015 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3575⟩,⟨⟨(R u106 Z482 106),(R Z4854 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u68 Z1860 68),(R Z5865 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3805⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z5162 u86 86),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨Z2050,(R (R Z6230 u64 64) u128 128),Z2050,Z2050⟩,(R Z2911 u128 128),(R Z4043 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4509 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1189,(R Z5411 u127 127),Z1189,Z1189⟩,⟨(R Z2266 u42 42),(R Z6658 u46 46),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z277 u86 86),(R (R Z4773 u78 78) u87 87),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u1 Z1668 1),(R (R Z5571 u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2611,(R (R Z7162 u64 64) u128 128),Z2611,Z2611⟩,Z3641⟩,⟨⟨(R u4 Z560 4),(R (R Z4888 u78 78) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1952,(R Z6014 u46 46),Z1952,Z1952⟩,⟨Z2753,(R (R Z7687 u64 64) u128 128),Z2753,Z2753⟩,Z3860⟩,⟨⟨(R u65 Z840 65),(R Z5190 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2072,Z6302,Z2072,Z2072⟩,(R u121 Z2937 121),(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4612,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1302,(R Z5452 u91 91),Z1302,Z1302⟩,⟨(R u45 Z2313 45),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3355⟩,⟨⟨(R u4 Z347 4),(R (R Z4798 u78 78) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1782,Z5677,Z1782,Z1782⟩,⟨Z2673,(R (R Z7352 u64 64) u128 128),Z2673,Z2673⟩,Z3696⟩,⟨⟨Z599,(R (R (R Z5059 u86 86) u87 87) u93 93),Z599,Z599⟩,⟨Z1984,Z6078,Z1984,Z1984⟩,⟨(R u117 Z2787 117),(R Z7834 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3885⟩,⟨⟨Z917,(R (R Z5233 u87 87) u93 93),Z917,Z917⟩,⟨(R u121 Z2123 121),Z6358,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2973 121),(R Z4242 u87 87)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4696,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1403,(R (R Z5502 u91 91) u127 127),Z1403,Z1403⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3425⟩,⟨⟨(R u1 Z392 1),(R (R Z4822 u78 78) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u4 Z1822 4),(R Z5749 u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2707,Z7463,Z2707,Z2707⟩,Z3759⟩,⟨⟨(R u79 Z733 79),(R (R (R Z5101 u86 86) u91 91) u127 127),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z2027,(R Z6158 u47 47),Z2027,Z2027⟩,Z2871,(R Z4003 u78 78)⟩,⟨⟨(R u4 Z984 4),(R Z5325 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2186 106),Z6442,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u57 Z3011 57),(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4404 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1043 53),(R Z5389 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2237,Z6606,Z2237,Z2237⟩,Z3093⟩,⟨⟨(R u65 Z206 65),(R (R Z4757 u78 78) u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u30 Z1510 30),(R Z5540 u93 93),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7031 u46 46) u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3583⟩,⟨⟨(R Z515 u15 15),(R (R Z4858 u78 78) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u53 Z1874 53),(R Z5872 u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),(R (R Z7627 u46 46) u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3826⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5174 u86 86),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z2058,Z6266,Z2058,Z2058⟩,(R u57 Z2920 57),(R (R Z4047 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1228 96),Z5415,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2273,(R (R Z6672 u64 64) u128 128),Z2273,Z2273⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z302 u15 15),(R (R Z4782 u78 78) u87 87),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1712,(R (R Z5576 u93 93) u127 127),Z1712,Z1712⟩,⟨Z2635,(R (R Z7201 u64 64) u128 128),Z2635,Z2635⟩,Z3647⟩,⟨⟨(R u4 Z566 4),(R Z4892 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1963,(R (R Z6026 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u53 Z2757 53),(R (R Z7727 u46 46) u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3868⟩,⟨⟨(R u65 Z851 65),(R Z5206 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2078,Z6318,Z2078,Z2078⟩,(R u121 Z2941 121),(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4652,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1328,(R Z5474 u91 91),Z1328,Z1328⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6736,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R u68 Z361 68),(R (R Z4804 u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1790,Z5693,Z1790,Z1790⟩,⟨Z2684,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2684,Z2684⟩,Z3726⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z5076 u86 86),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R Z2003 u47 47),Z6094,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2809 53),(R (R Z7842 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z3977 u78 78) u86 86)⟩,⟨⟨Z938,(R (R Z5267 u87 87) u127 127),Z938,Z938⟩,⟨(R u106 Z2169 106),Z6382,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 Z2977 121),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4704,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1419 u32 32),(R (R Z5507 u91 91) u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2482,(R (R Z6916 u64 64) u128 128),Z2482,Z2482⟩,Z3443⟩,⟨⟨(R u65 Z421 65),(R Z4838 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u4 Z1831 4),Z5809,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2714,(R (R Z7473 u64 64) u128 128),Z2714,Z2714⟩,Z3775⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R (R Z5108 u86 86) u93 93),(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨Z2032,(R (R Z6168 u64 64) u128 128),Z2032,Z2032⟩,(R Z2883 u64 64),(R Z4021 u78 78)⟩,⟨⟨(R u4 Z990 4),(R Z5331 u93 93),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2197,Z6470,Z2197,Z2197⟩,(R u57 Z3015 57),(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4412 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z1090 30),Z5403,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2241,(R (R Z6628 u64 64) u128 128),Z2241,Z2241⟩,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z218 65),(R (R Z4763 u78 78) u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u30 Z1520 30),(R Z5555 u93 93),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7067 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3594⟩,⟨⟨(R u79 Z532 79),(R Z4873 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u117 Z1903 117),Z5966,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),Z7662,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3830⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5181 u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2062,(R Z6280 u46 46),Z2062,Z2062⟩,(R (R u57 Z2929 57) u61 61),(R (R Z4130 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4544,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1248 57),(R (R Z5422 u91 91) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2279 106),(R (R Z6686 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R (R (R Z3237 u31 31) u47 47) u61 61)⟩,⟨⟨(R Z330 u87 87),(R Z4787 u78 78),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R Z1736 u42 42),(R (R Z5580 u93 93) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,(R (R Z7282 u64 64) u128 128),Z2661,Z2661⟩,Z3675⟩,⟨⟨(R u68 Z581 68),(R Z4896 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1970,Z6038,Z1970,Z1970⟩,⟨(R u53 Z2761 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3876⟩,⟨⟨Z882,(R (R Z5223 u87 87) u93 93),Z882,Z882⟩,⟨Z2082,(R Z6334 u46 46),Z2082,Z2082⟩,(R u121 Z2945 121),(R Z4190 u87 87)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4676,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1338,(R Z5488 u91 91),Z1338,Z1338⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6778 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3385⟩,⟨⟨(R u68 Z372 68),(R (R Z4811 u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1805,(R Z5701 u127 127),Z1805,Z1805⟩,⟨Z2694,Z7399,Z2694,Z2694⟩,Z3733⟩,⟨⟨Z657,(R Z5085 u86 86),Z657,Z657⟩,⟨Z2010,Z6106,Z2010,Z2010⟩,(R u53 Z2819 53),(R (R Z3982 u78 78) u87 87)⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5305 u87 87),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u106 Z2177 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z2981 121),Z4294⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4720 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1433 96),(R Z5525 u93 93),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2489,Z6946,Z2489,Z2489⟩,Z3471⟩,⟨⟨(R u65 Z428 65),(R Z4844 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u4 Z1837 4),Z5848,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2718,(R (R Z7483 u46 46) u47 47),Z2718,Z2718⟩,Z3784⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R (R Z5112 u86 86) u93 93),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨Z2038,Z6182,Z2038,Z2038⟩,Z2897,(R Z4028 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R Z5336 u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2215 u47 47),(R (R Z6489 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3050 u91 91) u127 127),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4420 u93 93) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R Z5407 u127 127),Z1141,Z1141⟩,⟨Z2249,Z6646,Z2249,Z2249⟩,(R Z3104 u128 128)⟩,⟨⟨Z248,(R (R (R Z4767 u78 78) u86 86) u127 127),Z248,Z248⟩,⟨(R u96 Z1649 96),(R Z5567 u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2582,(R (R Z7106 u64 64) u128 128),Z2582,Z2582⟩,Z3620⟩,⟨⟨(R u4 Z551 4),(R Z4884 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨(R u117 Z2748 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3840⟩,⟨⟨(R u96 Z803 96),(R (R Z5186 u86 86) u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2067,(R (R Z6292 u64 64) u128 128),Z2067,Z2067⟩,(R u121 Z2933 121),(R Z4146 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4596,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1288,(R (R Z5429 u91 91) u93 93),Z1288,Z1288⟩,⟨(R u106 Z2284 106),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3341⟩,⟨⟨(R u4 Z340 4),(R Z4794 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u106 Z1755 106),(R Z5584 u93 93),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2666,(R Z7303 u46 46),Z2666,Z2666⟩,Z3683⟩,⟨⟨(R u68 Z589 68),(R (R Z4900 u78 78) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1974,Z6050,Z1974,Z1974⟩,⟨(R u117 Z2781 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3881⟩,⟨⟨(R Z913 u86 86),(R (R Z5229 u87 87) u93 93),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6342,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,(R u57 Z2950 57),(R (R Z4200 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4683,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1363 u31 31),(R Z5496 u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u79 Z2445 79),(R (R Z6828 u64 64) u128 128),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3413⟩,⟨⟨(R u68 Z379 68),(R (R Z4817 u78 78) u93 93),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1815,Z5723,Z1815,Z1815⟩,⟨Z2700,Z7428,Z2700,Z2700⟩,Z3739⟩,⟨⟨(R u30 Z664 30),(R (R Z5093 u86 86) u91 91),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z2021,Z6142,Z2021,Z2021⟩,(R u117 Z2833 117),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u4 Z976 4),(R (R Z5313 u91 91) u93 93),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2182 106),Z6422,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 Z3001 57),Z4308⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4729 u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1439 96),(R Z5529 u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2498,Z6976,Z2498,Z2498⟩,Z3503⟩,⟨⟨(R Z462 u42 42),(R (R Z4848 u78 78) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u68 Z1853 68),(R Z5859 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z7494,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3795⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z5134 u86 86),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨Z2044,Z6214,Z2044,Z2044⟩,(R Z2907 u128 128),(R Z4039 u78 78)⟩,⟨⟨(R u68 Z1013 68),Z5352,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2223,Z6506,Z2223,Z2223⟩,(R Z3073 u64 64),(R Z4374 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4398 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),Z5371,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2233,(R (R Z6530 u64 64) u128 128),Z2233,Z2233⟩,Z3087⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u30 Z1507 30),(R Z5537 u93 93),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2505 u128 128),(R (R Z7021 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3577⟩,⟨⟨(R Z487 u78 78),(R Z4855 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u68 Z1862 68),(R Z5867 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7587 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3806⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z5163 u86 86),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨Z2052,(R (R Z6232 u64 64) u128 128),Z2052,Z2052⟩,(R u57 Z2914 57),(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4510 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1192,Z5412,Z1192,Z1192⟩,⟨(R Z2268 u42 42),(R Z6662 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4777 u78 78) u87 87),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u65 Z1689 65),(R Z5572 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2613,Z2613⟩,Z3642⟩,⟨⟨(R u4 Z561 4),(R Z4889 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1955,(R Z6018 u47 47),Z1955,Z1955⟩,⟨(R u53 Z2754 53),(R Z7720 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3861⟩,⟨⟨(R u65 Z843 65),(R (R Z5191 u86 86) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2073,Z6304,Z2073,Z2073⟩,(R u121 Z2938 121),(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4614,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u30 Z1305 30),(R (R Z5453 u91 91) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R Z6710 u64 64) u128 128),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3357⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1787,Z5678,Z1787,Z1787⟩,⟨Z2675,(R (R Z7387 u64 64) u128 128),Z2675,Z2675⟩,Z3719⟩,⟨⟨(R u45 Z609 45),(R (R Z5069 u86 86) u87 87),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1990,Z6082,Z1990,Z1990⟩,⟨Z2806,(R (R Z7836 u64 64) u128 128),Z2806,Z2806⟩,Z3886⟩,⟨⟨Z922,(R (R (R Z5234 u87 87) u93 93) u127 127),Z922,Z922⟩,⟨(R u121 Z2125 121),Z6370,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2974 121),(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4697,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1404,(R Z5504 u91 91),Z1404,Z1404⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3427⟩,⟨⟨(R u1 Z398 1),(R (R Z4823 u78 78) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u4 Z1825 4),Z5750,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2709,(R (R Z7467 u64 64) u128 128),Z2709,Z2709⟩,Z3761⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R (R Z5103 u86 86) u93 93),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨Z2028,(R Z6160 u47 47),Z2028,Z2028⟩,Z2878,(R Z4004 u78 78)⟩,⟨⟨(R u4 Z986 4),(R (R Z5326 u91 91) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2187 106),(R (R Z6446 u64 64) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u57 Z3012 57),(R Z4336 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4406 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),Z5399,(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2238,(R Z6614 u46 46),Z2238,Z2238⟩,Z3094⟩,⟨⟨(R u65 Z207 65),(R (R Z4759 u78 78) u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u30 Z1517 30),(R (R Z5541 u93 93) u127 127),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3585⟩,⟨⟨Z517,(R Z4869 u78 78),Z517,Z517⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5954,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2740 117),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3827⟩,⟨⟨(R Z780 u15 15),(R Z5175 u86 86),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z2059,Z6270,Z2059,Z2059⟩,(R u57 Z2921 57),(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4529,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z5417 u127 127),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2274,(R Z6674 u46 46),Z2274,Z2274⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4783 u78 78) u87 87) u127 127),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1718,(R Z5577 u93 93),Z1718,Z1718⟩,⟨Z2649,(R (R Z7237 u64 64) u128 128),Z2649,Z2649⟩,Z3651⟩,⟨⟨(R u68 Z574 68),(R (R Z4893 u78 78) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1964,(R (R Z6028 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u53 Z2758 53),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3873⟩,⟨⟨(R u65 Z854 65),(R (R Z5207 u87 87) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2079,Z6322,Z2079,Z2079⟩,(R u121 Z2942 121),(R Z4184 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4656,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1335 u94 94),(R Z5476 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u106 Z2385 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3380⟩,⟨⟨(R u68 Z366 68),(R (R Z4806 u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1796,(R Z5697 u127 127),Z1796,Z1796⟩,⟨Z2690,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2690,Z2690⟩,Z3727⟩,⟨⟨Z653,(R Z5081 u86 86),Z653,Z653⟩,⟨Z2005,(R (R Z6098 u64 64) u128 128),Z2005,Z2005⟩,⟨(R u53 Z2810 53),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z3978 u78 78) u86 86)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5283 u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u106 Z2173 106),(R Z6386 u46 46),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 (R u106 Z2978 106) 121),(R Z4258 u93 93)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4714,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1420 u32 32),(R (R Z5508 u91 91) u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2484,Z6934,Z2484,Z2484⟩,Z3446⟩,⟨⟨(R u65 Z422 65),(R Z4840 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u4 Z1833 4),Z5814,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,Z7474,Z2715,Z2715⟩,Z3776⟩,⟨⟨(R u79 Z738 79),(R (R Z5109 u86 86) u93 93),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z2033,Z6174,Z2033,Z2033⟩,Z2891,(R Z4023 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z5333 u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2198,(R Z6478 u46 46),Z2198,Z2198⟩,(R u121 Z3027 121),(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4414 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1093 30),Z5404,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2242,Z6630,Z2242,Z2242⟩,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z219 65),(R (R Z4764 u78 78) u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5557 u93 93),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2560,(R (R Z7081 u64 64) u128 128),Z2560,Z2560⟩,Z3595⟩,⟨⟨(R Z543 u91 91),(R Z4874 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u117 Z1907 117),Z5970,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3831⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5182 u86 86) u127 127),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2064,(R Z6284 u47 47),Z2064,Z2064⟩,(R u121 Z2930 121),(R (R Z4134 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4546,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1270 121),(R (R Z5424 u91 91) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2280 106),(R (R Z6688 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3323⟩,⟨⟨Z334,(R Z4788 u78 78),Z334,Z334⟩,⟨(R u106 Z1743 106),(R Z5581 u93 93),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2662,(R (R Z7287 u46 46) u47 47),Z2662,Z2662⟩,Z3677⟩,⟨⟨(R u68 Z583 68),(R (R Z4897 u78 78) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1971,Z6042,Z1971,Z1971⟩,⟨(R u53 Z2762 53),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3877⟩,⟨⟨Z888,(R (R Z5224 u87 87) u93 93),Z888,Z888⟩,⟨Z2083,(R Z6336 u46 46),Z2083,Z2083⟩,Z2946,(R (R Z4194 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4678,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1339 u94 94),(R Z5490 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2432,(R Z6789 u46 46),Z2432,Z2432⟩,Z3386⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1808,(R Z5704 u127 127),Z1808,Z1808⟩,⟨Z2697,Z7403,Z2697,Z2697⟩,Z3735⟩,⟨⟨(R u30 Z658 30),(R Z5086 u86 86),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z2011,Z6110,Z2011,Z2011⟩,(R u53 Z2820 53),(R (R Z3984 u78 78) u87 87)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5309 u87 87) u127 127),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u106 Z2178 106),(R (R Z6400 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 (R u106 Z2982 106) 121),Z4298⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4722,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1435,(R Z5526 u93 93),Z1435,Z1435⟩,⟨Z2491,(R (R Z6958 u64 64) u128 128),Z2491,Z2491⟩,Z3472⟩,⟨⟨(R u65 Z430 65),(R Z4845 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u4 Z1838 4),(R Z5849 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩,⟨⟨(R u79 Z742 79),(R (R Z5113 u86 86) u93 93),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2039,Z6190,Z2039,Z2039⟩,Z2901,(R Z4032 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R Z5337 u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2216,(R (R Z6490 u64 64) u128 128),Z2216,Z2216⟩,Z3052,(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1151 u31 31),Z5408,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2259,(R (R Z6650 u64 64) u128 128),Z2259,Z2259⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z250,(R (R Z4768 u78 78) u87 87),Z250,Z250⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5568 u93 93),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2602,(R (R Z7117 u64 64) u128 128),Z2602,Z2602⟩,Z3632⟩,⟨⟨(R u4 Z554 4),(R Z4885 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨(R u117 Z2749 117),(R (R Z7682 u46 46) u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3854⟩,⟨⟨(R u96 Z804 96),(R Z5187 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2068,Z6294,Z2068,Z2068⟩,(R u121 Z2934 121),(R Z4154 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4600,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u30 Z1289 30),(R (R (R Z5430 u91 91) u93 93) u127 127),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2285,(R Z6702 u47 47),Z2285,Z2285⟩,Z3351⟩,⟨⟨(R u4 Z341 4),(R Z4795 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1761,(R (R Z5585 u93 93) u127 127),Z1761,Z1761⟩,⟨Z2667,(R (R Z7306 u64 64) u128 128),Z2667,Z2667⟩,Z3684⟩,⟨⟨(R u68 Z590 68),(R Z4901 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1975,Z6054,Z1975,Z1975⟩,⟨(R u117 Z2782 117),(R (R Z7827 u46 46) u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3882⟩,⟨⟨Z914,(R (R Z5230 u87 87) u93 93),Z914,Z914⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6346 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2951 57),(R Z4212 u87 87)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4686,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1364 u31 31),(R (R Z5498 u91 91) u127 127),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z6838 u64 64) u128 128),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3415⟩,⟨⟨Z384,(R (R Z4819 u78 78) u93 93),Z384,Z384⟩,⟨Z1816,(R Z5737 u127 127),Z1816,Z1816⟩,⟨Z2703,(R (R Z7433 u64 64) u128 128),Z2703,Z2703⟩,Z3741⟩,⟨⟨(R u30 Z666 30),(R (R Z5095 u86 86) u91 91),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z2024,Z6146,Z2024,Z2024⟩,(R u117 Z2835 117),(R (R Z3993 u78 78) u93 93)⟩,⟨⟨(R u4 Z978 4),(R Z5318 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2183 106),Z6426,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 Z3002 57),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4730 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1444 u91 91),(R Z5530 u93 93),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2501 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3539⟩,⟨⟨(R Z464 u42 42),(R Z4850 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u68 Z1854 68),(R Z5861 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z7499,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3797⟩,⟨⟨(R u79 Z746 79),(R Z5135 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2045,(R Z6218 u46 46),Z2045,Z2045⟩,Z2908,(R Z4040 u78 78)⟩,⟨⟨(R u68 Z1015 68),Z5356,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2224,Z6510,Z2224,Z2224⟩,(R Z3074 u64 64),(R Z4376 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21894 ok21894)
